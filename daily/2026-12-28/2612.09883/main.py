"""Independent check of the Fin 4 path-compression sharpness witness and related finite union-find properties."""

from dataclasses import dataclass
import itertools
import json


@dataclass(frozen=True)
class UnionFindForest:
    size: int
    parent: tuple[int, ...]
    rank: tuple[int, ...]


def is_well_formed(forest: UnionFindForest) -> bool:
    if forest.size < 0:
        return False
    if len(forest.parent) != forest.size or len(forest.rank) != forest.size:
        return False
    if not all(isinstance(node_parent, int) and 0 <= node_parent < forest.size for node_parent in forest.parent):
        return False
    if not all(isinstance(node_rank, int) and node_rank >= 0 for node_rank in forest.rank):
        return False
    return True


def init_forest(size: int) -> UnionFindForest:
    return UnionFindForest(size=size, parent=tuple(range(size)), rank=(0,) * size)


def is_root(forest: UnionFindForest, node: int) -> bool:
    return forest.parent[node] == node


def check_rank_strict(forest: UnionFindForest) -> bool:
    if not is_well_formed(forest):
        return False
    for node in range(forest.size):
        par = forest.parent[node]
        if par != node and not (forest.rank[node] < forest.rank[par]):
            return False
    return True


def check_acyclic(forest: UnionFindForest) -> bool:
    if not is_well_formed(forest):
        return False
    for start in range(forest.size):
        curr = start
        seen: set[int] = set()
        while forest.parent[curr] != curr:
            if curr in seen:
                return False
            seen.add(curr)
            curr = forest.parent[curr]
    return True


def find_root(forest: UnionFindForest, node: int) -> int:
    curr = node
    steps = 0
    while forest.parent[curr] != curr:
        curr = forest.parent[curr]
        steps += 1
        if steps > forest.size:
            raise ValueError("Cycle detected in parent pointers")
    return curr


def node_depth(forest: UnionFindForest, node: int) -> int:
    curr = node
    depth_val = 0
    while forest.parent[curr] != curr:
        curr = forest.parent[curr]
        depth_val += 1
        if depth_val > forest.size:
            raise ValueError("Cycle detected in parent pointers")
    return depth_val


def iter_parent(forest: UnionFindForest, node: int, count: int) -> int:
    curr = node
    for _ in range(count):
        curr = forest.parent[curr]
    return curr


def reaches_dec(forest: UnionFindForest, source: int, target: int) -> bool:
    curr = source
    steps = 0
    while True:
        if curr == target:
            return True
        if forest.parent[curr] == curr:
            return False
        curr = forest.parent[curr]
        steps += 1
        if steps > forest.size:
            raise ValueError("Cycle detected in parent pointers")


def same_set(forest: UnionFindForest, first_node: int, second_node: int) -> bool:
    return find_root(forest, first_node) == find_root(forest, second_node)


def all_class_sizes(forest: UnionFindForest) -> list[int]:
    counts = [0] * forest.size
    for node in range(forest.size):
        counts[find_root(forest, node)] += 1
    return counts


def subtree_size_direct(forest: UnionFindForest, target_node: int) -> int:
    return sum(1 for node in range(forest.size) if reaches_dec(forest, node, target_node))


def all_subtree_sizes(forest: UnionFindForest) -> list[int]:
    counts = [0] * forest.size
    for node in range(forest.size):
        curr = node
        steps = 0
        while True:
            counts[curr] += 1
            if forest.parent[curr] == curr:
                break
            curr = forest.parent[curr]
            steps += 1
            if steps > forest.size:
                raise ValueError("Cycle detected in parent pointers")
    return counts


def nat_log2(value: int) -> int:
    return 0 if value <= 1 else value.bit_length() - 1


def check_root_size_inv(forest: UnionFindForest) -> bool:
    if not check_rank_strict(forest) or not check_acyclic(forest):
        return False
    sizes = all_class_sizes(forest)
    for node in range(forest.size):
        if is_root(forest, node) and (1 << forest.rank[node]) > sizes[node]:
            return False
    return True


def check_subtree_size_inv(forest: UnionFindForest) -> bool:
    if not check_rank_strict(forest) or not check_acyclic(forest):
        return False
    sizes = all_subtree_sizes(forest)
    for node in range(forest.size):
        if (1 << forest.rank[node]) > sizes[node]:
            return False
    return True


def set_parent(forest: UnionFindForest, node: int, new_parent: int) -> UnionFindForest:
    parent_list = list(forest.parent)
    parent_list[node] = new_parent
    return UnionFindForest(size=forest.size, parent=tuple(parent_list), rank=forest.rank)


def set_parent_bump_rank(forest: UnionFindForest, child_root: int, kept_root: int) -> UnionFindForest:
    parent_list = list(forest.parent)
    rank_list = list(forest.rank)
    parent_list[child_root] = kept_root
    rank_list[kept_root] += 1
    return UnionFindForest(size=forest.size, parent=tuple(parent_list), rank=tuple(rank_list))


def link_roots(forest: UnionFindForest, first_root: int, second_root: int) -> UnionFindForest:
    if first_root == second_root:
        return forest
    if forest.rank[first_root] < forest.rank[second_root]:
        return set_parent(forest, first_root, second_root)
    if forest.rank[second_root] < forest.rank[first_root]:
        return set_parent(forest, second_root, first_root)
    return set_parent_bump_rank(forest, first_root, second_root)


def union_nodes(forest: UnionFindForest, first_node: int, second_node: int) -> UnionFindForest:
    return link_roots(forest, find_root(forest, first_node), find_root(forest, second_node))


def compress_to(forest: UnionFindForest, target_root: int, node: int) -> UnionFindForest:
    if forest.parent[node] == node:
        return forest
    updated = compress_to(forest, target_root, forest.parent[node])
    return set_parent(updated, node, target_root)


def find_compress(forest: UnionFindForest, node: int) -> tuple[int, UnionFindForest]:
    root_node = find_root(forest, node)
    return root_node, compress_to(forest, root_node, node)


def double_uf(forest: UnionFindForest) -> UnionFindForest:
    half = forest.size
    parent_tuple = forest.parent + tuple(half + par for par in forest.parent)
    rank_tuple = forest.rank + forest.rank
    return UnionFindForest(size=2 * half, parent=parent_tuple, rank=rank_tuple)


def build_tight_binomial_uf(level: int) -> tuple[UnionFindForest, int]:
    forest = init_forest(1)
    root_node = 0
    for _ in range(level):
        half = forest.size
        doubled = double_uf(forest)
        left_root = root_node
        right_root = half + root_node
        forest = set_parent_bump_rank(doubled, left_root, right_root)
        root_node = right_root
    return forest, root_node


def check_sharpness_witness(forest: UnionFindForest, query_node: int) -> tuple[bool, dict]:
    if not is_well_formed(forest) or not (0 <= query_node < forest.size):
        return False, {"reason": "malformed"}
    if not check_rank_strict(forest) or not check_acyclic(forest):
        return False, {"reason": "rank_strict_or_cycle_failed"}
    if not check_subtree_size_inv(forest) or not check_root_size_inv(forest):
        return False, {"reason": "initial_subtree_size_inv_failed"}

    finds_before = [find_root(forest, node) for node in range(forest.size)]
    depths_before = [node_depth(forest, node) for node in range(forest.size)]
    class_sizes_before = all_class_sizes(forest)
    subtree_sizes_before = [subtree_size_direct(forest, node) for node in range(forest.size)]
    if subtree_sizes_before != all_subtree_sizes(forest):
        return False, {"reason": "subtree_size_mismatch_before"}
    reachable_from_query = [node for node in range(forest.size) if reaches_dec(forest, query_node, node)]

    returned_root, compressed = find_compress(forest, query_node)

    if returned_root != finds_before[query_node]:
        return False, {"reason": "find_compress_root_mismatch"}
    if not check_rank_strict(compressed) or not check_acyclic(compressed):
        return False, {"reason": "find_compress_invariant_failed"}
    if compressed.rank != forest.rank:
        return False, {"reason": "find_compress_invariant_failed"}

    finds_after = [find_root(compressed, node) for node in range(compressed.size)]
    depths_after = [node_depth(compressed, node) for node in range(compressed.size)]
    class_sizes_after = all_class_sizes(compressed)
    subtree_sizes_after = [subtree_size_direct(compressed, node) for node in range(compressed.size)]
    if subtree_sizes_after != all_subtree_sizes(compressed):
        return False, {"reason": "subtree_size_mismatch_after"}

    if finds_after != finds_before or class_sizes_after != class_sizes_before:
        return False, {"reason": "find_compress_invariant_failed"}
    if any(depths_after[node] > 1 for node in reachable_from_query):
        return False, {"reason": "find_compress_invariant_failed"}
    if any(depths_after[node] > depths_before[node] for node in range(compressed.size)):
        return False, {"reason": "find_compress_invariant_failed"}

    again_root, again_forest = find_compress(compressed, query_node)
    if again_root != returned_root or again_forest != compressed:
        return False, {"reason": "find_compress_invariant_failed"}

    if not check_root_size_inv(compressed):
        return False, {"reason": "root_size_inv_failed_after_compress"}

    broken_nonroots = [
        node
        for node in range(compressed.size)
        if (not is_root(compressed, node)) and ((1 << compressed.rank[node]) > subtree_sizes_after[node])
    ]
    if not broken_nonroots:
        return False, {"reason": "subtree_size_inv_not_broken_at_nonroot"}

    return True, {
        "reason": "ok",
        "returned_root": returned_root,
        "parent_before": forest.parent,
        "parent_after": compressed.parent,
        "rank": compressed.rank,
        "class_sizes_before": class_sizes_before,
        "class_sizes_after": class_sizes_after,
        "subtree_sizes_before": subtree_sizes_before,
        "subtree_sizes_after": subtree_sizes_after,
        "depths_before": depths_before,
        "depths_after": depths_after,
        "broken_nonroots": broken_nonroots,
    }


def verify_paper_witness() -> tuple[bool, dict]:
    witness_union = init_forest(4)
    witness_union = union_nodes(witness_union, 0, 1)
    witness_union = union_nodes(witness_union, 2, 3)
    witness_union = union_nodes(witness_union, 1, 3)

    witness_explicit = UnionFindForest(size=4, parent=(1, 3, 3, 3), rank=(0, 1, 0, 2))
    matches_explicit = witness_union == witness_explicit

    witness_ok, witness_info = check_sharpness_witness(witness_union, 0)
    exact_details_ok = (
        matches_explicit
        and witness_ok
        and witness_info["returned_root"] == 3
        and witness_info["parent_before"] == (1, 3, 3, 3)
        and witness_info["parent_after"] == (3, 3, 3, 3)
        and witness_info["rank"] == (0, 1, 0, 2)
        and witness_info["class_sizes_after"][3] == 4
        and witness_info["subtree_sizes_before"][1] == 2
        and witness_info["subtree_sizes_after"][1] == 1
        and witness_info["broken_nonroots"] == [1]
    )
    return exact_details_ok, witness_info


def verify_exhaustive_small() -> tuple[bool, dict[int, int], dict[int, int]]:
    valid_forest_counts: dict[int, int] = {}
    sharpness_counts: dict[int, int] = {}
    exhaustive_invariants_ok = True

    for domain_size in range(1, 5):
        valid_count = 0
        witness_count = 0
        for parent_tuple in itertools.product(range(domain_size), repeat=domain_size):
            base_forest = UnionFindForest(size=domain_size, parent=parent_tuple, rank=(0,) * domain_size)
            if not check_acyclic(base_forest):
                continue
            sub_sizes = all_subtree_sizes(base_forest)
            rank_ranges = [range(nat_log2(sub_sizes[node]) + 1) for node in range(domain_size)]
            for rank_tuple in itertools.product(*rank_ranges):
                forest = UnionFindForest(size=domain_size, parent=parent_tuple, rank=rank_tuple)
                if not check_rank_strict(forest):
                    continue
                if not (check_subtree_size_inv(forest) and check_root_size_inv(forest)):
                    exhaustive_invariants_ok = False
                    continue

                valid_count += 1
                finds = [find_root(forest, node) for node in range(domain_size)]
                depths = [node_depth(forest, node) for node in range(domain_size)]
                c_sizes = all_class_sizes(forest)
                s_sizes_direct = [subtree_size_direct(forest, node) for node in range(domain_size)]
                if s_sizes_direct != sub_sizes:
                    exhaustive_invariants_ok = False

                log_bound = nat_log2(domain_size)
                for node in range(domain_size):
                    root_node = finds[node]
                    if not (
                        is_root(forest, root_node)
                        and reaches_dec(forest, node, root_node)
                        and find_root(forest, root_node) == root_node
                        and iter_parent(forest, node, depths[node]) == root_node
                        and depths[node] + forest.rank[node] <= forest.rank[root_node]
                        and (1 << forest.rank[node]) <= c_sizes[root_node] <= domain_size
                        and (1 << depths[node]) <= c_sizes[root_node] <= domain_size
                        and forest.rank[node] <= log_bound < log_bound + 1
                        and depths[node] <= log_bound < log_bound + 1
                    ):
                        exhaustive_invariants_ok = False
                    if is_root(forest, node) and s_sizes_direct[node] != c_sizes[node]:
                        exhaustive_invariants_ok = False

                for first_node in range(domain_size):
                    for second_node in range(domain_size):
                        merged = union_nodes(forest, first_node, second_node)
                        if not (
                            check_rank_strict(merged)
                            and check_root_size_inv(merged)
                            and check_subtree_size_inv(merged)
                        ):
                            exhaustive_invariants_ok = False
                            continue
                        finds_merged = [find_root(merged, node) for node in range(domain_size)]
                        for left_node in range(domain_size):
                            for right_node in range(domain_size):
                                expected_same = (
                                    finds[left_node] == finds[right_node]
                                    or (finds[left_node] == finds[first_node] and finds[right_node] == finds[second_node])
                                    or (finds[left_node] == finds[second_node] and finds[right_node] == finds[first_node])
                                )
                                actual_same = finds_merged[left_node] == finds_merged[right_node]
                                if actual_same != expected_same:
                                    exhaustive_invariants_ok = False

                for query_node in range(domain_size):
                    is_witness, info = check_sharpness_witness(forest, query_node)
                    if is_witness:
                        witness_count += 1
                    elif info["reason"] != "subtree_size_inv_not_broken_at_nonroot":
                        exhaustive_invariants_ok = False

        valid_forest_counts[domain_size] = valid_count
        sharpness_counts[domain_size] = witness_count

    return exhaustive_invariants_ok, valid_forest_counts, sharpness_counts


def verify_binomial_tightness(max_level: int = 10) -> tuple[bool, list[str]]:
    tightness_ok = True
    binomial_summary: list[str] = []
    for level in range(max_level + 1):
        forest, root_node = build_tight_binomial_uf(level)
        expected_size = 1 << level
        c_sizes = all_class_sizes(forest)
        s_sizes = all_subtree_sizes(forest)
        level_ok = (
            forest.size == expected_size
            and check_rank_strict(forest)
            and check_acyclic(forest)
            and check_root_size_inv(forest)
            and check_subtree_size_inv(forest)
            and is_root(forest, root_node)
            and forest.rank[root_node] == level
            and c_sizes[root_node] == expected_size
            and s_sizes[root_node] == expected_size
        )
        if level <= 6:
            direct_sizes = [subtree_size_direct(forest, node) for node in range(forest.size)]
            if direct_sizes != s_sizes:
                level_ok = False
        if not level_ok:
            tightness_ok = False
        binomial_summary.append(f"k={level}:n={forest.size},rank={forest.rank[root_node]},class={c_sizes[root_node]}")
    return tightness_ok, binomial_summary


def run_negative_controls() -> tuple[bool, dict[str, str]]:
    controls = [
        (
            "corrupted_rank_low",
            UnionFindForest(size=4, parent=(1, 3, 3, 3), rank=(0, 0, 0, 2)),
            0,
        ),
        (
            "corrupted_rank_high",
            UnionFindForest(size=4, parent=(1, 3, 3, 3), rank=(0, 1, 0, 3)),
            0,
        ),
        (
            "corrupted_cycle",
            UnionFindForest(size=4, parent=(1, 3, 3, 0), rank=(0, 1, 0, 2)),
            0,
        ),
        (
            "corrupted_query_node",
            UnionFindForest(size=4, parent=(1, 3, 3, 3), rank=(0, 1, 0, 2)),
            2,
        ),
        (
            "corrupted_extra_child_under_node_one",
            UnionFindForest(size=4, parent=(1, 3, 1, 3), rank=(0, 1, 0, 2)),
            0,
        ),
    ]
    rejected_all = True
    control_results: dict[str, str] = {}
    for name, ctrl_forest, ctrl_query in controls:
        accepted, ctrl_info = check_sharpness_witness(ctrl_forest, ctrl_query)
        if accepted:
            rejected_all = False
            control_results[name] = "ACCEPTED"
        else:
            control_results[name] = f"REJECTED({ctrl_info['reason']})"
    return rejected_all, control_results


def main() -> None:
    witness_ok, witness_info = verify_paper_witness()
    exhaustive_ok, valid_forest_counts, sharpness_counts = verify_exhaustive_small()
    tightness_ok, binomial_summary = verify_binomial_tightness(max_level=10)
    control_ok, control_results = run_negative_controls()

    print("Paper Fin 4 witness check:", witness_ok, witness_info)
    print("Exhaustive Fin 1..4 invariants ok:", exhaustive_ok)
    print("Valid RankStrict+SubtreeSizeInv forests by n:", valid_forest_counts)
    print("Sharpness (forest, query_node) witnesses by n:", sharpness_counts)
    print("Binomial tightness k=0..10 ok:", tightness_ok, binomial_summary[-1])
    print("Negative controls:", control_results)

    overall_ok = witness_ok and exhaustive_ok and tightness_ok and control_ok
    summary = {
        "result": "HOLDS" if overall_ok else "FAILS",
        "checked": (
            "Concrete Fin 4 sharpness witness (built via union(0,1), union(2,3), union(1,3) and matched to "
            "parent=(1,3,3,3), rank=(0,1,0,2), findCompress(0) -> parent=(3,3,3,3)); exhaustive check of all "
            "RankStrict+SubtreeSizeInv forests on Fin 1..4 for union, findCompress, and log2 bounds; "
            "binomial-tree tightness construction for k=0..10 (up to 1024 vertices)"
        ),
        "not_checked": (
            "Lean 4.37.1 kernel compilation of UnionFind.lean (file not attached, Lean not in environment); "
            "exhaustive verification for n > 4 and binomial trees for k > 10"
        ),
        "control": "REJECTED" if control_ok else "ACCEPTED",
        "numbers": (
            f"Fin4_witness: parent {witness_info.get('parent_before')}->{witness_info.get('parent_after')}, "
            f"rank={witness_info.get('rank')}, root3_classSize={witness_info.get('class_sizes_after', [None]*4)[3]}, "
            f"node1_subtreeSize={witness_info.get('subtree_sizes_before', [None]*4)[1]}->"
            f"{witness_info.get('subtree_sizes_after', [None]*4)[1]}; "
            f"valid_forests_n1..4={valid_forest_counts}; sharpness_witnesses_n1..4={sharpness_counts}; "
            f"max_binomial={binomial_summary[-1]}"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
