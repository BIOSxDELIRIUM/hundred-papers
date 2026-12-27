import collections
import itertools
import json
import networkx as nx
from scipy.optimize import linprog


class FlowNetwork:
    def __init__(self, num_vertices, capacities, source, sink):
        self.num_vertices = num_vertices
        self.cap = [
            [int(capacities[u][v]) for v in range(num_vertices)]
            for u in range(num_vertices)
        ]
        self.source = source
        self.sink = sink
        if not (0 <= source < num_vertices and 0 <= sink < num_vertices):
            raise ValueError("source and sink must be valid vertex indices")
        if source == sink:
            raise ValueError("source and sink must be distinct")
        for u in range(num_vertices):
            for v in range(num_vertices):
                if self.cap[u][v] < 0:
                    raise ValueError("capacities must be non-negative integers")


def sum_fin(size, term_fn):
    total = 0
    for idx in range(size):
        total += term_fn(idx)
    return total


def sum_set(size, subset, term_fn):
    return sum_fin(size, lambda vertex: term_fn(vertex) if vertex in subset else 0)


def net_out(flow, vertex):
    size = len(flow)
    return sum_fin(size, lambda other: flow[vertex][other])


def net_in(flow, vertex):
    size = len(flow)
    return sum_fin(size, lambda other: flow[other][vertex])


def is_flow(network, flow):
    size = network.num_vertices
    if len(flow) != size or any(len(row) != size for row in flow):
        return False
    for u in range(size):
        for v in range(size):
            if flow[u][v] != -flow[v][u]:
                return False
            if flow[u][v] > network.cap[u][v]:
                return False
    for vertex in range(size):
        if vertex != network.source and vertex != network.sink:
            if net_out(flow, vertex) != 0:
                return False
    return True


def flow_val(network, flow):
    return net_out(flow, network.source)


def to_nonneg_flow(flow):
    size = len(flow)
    return [[max(0, flow[u][v]) for v in range(size)] for u in range(size)]


def is_cut(network, subset):
    return (
        all(0 <= v < network.num_vertices for v in subset)
        and network.source in subset
        and network.sink not in subset
    )


def cut_cap(network, subset):
    size = network.num_vertices
    outside = set(range(size)) - set(subset)
    return sum_set(
        size,
        subset,
        lambda u: sum_set(size, outside, lambda v: network.cap[u][v]),
    )


def cut_flow(flow, subset):
    size = len(flow)
    outside = set(range(size)) - set(subset)
    return sum_set(
        size,
        subset,
        lambda u: sum_set(size, outside, lambda v: flow[u][v]),
    )


def net_cut_nonneg(nonneg_flow, subset):
    size = len(nonneg_flow)
    outside = set(range(size)) - set(subset)
    return sum_set(
        size,
        subset,
        lambda u: sum_set(
            size,
            outside,
            lambda v: nonneg_flow[u][v] - nonneg_flow[v][u],
        ),
    )


def res_cap(network, flow, u, v):
    return network.cap[u][v] - flow[u][v]


def res_cut(network, flow):
    visited = {network.source}
    queue = collections.deque([network.source])
    while queue:
        curr = queue.popleft()
        for nxt in range(network.num_vertices):
            if nxt not in visited and res_cap(network, flow, curr, nxt) > 0:
                visited.add(nxt)
                queue.append(nxt)
    return visited


def path_edges(vertex_list):
    return list(zip(vertex_list, vertex_list[1:]))


def simplify_walk(vertex_list):
    if not vertex_list:
        return []
    result = []
    idx = 0
    while idx < len(vertex_list):
        curr = vertex_list[idx]
        last_pos = len(vertex_list) - 1 - vertex_list[::-1].index(curr)
        result.append(curr)
        idx = last_pos + 1
    return result


def is_aug_path(network, flow, path):
    if len(path) < 2:
        return False
    if path[0] != network.source or path[-1] != network.sink:
        return False
    if len(set(path)) != len(path):
        return False
    return all(res_cap(network, flow, u, v) > 0 for u, v in path_edges(path))


def bottleneck(network, flow, path):
    return min(res_cap(network, flow, u, v) for u, v in path_edges(path))


def augment_flow(flow, path, delta):
    updated = [row[:] for row in flow]
    for u, v in path_edges(path):
        updated[u][v] += delta
        updated[v][u] -= delta
    return updated


def find_aug_path(network, flow, mode="bfs"):
    if mode == "bfs":
        queue = collections.deque([[network.source]])
        visited = {network.source}
        while queue:
            curr_path = queue.popleft()
            tail = curr_path[-1]
            if tail == network.sink:
                return curr_path
            for nxt in range(network.num_vertices):
                if nxt not in visited and res_cap(network, flow, tail, nxt) > 0:
                    visited.add(nxt)
                    queue.append(curr_path + [nxt])
        return None
    stack = [[network.source]]
    while stack:
        curr_path = stack.pop()
        tail = curr_path[-1]
        if tail == network.sink:
            return curr_path
        for nxt in range(network.num_vertices - 1, -1, -1):
            if nxt not in curr_path and res_cap(network, flow, tail, nxt) > 0:
                stack.append(curr_path + [nxt])
    return None


def run_ford_fulkerson(network, mode="bfs"):
    size = network.num_vertices
    curr_flow = [[0] * size for _ in range(size)]
    if not is_flow(network, curr_flow) or flow_val(network, curr_flow) != 0:
        return None, None, -1, False
    source_cut_capacity = cut_cap(network, {network.source})
    step_count = 0
    while True:
        aug_path = find_aug_path(network, curr_flow, mode=mode)
        if aug_path is None:
            break
        if not is_aug_path(network, curr_flow, aug_path):
            return None, None, step_count, False
        delta = bottleneck(network, curr_flow, aug_path)
        if delta < 1:
            return None, None, step_count, False
        prev_val = flow_val(network, curr_flow)
        curr_flow = augment_flow(curr_flow, aug_path, delta)
        step_count += 1
        if not is_flow(network, curr_flow):
            return None, None, step_count, False
        if flow_val(network, curr_flow) != prev_val + delta:
            return None, None, step_count, False
        if step_count > source_cut_capacity:
            return None, None, step_count, False
    terminal_cut = res_cut(network, curr_flow)
    if not is_cut(network, terminal_cut):
        return None, None, step_count, False
    if flow_val(network, curr_flow) != cut_cap(network, terminal_cut):
        return None, None, step_count, False
    return curr_flow, terminal_cut, step_count, True


def all_st_cuts(network):
    internal = [
        v
        for v in range(network.num_vertices)
        if v != network.source and v != network.sink
    ]
    cuts = []
    for mask in range(1 << len(internal)):
        subset = {network.source}
        for bit_idx, vertex in enumerate(internal):
            if (mask >> bit_idx) & 1:
                subset.add(vertex)
        cuts.append(subset)
    return cuts


def enumerate_all_integer_flows(network):
    size = network.num_vertices
    upper_pairs = [(u, v) for u in range(size) for v in range(u + 1, size)]
    ranges = [
        range(-network.cap[v][u], network.cap[u][v] + 1)
        for u, v in upper_pairs
    ]
    feasible_count = 0
    max_val = None
    max_flows = []
    for values in itertools.product(*ranges):
        flow = [[0] * size for _ in range(size)]
        for (u, v), val in zip(upper_pairs, values):
            flow[u][v] = val
            flow[v][u] = -val
        if is_flow(network, flow):
            feasible_count += 1
            val = flow_val(network, flow)
            if max_val is None or val > max_val:
                max_val = val
                max_flows = [flow]
            elif val == max_val:
                max_flows.append(flow)
    return feasible_count, max_val, max_flows


def solve_lp_max_flow(network):
    size = network.num_vertices
    var_count = size * size
    obj_coeffs = [0.0] * var_count
    for w in range(size):
        obj_coeffs[network.source * size + w] = -1.0

    eq_rows = []
    eq_rhs = []

    for u in range(size):
        for v in range(u, size):
            row = [0.0] * var_count
            if u == v:
                row[u * size + u] = 1.0
            else:
                row[u * size + v] = 1.0
                row[v * size + u] = 1.0
            eq_rows.append(row)
            eq_rhs.append(0.0)

    for v in range(size):
        if v != network.source and v != network.sink:
            row = [0.0] * var_count
            for w in range(size):
                row[v * size + w] = 1.0
            eq_rows.append(row)
            eq_rhs.append(0.0)

    bounds = []
    for u in range(size):
        for v in range(size):
            bounds.append((-float(network.cap[v][u]), float(network.cap[u][v])))

    lp_res = linprog(
        obj_coeffs,
        A_eq=eq_rows,
        b_eq=eq_rhs,
        bounds=bounds,
        method="highs",
    )
    if not lp_res.success:
        return None
    return -float(lp_res.fun)


def networkx_max_flow_min_cut(network):
    digraph = nx.DiGraph()
    for u in range(network.num_vertices):
        digraph.add_node(u)
    for u in range(network.num_vertices):
        for v in range(network.num_vertices):
            if network.cap[u][v] > 0:
                digraph.add_edge(u, v, capacity=network.cap[u][v])
    nx_flow_val, _ = nx.maximum_flow(digraph, network.source, network.sink)
    nx_cut_val, _ = nx.minimum_cut(digraph, network.source, network.sink)
    return nx_flow_val, nx_cut_val


def make_diamond_network():
    cap = [[0] * 4 for _ in range(4)]
    cap[0][1] = 4
    cap[0][2] = 4
    cap[1][2] = 1
    cap[1][3] = 2
    cap[2][3] = 3
    return FlowNetwork(4, cap, source=0, sink=3)


def make_diamond_flow():
    flow = [[0] * 4 for _ in range(4)]
    flow[0][1] = 2
    flow[1][0] = -2
    flow[1][3] = 2
    flow[3][1] = -2
    flow[0][2] = 3
    flow[2][0] = -3
    flow[2][3] = 3
    flow[3][2] = -3
    return flow


def verify_diamond_claim(
    network,
    witness_flow,
    witness_cut,
    claimed_source_cut_cap,
    claimed_opt_val,
):
    failures = []
    metrics = {}

    source_cut = {network.source}
    if not is_cut(network, source_cut):
        failures.append("source_cut_invalid")
    src_cap = cut_cap(network, source_cut)
    metrics["source_cut_cap"] = src_cap
    if src_cap != claimed_source_cut_cap:
        failures.append(
            f"source_cut_cap_mismatch:{src_cap}!={claimed_source_cut_cap}"
        )

    feasible = is_flow(network, witness_flow)
    if not feasible:
        failures.append("witness_flow_not_feasible")

    w_flow_val = flow_val(network, witness_flow)
    metrics["witness_flow_val"] = w_flow_val
    if w_flow_val != claimed_opt_val:
        failures.append(
            f"witness_flow_val_mismatch:{w_flow_val}!={claimed_opt_val}"
        )
    if net_in(witness_flow, network.sink) != w_flow_val:
        failures.append("flowVal_ne_netIn_sink")

    nonneg = to_nonneg_flow(witness_flow)
    for u in range(network.num_vertices):
        for v in range(network.num_vertices):
            if not (0 <= nonneg[u][v] <= network.cap[u][v]):
                failures.append(f"nonneg_bound_failed:({u},{v})")
            if nonneg[u][v] - nonneg[v][u] != witness_flow[u][v]:
                failures.append(f"nonneg_sub_failed:({u},{v})")
            rc = res_cap(network, witness_flow, u, v)
            if rc != (network.cap[u][v] - nonneg[u][v]) + nonneg[v][u]:
                failures.append(f"resCap_formula_failed:({u},{v})")
            if rc < 0:
                failures.append(f"resCap_negative:({u},{v})")

    if not is_cut(network, witness_cut):
        failures.append("witness_cut_invalid")
    w_cut_cap = cut_cap(network, witness_cut)
    metrics["witness_cut_cap"] = w_cut_cap
    if w_cut_cap != claimed_opt_val:
        failures.append(
            f"witness_cut_cap_mismatch:{w_cut_cap}!={claimed_opt_val}"
        )
    if w_flow_val != w_cut_cap:
        failures.append("optimality_certificate_mismatch")

    cut_list = all_st_cuts(network)
    cut_capacities = []
    for subset in cut_list:
        c_cap = cut_cap(network, subset)
        cut_capacities.append((c_cap, sorted(subset)))
        if cut_flow(witness_flow, subset) != w_flow_val:
            failures.append(f"flowVal_eq_cutFlow_failed:{sorted(subset)}")
        if net_cut_nonneg(nonneg, subset) != w_flow_val:
            failures.append(f"flowVal_eq_netCut_failed:{sorted(subset)}")
        if w_flow_val > c_cap:
            failures.append(f"weak_duality_violated:{sorted(subset)}")

    min_cut_cap = min(cap_item for cap_item, _ in cut_capacities)
    min_cuts = [verts for cap_item, verts in cut_capacities if cap_item == min_cut_cap]
    metrics["min_cut_cap"] = min_cut_cap
    metrics["min_cuts"] = min_cuts
    if min_cut_cap != claimed_opt_val:
        failures.append(
            f"global_min_cut_mismatch:{min_cut_cap}!={claimed_opt_val}"
        )

    reach_cut = res_cut(network, witness_flow)
    metrics["res_cut"] = sorted(reach_cut)
    if not is_cut(network, reach_cut):
        failures.append("residual_sink_still_reachable")
    elif cut_cap(network, reach_cut) != w_flow_val:
        failures.append("residual_cut_not_saturated")
    if find_aug_path(network, witness_flow, mode="bfs") is not None:
        failures.append("augmenting_path_still_exists")

    feasible_int_count, max_int_val, max_int_flows = enumerate_all_integer_flows(
        network
    )
    metrics["feasible_int_flows"] = feasible_int_count
    metrics["max_int_flow_val"] = max_int_val
    metrics["max_int_flow_count"] = len(max_int_flows)
    if max_int_val != claimed_opt_val:
        failures.append(
            f"exhaustive_max_int_flow_mismatch:{max_int_val}!={claimed_opt_val}"
        )

    lp_opt = solve_lp_max_flow(network)
    metrics["lp_max_flow"] = lp_opt
    if lp_opt is None or abs(lp_opt - claimed_opt_val) > 1e-9:
        failures.append(f"lp_max_flow_mismatch:{lp_opt}!={claimed_opt_val}")

    ff_bfs_flow, ff_bfs_cut, ff_bfs_steps, ff_bfs_ok = run_ford_fulkerson(
        network, mode="bfs"
    )
    ff_dfs_flow, ff_dfs_cut, ff_dfs_steps, ff_dfs_ok = run_ford_fulkerson(
        network, mode="dfs"
    )
    metrics["ff_bfs_steps"] = ff_bfs_steps
    metrics["ff_dfs_steps"] = ff_dfs_steps
    if not ff_bfs_ok or flow_val(network, ff_bfs_flow) != claimed_opt_val:
        failures.append("ford_fulkerson_bfs_failed")
    if not ff_dfs_ok or flow_val(network, ff_dfs_flow) != claimed_opt_val:
        failures.append("ford_fulkerson_dfs_failed")

    nx_flow_val, nx_cut_val = networkx_max_flow_min_cut(network)
    metrics["nx_flow_val"] = nx_flow_val
    metrics["nx_cut_val"] = nx_cut_val
    if nx_flow_val != claimed_opt_val or nx_cut_val != claimed_opt_val:
        failures.append(
            f"networkx_mismatch:flow={nx_flow_val},cut={nx_cut_val}"
        )

    return len(failures) == 0, failures, metrics


def verify_loop_erasure_on_diamond(diamond_net, diamond_flow):
    zero_flow = [[0] * 4 for _ in range(4)]
    first_path = [0, 1, 3]
    if not is_aug_path(diamond_net, zero_flow, first_path):
        return False
    first_delta = bottleneck(diamond_net, zero_flow, first_path)
    if first_delta != 2:
        return False
    mid_flow = augment_flow(zero_flow, first_path, first_delta)
    if not is_flow(diamond_net, mid_flow) or flow_val(diamond_net, mid_flow) != 2:
        return False

    cyclic_walk = [0, 1, 0, 2, 3]
    if not all(
        res_cap(diamond_net, mid_flow, u, v) > 0
        for u, v in path_edges(cyclic_walk)
    ):
        return False
    simple_path = simplify_walk(cyclic_walk)
    if simple_path[0] != cyclic_walk[0] or simple_path[-1] != cyclic_walk[-1]:
        return False
    if len(set(simple_path)) != len(simple_path):
        return False
    if not set(path_edges(simple_path)).issubset(set(path_edges(cyclic_walk))):
        return False
    if not is_aug_path(diamond_net, mid_flow, simple_path):
        return False
    second_delta = bottleneck(diamond_net, mid_flow, simple_path)
    if second_delta != 3:
        return False
    final_flow = augment_flow(mid_flow, simple_path, second_delta)
    return is_flow(diamond_net, final_flow) and final_flow == diamond_flow


def main():
    diamond_net = make_diamond_network()
    diamond_flow = make_diamond_flow()
    diamond_min_cut = {0, 1, 2}

    claim_ok, claim_failures, claim_metrics = verify_diamond_claim(
        diamond_net,
        diamond_flow,
        diamond_min_cut,
        claimed_source_cut_cap=8,
        claimed_opt_val=5,
    )
    loop_erasure_ok = verify_loop_erasure_on_diamond(diamond_net, diamond_flow)

    print(f"Main claim check: ok={claim_ok}, failures={claim_failures}")
    print(f"Loop erasure check on diamondNet: ok={loop_erasure_ok}")
    print(f"Metrics: {json.dumps(claim_metrics)}")

    corrupted_flow = make_diamond_flow()
    corrupted_flow[0][1] = 3
    corrupted_flow[1][0] = -3
    corrupted_flow[1][3] = 3
    corrupted_flow[3][1] = -3

    corrupted_cap = [row[:] for row in diamond_net.cap]
    corrupted_cap[1][3] = 3
    corrupted_net = FlowNetwork(4, corrupted_cap, source=0, sink=3)

    negative_controls = [
        (
            "shifted_opt_val_to_six",
            diamond_net,
            diamond_flow,
            diamond_min_cut,
            8,
            6,
        ),
        (
            "shifted_source_cut_cap_to_seven",
            diamond_net,
            diamond_flow,
            diamond_min_cut,
            7,
            5,
        ),
        (
            "corrupted_flow_exceeding_capacity",
            diamond_net,
            corrupted_flow,
            diamond_min_cut,
            8,
            6,
        ),
        (
            "non_minimal_cut_zero_one",
            diamond_net,
            diamond_flow,
            {0, 1},
            8,
            5,
        ),
        (
            "corrupted_network_capacity_one_three",
            corrupted_net,
            diamond_flow,
            diamond_min_cut,
            8,
            5,
        ),
    ]

    rejected_count = 0
    for (
        control_label,
        ctrl_net,
        ctrl_flow,
        ctrl_cut,
        ctrl_src_cap,
        ctrl_opt_val,
    ) in negative_controls:
        ctrl_ok, ctrl_failures, _ = verify_diamond_claim(
            ctrl_net,
            ctrl_flow,
            ctrl_cut,
            claimed_source_cut_cap=ctrl_src_cap,
            claimed_opt_val=ctrl_opt_val,
        )
        print(
            f"Negative control [{control_label}]: accepted={ctrl_ok}, "
            f"rejection_reasons={ctrl_failures[:3]}"
        )
        if not ctrl_ok:
            rejected_count += 1

    all_controls_rejected = rejected_count == len(negative_controls)
    verdict = "HOLDS" if (claim_ok and loop_erasure_ok) else "FAILS"

    summary = {
        "result": verdict,
        "checked": (
            "4-vertex diamond network (n=4, s=0, t=3): source-cut capacity, witness flow "
            "feasibility/value, witness cut capacity, Flow-Cut Net Value Lemma and Weak Duality "
            "on all 4 s-t cuts, residual-cut optimality, exhaustive enumeration of all integer "
            "flows, continuous LP optimum, Ford-Fulkerson (BFS/DFS) termination and loop erasure, "
            "and NetworkX max-flow/min-cut"
        ),
        "not_checked": (
            "General theorems (i)-(v) for arbitrary n and Lean 4.37.1 kernel compilation of "
            "MaxFlowMinCut.lean without native_decide (source file not attached; Lean unavailable)"
        ),
        "control": "REJECTED" if all_controls_rejected else "ACCEPTED",
        "numbers": (
            f"source_cut_cap={claim_metrics.get('source_cut_cap')}, "
            f"witness_flow_val={claim_metrics.get('witness_flow_val')}, "
            f"witness_cut_cap={claim_metrics.get('witness_cut_cap')}, "
            f"min_cut_cap={claim_metrics.get('min_cut_cap')}, "
            f"max_int_flow_val={claim_metrics.get('max_int_flow_val')}, "
            f"feasible_int_flows={claim_metrics.get('feasible_int_flows')}, "
            f"max_int_flow_count={claim_metrics.get('max_int_flow_count')}, "
            f"lp_max_flow={claim_metrics.get('lp_max_flow')}, "
            f"ff_bfs_steps={claim_metrics.get('ff_bfs_steps')}, "
            f"ff_dfs_steps={claim_metrics.get('ff_dfs_steps')}, "
            f"nx_flow={claim_metrics.get('nx_flow_val')}, "
            f"nx_cut={claim_metrics.get('nx_cut_val')}, "
            f"controls_rejected={rejected_count}/{len(negative_controls)}"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
