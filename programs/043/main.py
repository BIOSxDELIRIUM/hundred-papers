#!/usr/bin/env python3
"""Independent exact-arithmetic verifier for the finite computational claims
of 'Structural, Spectral, Imprimitivity, and Automorphism Obstructions for a
Moore Graph of Degree 57':
  1. Vertex (64) and edge (125) association-scheme structure-constant identities
     (Propositions 28 & 29).
     - Statically extracts supplied p^(v) and p^(e) literal tables from
       ./paper/anc/ as pure data (zero execution of authors' code), verifies
       them directly against all triple-sum, homomorphism, valency, symmetry,
       and nonnegativity conditions, and checks exact agreement with the unique
       tensors forced by the printed (k, m, P).
     - If literal supplied tables are absent from both the paper text and
       ./paper/anc/, checks the unique tensors forced by the printed (k, m, P)
       and honestly reports PART rather than HOLDS.
  2. 4-cell rational PSD scan on 0..343 (10,320 nonempty principal minors) and
     sharp failure on 344..399 (Proposition 30).
  3. Complete 19-semiprime displacement census over {3, 5, 7, 11, 13, 19}
     including the C_15 24 -> 17 spectral cut (Propositions 10 & 31).
"""

from __future__ import annotations

import ast
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import re


# ---------------------------------------------------------------------------
# Part 1: Association-scheme structure constants (Propositions 28 & 29)
# ---------------------------------------------------------------------------

VERTEX_V = 3192
VERTEX_K = [1, 55, 56, 3080]
VERTEX_M = [1, 56, 1672, 1463]
VERTEX_P = [
    [1, 55, 56, 3080],
    [1, 55, -1, -55],
    [1, -1, 7, -7],
    [1, -1, -8, 8],
]

EDGE_V = 3136
EDGE_K = [1, 55, 2970, 55, 55]
EDGE_M = [1, 1617, 55, 55, 1408]
EDGE_P = [
    [1, 55, 2970, 55, 55],
    [1, 7, -6, -1, -1],
    [1, -1, -54, 55, -1],
    [1, -1, -54, -1, 55],
    [1, -8, 9, -1, -1],
]


def derive_unique_p_from_P(
    v_count: int,
    k: list[int],
    m: list[int],
    P: list[list[int]],
) -> tuple[bool, list[list[list[int]]] | None, str]:
    """Compute the unique structure constants forced by P^T diag(m) P = |V| diag(k)."""
    n = len(k)
    p = [[[0] * n for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            for t in range(n):
                lhs = sum(m[h] * P[h][i] * P[h][j] * P[h][t] for h in range(n))
                denom = v_count * k[t]
                if denom <= 0 or lhs % denom != 0:
                    return False, None, f"non-integral unique p_({i},{j})^{t}"
                p[i][j][t] = lhs // denom
    return True, p, "ok"


def verify_scheme_table(
    v_count: int,
    k: list[int],
    m: list[int],
    P: list[list[int]],
    p_table: list[list[list[int]]],
) -> tuple[bool, dict]:
    """Independently verify ALL identities of Propositions 28/29 on a GIVEN p_table.

    Never overwrites p_table from P; any single corrupted entry in p_table or P
    causes rejection.
    """
    n = len(k)
    if (
        len(m) != n
        or len(P) != n
        or any(len(row) != n for row in P)
        or len(p_table) != n
        or any(len(mat) != n for mat in p_table)
        or any(len(vec) != n for mat in p_table for vec in mat)
    ):
        return False, {"reason": "dimension mismatch"}
    if sum(k) != v_count or sum(m) != v_count:
        return False, {"reason": "valency or multiplicity sum mismatch"}

    # Orthogonality: P^T diag(m) P = |V| diag(k)
    for i in range(n):
        for j in range(n):
            lhs = sum(m[h] * P[h][i] * P[h][j] for h in range(n))
            rhs = v_count * k[i] if i == j else 0
            if lhs != rhs:
                return False, {"reason": f"orthogonality failed at ({i},{j})"}

    # Nonnegativity, symmetry, and triple-sum identities on the given p_table
    triple_ok = 0
    for i in range(n):
        for j in range(n):
            for t in range(n):
                val = p_table[i][j][t]
                if not isinstance(val, int) or isinstance(val, bool):
                    return False, {"reason": f"non-integer p_({i},{j})^{t}"}
                if val < 0:
                    return False, {"reason": f"negative p_({i},{j})^{t} = {val}"}
                if val != p_table[j][i][t]:
                    return False, {"reason": f"asymmetry at ({i},{j},{t})"}
                lhs = sum(m[h] * P[h][i] * P[h][j] * P[h][t] for h in range(n))
                rhs = v_count * k[t] * val
                if lhs != rhs:
                    return False, {
                        "reason": f"triple-sum mismatch at ({i},{j},{t}): lhs={lhs}, rhs={rhs}"
                    }
                triple_ok += 1

    # Homomorphism identities: P_{hi} P_{hj} = sum_t p_{ij}^t P_{ht}
    hom_ok = 0
    for h in range(n):
        for i in range(n):
            for j in range(n):
                lhs = P[h][i] * P[h][j]
                rhs = sum(p_table[i][j][t] * P[h][t] for t in range(n))
                if lhs != rhs:
                    return False, {"reason": f"homomorphism failed at ({h},{i},{j})"}
                hom_ok += 1

    # Valency sums: sum_t p_{ij}^t k_t = k_i k_j
    val_ok = 0
    for i in range(n):
        for j in range(n):
            lhs = sum(p_table[i][j][t] * k[t] for t in range(n))
            rhs = k[i] * k[j]
            if lhs != rhs:
                return False, {"reason": f"valency sum failed at ({i},{j})"}
            val_ok += 1

    return True, {
        "n_classes": n - 1,
        "triple_sum_ok": triple_ok,
        "homomorphism_ok": hom_ok,
        "valency_ok": val_ok,
        "min_p": min(p_table[i][j][t] for i in range(n) for j in range(n) for t in range(n)),
        "max_p": max(p_table[i][j][t] for i in range(n) for j in range(n) for t in range(n)),
    }


# ---------------------------------------------------------------------------
# Purely static data extractor for supplied p^(v), p^(e) tables in ./paper/anc
# (reads literal tables only; never imports or executes any author code)
# ---------------------------------------------------------------------------

def _is_plain_int(x: object) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _static_eval_ast(node: ast.AST, env: dict[str, object]) -> object:
    if isinstance(node, ast.Constant):
        if _is_plain_int(node.value) or isinstance(node.value, str):
            return node.value
        raise ValueError("unsupported constant")
    if isinstance(node, ast.UnaryOp):
        v = _static_eval_ast(node.operand, env)
        if not _is_plain_int(v):
            raise ValueError("non-int unary")
        if isinstance(node.op, ast.USub):
            return -v
        if isinstance(node.op, ast.UAdd):
            return +v
        raise ValueError("unsupported unary op")
    if isinstance(node, ast.BinOp):
        a = _static_eval_ast(node.left, env)
        b = _static_eval_ast(node.right, env)
        if not (_is_plain_int(a) and _is_plain_int(b)):
            raise ValueError("non-int binop")
        if isinstance(node.op, ast.Add):
            return a + b
        if isinstance(node.op, ast.Sub):
            return a - b
        if isinstance(node.op, ast.Mult):
            return a * b
        raise ValueError("unsupported binop")
    if isinstance(node, ast.Name):
        if node.id in env:
            return env[node.id]
        raise ValueError("unknown name")
    if isinstance(node, (ast.List, ast.Tuple)):
        return [_static_eval_ast(elt, env) for elt in node.elts]
    if isinstance(node, ast.Dict):
        out = {}
        for k_node, v_node in zip(node.keys, node.values):
            if k_node is None:
                raise ValueError("dict unpack")
            kv = _static_eval_ast(k_node, env)
            if isinstance(kv, list):
                kv = tuple(kv)
            out[kv] = _static_eval_ast(v_node, env)
        return out
    raise ValueError("unsupported ast node")


def _to_raw_cube(val: object, n: int) -> list[list[list[int]]] | None:
    if isinstance(val, (list, tuple)):
        # 3D: n x n x n
        if (
            len(val) == n
            and all(isinstance(a, (list, tuple)) and len(a) == n for a in val)
            and all(
                isinstance(b, (list, tuple)) and len(b) == n and all(_is_plain_int(c) for c in b)
                for a in val
                for b in a
            )
        ):
            return [[[int(c) for c in b] for b in a] for a in val]
        # 2D: (n*n) x n
        if (
            len(val) == n * n
            and all(isinstance(a, (list, tuple)) and len(a) == n and all(_is_plain_int(c) for c in a) for a in val)
        ):
            return [[[int(val[i * n + j][t]) for t in range(n)] for j in range(n)] for i in range(n)]
        # 2D: n x (n*n)
        if (
            len(val) == n
            and all(isinstance(a, (list, tuple)) and len(a) == n * n and all(_is_plain_int(c) for c in a) for a in val)
        ):
            return [[[int(val[i][j * n + t]) for t in range(n)] for j in range(n)] for i in range(n)]
        # 1D: n**3
        if len(val) == n ** 3 and all(_is_plain_int(c) for c in val):
            return [
                [[int(val[(i * n + j) * n + t]) for t in range(n)] for j in range(n)]
                for i in range(n)
            ]
    if isinstance(val, dict) and len(val) >= 10:
        # Dict {(i,j,t): int} (dense or sparse)
        if all(
            isinstance(k, tuple)
            and len(k) == 3
            and all(_is_plain_int(c) and 0 <= c < n for c in k)
            and _is_plain_int(v)
            for k, v in val.items()
        ):
            cube = [[[0] * n for _ in range(n)] for _ in range(n)]
            for (a, b, c), v in val.items():
                cube[a][b][c] = int(v)
            return cube
        # Dict {(i,j): [n ints]}
        if all(
            isinstance(k, tuple)
            and len(k) == 2
            and all(_is_plain_int(c) and 0 <= c < n for c in k)
            and isinstance(v, (list, tuple))
            and len(v) == n
            and all(_is_plain_int(x) for x in v)
            for k, v in val.items()
        ):
            cube = [[[0] * n for _ in range(n)] for _ in range(n)]
            for (a, b), vec in val.items():
                for c in range(n):
                    cube[a][b][c] = int(vec[c])
            return cube
        # Dict {i: n x n ints}
        if len(val) == n and all(
            _is_plain_int(k)
            and 0 <= k < n
            and isinstance(v, (list, tuple))
            and len(v) == n
            and all(isinstance(row, (list, tuple)) and len(row) == n and all(_is_plain_int(x) for x in row) for row in v)
            for k, v in val.items()
        ):
            return [[[int(val[a][b][c]) for c in range(n)] for b in range(n)] for a in range(n)]
    return None


def _match_scheme_cube(
    raw: list[list[list[int]]],
    expected_k: list[int],
) -> tuple[str, list[list[list[int]]], int, int] | None:
    """Identify standard axis convention (ijt / itj / tij) via 0-class boundary signature.

    Does not repair or symmetrize interior entries; detects supplied tables even if
    several entries are corrupted.
    """
    n = len(expected_k)
    total_boundary = n ** 3 - (n - 1) ** 3
    best: tuple[int, str, list[list[list[int]]]] | None = None

    conventions = (
        ("ijt", lambda i, j, t: raw[i][j][t]),
        ("itj", lambda i, j, t: raw[i][t][j]),
        ("tij", lambda i, j, t: raw[t][i][j]),
    )
    for mode, getter in conventions:
        p = [[[getter(i, j, t) for t in range(n)] for j in range(n)] for i in range(n)]
        score = 0
        for i in range(n):
            for j in range(n):
                for t in range(n):
                    if i != 0 and j != 0 and t != 0:
                        continue
                    if i == 0:
                        exp = 1 if j == t else 0
                    elif j == 0:
                        exp = 1 if i == t else 0
                    else:  # t == 0
                        exp = expected_k[i] if i == j else 0
                    if p[i][j][t] == exp:
                        score += 1
        diag_t0 = [p[i][i][0] for i in range(1, n)]
        val_hits = sum(1 for v in expected_k[1:] if v in diag_t0)
        if val_hits >= 2 and score >= int(0.85 * total_boundary):
            if best is None or score > best[0]:
                best = (score, mode, p)

    if best is None:
        return None
    return best[1], best[2], best[0], total_boundary


def _scan_python_file_for_tables(
    path: Path,
    results: dict[int, list[dict]],
) -> None:
    try:
        src = path.read_text(encoding="utf-8", errors="replace")
        tree = ast.parse(src)
    except (OSError, SyntaxError):
        return

    env: dict[str, object] = {}

    def record(name: str, val: object) -> None:
        low = name.lower()
        if any(tok in low for tok in ("bad", "corrupt", "neg", "wrong", "fake")):
            return
        for n, expected_k in ((4, VERTEX_K), (5, EDGE_K)):
            raw = _to_raw_cube(val, n)
            if raw is None:
                continue
            matched = _match_scheme_cube(raw, expected_k)
            if matched is not None:
                mode, p, score, total = matched
                results[n].append({
                    "source": str(path),
                    "symbol": name,
                    "axis_mode": mode,
                    "boundary_match": f"{score}/{total}",
                    "table": p,
                })

    def walk_stmts(stmts: list[ast.stmt]) -> None:
        for stmt in stmts:
            if isinstance(stmt, ast.Assign):
                try:
                    val = _static_eval_ast(stmt.value, env)
                except ValueError:
                    val = None
                if val is not None:
                    for tgt in stmt.targets:
                        if isinstance(tgt, ast.Name):
                            env[tgt.id] = val
                            record(tgt.id, val)
            elif isinstance(stmt, ast.AnnAssign) and stmt.value is not None:
                try:
                    val = _static_eval_ast(stmt.value, env)
                except ValueError:
                    val = None
                if val is not None and isinstance(stmt.target, ast.Name):
                    env[stmt.target.id] = val
                    record(stmt.target.id, val)
            elif isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                walk_stmts(stmt.body)
            elif isinstance(stmt, (ast.If, ast.For, ast.AsyncFor, ast.While, ast.With, ast.AsyncWith)):
                walk_stmts(stmt.body)
                if hasattr(stmt, "orelse"):
                    walk_stmts(stmt.orelse)
            elif isinstance(stmt, ast.Try):
                walk_stmts(stmt.body)
                for h in stmt.handlers:
                    walk_stmts(h.body)
                walk_stmts(stmt.orelse)
                walk_stmts(stmt.finalbody)

    walk_stmts(tree.body)


_LEAN_MATCH_ARM = re.compile(
    r"\|\s*(?:⟨\s*)?([0-4_])(?:\s*,\s*_?\s*⟩)?\s*,\s*"
    r"(?:⟨\s*)?([0-4_])(?:\s*,\s*_?\s*⟩)?\s*,\s*"
    r"(?:⟨\s*)?([0-4_])(?:\s*,\s*_?\s*⟩)?\s*=>\s*(-?\d+)"
)


def _scan_lean_text_for_tables(
    path: Path,
    results: dict[int, list[dict]],
) -> None:
    try:
        src = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return

    # Strip single-line Lean comments
    cleaned = re.sub(r"--[^\n]*", "", src)
    blocks = re.split(r"(?m)^(?=(?:private\s+|noncomputable\s+)?(?:def|abbrev|theorem|lemma|example)\s+)", cleaned)

    for block in blocks:
        header_match = re.match(r"(?:private\s+|noncomputable\s+)?(?:def|abbrev|theorem|lemma|example)\s+([^\s:(]+)", block)
        sym = header_match.group(1) if header_match else "<anonymous>"
        low = sym.lower()
        if any(tok in low for tok in ("bad", "corrupt", "neg", "wrong", "fake")):
            continue

        # 1) Match-arm definitions: | i, j, t => val
        arms = _LEAN_MATCH_ARM.findall(block)
        if len(arms) >= 10:
            explicit: dict[tuple[int, int, int], int] = {}
            default_val: int | None = None
            max_idx = -1
            for a, b, c, v_str in arms:
                v = int(v_str)
                if a == "_" and b == "_" and c == "_":
                    default_val = v
                elif a != "_" and b != "_" and c != "_":
                    ia, ib, ic = int(a), int(b), int(c)
                    max_idx = max(max_idx, ia, ib, ic)
                    explicit[(ia, ib, ic)] = v
            for n, expected_k in ((4, VERTEX_K), (5, EDGE_K)):
                if max_idx >= n:
                    continue
                if len(explicit) == n ** 3 or (default_val is not None and len(explicit) >= 10):
                    fill = 0 if default_val is None else default_val
                    raw = [[[fill] * n for _ in range(n)] for _ in range(n)]
                    for (ia, ib, ic), v in explicit.items():
                        raw[ia][ib][ic] = v
                    matched = _match_scheme_cube(raw, expected_k)
                    if matched is not None:
                        mode, p, score, total = matched
                        results[n].append({
                            "source": str(path),
                            "symbol": f"{sym} (match-arms)",
                            "axis_mode": mode,
                            "boundary_match": f"{score}/{total}",
                            "table": p,
                        })

        # 2) Nested bracket literals: ![...], #[...], [...]
        depth = 0
        start = -1
        for idx, ch in enumerate(block):
            if ch == "[":
                if depth == 0:
                    start = idx
                depth += 1
            elif ch == "]":
                if depth > 0:
                    depth -= 1
                    if depth == 0 and start >= 0:
                        chunk = block[start:idx + 1]
                        start = -1
                        if not (80 <= len(chunk) <= 12000):
                            continue
                        norm = chunk.replace("![", "[").replace("#[", "[")
                        norm = re.sub(r"\(\s*(-\d+)\s*\)", r"\1", norm)
                        if not re.fullmatch(r"[\s0-9,\-\[\]]+", norm):
                            continue
                        try:
                            val = ast.literal_eval(norm)
                        except (SyntaxError, ValueError):
                            continue
                        for n, expected_k in ((4, VERTEX_K), (5, EDGE_K)):
                            raw = _to_raw_cube(val, n)
                            if raw is None:
                                continue
                            matched = _match_scheme_cube(raw, expected_k)
                            if matched is not None:
                                mode, p, score, total = matched
                                results[n].append({
                                    "source": str(path),
                                    "symbol": f"{sym} (literal)",
                                    "axis_mode": mode,
                                    "boundary_match": f"{score}/{total}",
                                    "table": p,
                                })


def find_supplied_scheme_tables(root: Path = Path("./paper/anc")) -> tuple[dict[int, list[dict]], list[str]]:
    results: dict[int, list[dict]] = {4: [], 5: []}
    scanned: list[str] = []
    if not root.exists():
        return results, scanned
    for path in sorted(root.rglob("*")):
        if not path.is_file():
            continue
        if path.name == "lean-toolchain.txt":
            continue
        scanned.append(str(path))
        if path.suffix == ".py":
            _scan_python_file_for_tables(path, results)
        elif path.suffix in (".txt", ".lean"):
            _scan_lean_text_for_tables(path, results)

    # Deduplicate identical tables from the same source
    for n in (4, 5):
        seen = set()
        deduped = []
        for item in results[n]:
            key = (item["source"], str(item["table"]))
            if key not in seen:
                seen.add(key)
                deduped.append(item)
        results[n] = deduped
    return results, scanned


# ---------------------------------------------------------------------------
# Part 2: Four-cell rational PSD scan (Proposition 30)
# ---------------------------------------------------------------------------

def det_int(mat: list[list[int]]) -> int:
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    total = 0
    for c in range(n):
        val = mat[0][c]
        if val == 0:
            continue
        sub = [row[:c] + row[c + 1:] for row in mat[1:]]
        total += (val if c % 2 == 0 else -val) * det_int(sub)
    return total


def is_psd_exact(mat: list[list[int]]) -> bool:
    """Exact symmetric rational PSD test via diagonal-pivot Schur elimination."""
    n = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False
    for i in range(n):
        piv = A[i][i]
        if piv < 0:
            return False
        if piv == 0:
            for j in range(i + 1, n):
                if A[i][j] != 0:
                    return False
            continue
        for j in range(i + 1, n):
            factor = A[j][i] / piv
            if factor == 0:
                continue
            for k in range(i + 1, n):
                A[j][k] -= factor * A[i][k]
    return True


def build_four_cell(t: int) -> tuple[list[int], list[list[int]], list[list[int]], list[list[int]]]:
    s = [t, 400 - t, 400 - t, 2450 + t]
    E = [[0] * 4 for _ in range(4)]
    E[0][3] = E[3][0] = 57 * t
    E[1][2] = E[2][1] = 8 * (400 - t)
    E[1][3] = E[3][1] = 49 * (400 - t)
    E[2][3] = E[3][2] = 49 * (400 - t)
    E[3][3] = 57 * (2450 + t) - 57 * t - 98 * (400 - t)

    M7 = [
        [(400 * s[i] if i == j else 0) + 50 * E[i][j] - s[i] * s[j] for j in range(4)]
        for i in range(4)
    ]
    Mm8 = [
        [(455 * s[i] if i == j else 0) - 65 * E[i][j] + s[i] * s[j] for j in range(4)]
        for i in range(4)
    ]
    return s, E, M7, Mm8


def quad_form(x: list[int], M: list[list[int]]) -> int:
    n = len(x)
    return sum(x[i] * M[i][j] * x[j] for i in range(n) for j in range(n))


def check_four_cell_psd(
    pass_lo: int = 0,
    pass_hi: int = 343,
    fail_lo: int = 344,
    fail_hi: int = 399,
) -> tuple[bool, dict]:
    subsets = [idx for size in range(1, 5) for idx in combinations(range(4), size)]
    assert len(subsets) == 15

    # Structural invariants across full range (degree <= 2 polynomials in t)
    lo_all = min(pass_lo, fail_lo)
    hi_all = max(pass_hi, fail_hi)
    for t in range(lo_all, hi_all + 1):
        s, E, M7, Mm8 = build_four_cell(t)
        if sum(s) != 3250:
            return False, {"reason": f"sum(s) != 3250 at t={t}"}
        for i in range(4):
            if sum(E[i]) != 57 * s[i]:
                return False, {"reason": f"E row sum mismatch at t={t}, i={i}"}
            if sum(M7[i]) != 0 or sum(Mm8[i]) != 0:
                return False, {"reason": f"M row sum nonzero at t={t}, i={i}"}
            for j in range(4):
                if E[i][j] != E[j][i] or M7[i][j] != M7[j][i] or Mm8[i][j] != Mm8[j][i]:
                    return False, {"reason": f"symmetry failed at t={t}"}

    # Positive range: all 15 principal minors of M7 and Mm8 >= 0, and exact PSD
    minors_checked = 0
    for t in range(pass_lo, pass_hi + 1):
        _, _, M7, Mm8 = build_four_cell(t)
        for M, name in ((M7, "M7"), (Mm8, "M-8")):
            for idx in subsets:
                sub = [[M[r][c] for c in idx] for r in idx]
                d = det_int(sub)
                minors_checked += 1
                if d < 0:
                    return False, {"reason": f"negative minor at t={t}, {name}, idx={idx}: {d}"}
            if not is_psd_exact(M):
                return False, {"reason": f"exact PSD failed at t={t}, {name}"}

    # Negative range: {0,3} minor of M_{-8}(t) < 0 and explicit witness x^T M_{-8}(t) x < 0
    fail_checked = 0
    for t in range(fail_lo, fail_hi + 1):
        _, _, _, Mm8 = build_four_cell(t)
        minor_03 = det_int([[Mm8[0][0], Mm8[0][3]], [Mm8[3][0], Mm8[3][3]]])
        if minor_03 >= 0:
            return False, {"reason": f"{{0,3}} minor nonnegative at t={t}: {minor_03}"}
        if is_psd_exact(Mm8):
            return False, {"reason": f"M-8 unexpectedly PSD at t={t}"}
        x_canon = [-Mm8[0][3], 0, 0, Mm8[0][0]]
        x_paper = [1255 - t, 0, 0, t + 455]
        if quad_form(x_canon, Mm8) >= 0 or quad_form(x_paper, Mm8) >= 0:
            return False, {"reason": f"negative witness failed at t={t}"}
        fail_checked += 1

    return True, {
        "pass_range": [pass_lo, pass_hi],
        "minors_checked": minors_checked,
        "fail_range": [fail_lo, fail_hi],
        "fail_count": fail_checked,
    }


# ---------------------------------------------------------------------------
# Part 3: Complete 19-semiprime displacement census (Propositions 10 & 31)
# ---------------------------------------------------------------------------

PRIMES = [3, 5, 7, 11, 13, 19]


def integral_traces(a0: int, a1: int) -> tuple[int, int] | None:
    num7 = 8 * a0 + a1 - 65
    num_m8 = 7 * a0 - a1 + 50
    if num7 % 15 != 0 or num_m8 % 15 != 0:
        return None
    return (num7 // 15, num_m8 // 15)


def prime_profiles(
    p: int,
    n_verts: int = 3250,
    mult_7: int = 1729,
    mult_m8: int = 1520,
) -> list[tuple[int, int, int]]:
    if p == 3:
        return [(10, 0, 15)]
    if p == 11:
        return [(5, 55, 5)]
    if p == 13:
        return [(0, 65, 0)]
    if p == 19:
        return [(1, 57, 0)]
    if p == 5:
        out = []
        for a0, ef in ((0, 0), (5, 5), (50, 175)):
            for a1 in range(0, 501):
                if 2 * a1 + 58 * a0 > n_verts + 2 * ef:
                    continue
                tr = integral_traces(a0, a1)
                if tr is None:
                    continue
                c7, cm8 = tr
                if (mult_7 - c7) % 5 == 0 and (mult_m8 - cm8) % 5 == 0:
                    out.append((a0, a1, ef))
        return out
    if p == 7:
        out = []
        for a0 in range(2, 59, 7):
            a1 = 7 * a0 + 35
            ef = a0 - 1
            if 3 * a1 + 58 * a0 <= n_verts + 2 * ef:
                if integral_traces(a0, a1) is not None:
                    out.append((a0, a1, ef))
        return out
    raise ValueError(f"Unsupported prime {p}")


def allowed_shapes(max_a0: int) -> list[tuple[int, int]]:
    shapes = [(0, 0), (1, 0), (5, 5), (10, 15), (50, 175)]
    for a0 in range(2, max_a0 + 1):
        shapes.append((a0, a0 - 1))
    return sorted({s for s in shapes if s[0] <= max_a0})


def shape_info(a0: int, ef: int) -> tuple[str, tuple[int, ...], bool] | None:
    if (a0, ef) == (0, 0):
        return ("empty", (), True)
    if (a0, ef) == (1, 0):
        return ("K1", (0,), True)
    if a0 >= 2 and ef == a0 - 1:
        return ("star", (a0 - 1, 1), True)
    if (a0, ef) == (5, 5):
        return ("C5", (2,), False)
    if (a0, ef) == (10, 15):
        return ("Petersen", (3,), False)
    if (a0, ef) == (50, 175):
        return ("HoSi", (7,), False)
    return None


def subshape_compatible(F_pair: tuple[int, int], H_pair: tuple[int, int], r: int) -> bool:
    Fa, Fe = F_pair
    Ha, He = H_pair
    Fi = shape_info(Fa, Fe)
    Hi = shape_info(Ha, He)
    if Fi is None or Hi is None:
        return False
    if Fa > Ha or Fe > He:
        return False
    if (Ha - Fa) % r != 0 or (He - Fe) % r != 0:
        return False

    F_kind, F_degs, F_acyc = Fi
    H_kind, H_degs, H_acyc = Hi
    if H_acyc and not F_acyc:
        return False
    if F_kind == "empty":
        return True
    if H_kind in ("K1", "C5", "Petersen", "HoSi"):
        dH = H_degs[0]
        return all(dF <= dH and (dH - dF) % r == 0 for dF in F_degs)
    if H_kind == "star":
        m = Ha - 1
        if F_kind == "K1":
            return (m % r == 0) or (1 % r == 0)
        if F_kind == "star":
            k = Fa - 1
            return k <= m and ((m - k) % r == 0)
        return False
    return False


def nonfree_x_options(a0_y: int, p: int, a0_g: int) -> list[tuple[int, int]]:
    if a0_y == a0_g:
        return [(0, 0)]
    if (a0_y, p, a0_g) == (10, 5, 0):
        return [(5, 5)]
    if (a0_y, p, a0_g) == (50, 7, 1):
        return [(7, 7)]
    return []


def nonfree_y_options(a0_x: int, ef_x: int, q: int, a0_g: int) -> list[tuple[int, int]]:
    if a0_x == a0_g:
        return [(0, 0)]
    if ef_x + 1 == a0_x and a0_g == 1:
        return [(0, 0)]
    if (a0_x, q, a0_g) == (5, 5, 0):
        return [(5, 0), (0, 5)]
    return []


def cyclic_schur_ok(
    p: int,
    q: int,
    px: tuple[int, int, int],
    py: tuple[int, int, int],
    pg: tuple[int, int, int],
    n_verts: int = 3250,
    n_edges: int = 92625,
    mult_7: int = 1729,
    mult_m8: int = 1520,
) -> bool:
    tx = integral_traces(px[0], px[1])
    ty = integral_traces(py[0], py[1])
    tg = integral_traces(pg[0], pg[1])
    if tx is None or ty is None or tg is None:
        return False
    rows = [
        (n_verts, px[0], py[0], pg[0]),
        (n_edges, px[2], py[2], pg[2]),
        (mult_7, tx[0], ty[0], tg[0]),
        (mult_m8, tx[1], ty[1], tg[1]),
    ]
    pq = p * q
    for d0, X, Y, Z in rows:
        for i in (-1, p - 1):
            for j in (-1, q - 1):
                val = d0 + i * X + j * Y + i * j * Z
                if val < 0 or val % pq != 0:
                    return False
    return True


def frobenius_schur_ok(
    p: int,
    q: int,
    px: tuple[int, int, int],
    py: tuple[int, int, int],
    n_verts: int = 3250,
    n_edges: int = 92625,
    mult_7: int = 1729,
    mult_m8: int = 1520,
) -> bool:
    tx = integral_traces(px[0], px[1])
    ty = integral_traces(py[0], py[1])
    if tx is None or ty is None:
        return False
    rows = [
        (n_verts, px[0], py[0]),
        (n_edges, px[2], py[2]),
        (mult_7, tx[0], ty[0]),
        (mult_m8, tx[1], ty[1]),
    ]
    pq = p * q
    for d0, X, Y in rows:
        v1 = d0 + (p - 1) * X + p * (q - 1) * Y
        v2 = d0 + (p - 1) * X - p * Y
        v3 = d0 - X
        if v1 < 0 or v1 % pq != 0:
            return False
        if v2 < 0 or v2 % pq != 0:
            return False
        if v3 < 0 or v3 % p != 0:
            return False
    return True


def enumerate_cyclic(
    p: int,
    q: int,
    n_verts: int = 3250,
    n_edges: int = 92625,
    mult_7: int = 1729,
    mult_m8: int = 1520,
) -> list[tuple[tuple[int, int, int], tuple[int, int, int], tuple[int, int, int]]]:
    pq = p * q
    found: set[tuple[tuple[int, int, int], tuple[int, int, int], tuple[int, int, int]]] = set()
    profs_p = prime_profiles(p, n_verts, mult_7, mult_m8)
    profs_q = prime_profiles(q, n_verts, mult_7, mult_m8)

    for px in profs_p:
        for py in profs_q:
            for a0_g, ef_g in allowed_shapes(min(px[0], py[0])):
                if not subshape_compatible((a0_g, ef_g), (py[0], py[2]), p):
                    continue
                if not subshape_compatible((a0_g, ef_g), (px[0], px[2]), q):
                    continue
                F_num = n_verts + a0_g - px[0] - py[0]
                if F_num < 0 or F_num % pq != 0:
                    continue
                F = F_num // pq
                nfx_opts = nonfree_x_options(py[0], p, a0_g)
                nfy_opts = nonfree_y_options(px[0], px[2], q, a0_g)
                for nfx1, nfx2 in nfx_opts:
                    if px[1] < nfx1 or (px[1] - nfx1) % pq != 0:
                        continue
                    kx = (px[1] - nfx1) // pq
                    for nfy1, nfy2 in nfy_opts:
                        if py[1] < nfy1 or (py[1] - nfy1) % pq != 0:
                            continue
                        ky = (py[1] - nfy1) // pq
                        rem_F = F - ((p - 1) // 2) * kx - ((q - 1) // 2) * ky
                        if rem_F < 0:
                            continue
                        coeff_kg = ((p - 1) * (q - 1)) // 2
                        max_kg = rem_F // coeff_kg
                        for kg in range(0, max_kg + 1):
                            a1_g = nfx1 + nfy1 + pq * kg
                            kg2_num = a1_g - nfx2 - nfy2
                            if kg2_num < 0 or kg2_num % pq != 0:
                                continue
                            pg = (a0_g, a1_g, ef_g)
                            if cyclic_schur_ok(p, q, px, py, pg, n_verts, n_edges, mult_7, mult_m8):
                                found.add((px, py, pg))
    return sorted(found)


def enumerate_frobenius(
    p: int,
    q: int,
    n_verts: int = 3250,
    n_edges: int = 92625,
    mult_7: int = 1729,
    mult_m8: int = 1520,
) -> list[tuple[tuple[int, int, int], tuple[int, int, int]]]:
    if (p - 1) % q != 0:
        return []
    found = []
    for px in prime_profiles(p, n_verts, mult_7, mult_m8):
        for py in prime_profiles(q, n_verts, mult_7, mult_m8):
            if frobenius_schur_ok(p, q, px, py, n_verts, n_edges, mult_7, mult_m8):
                found.append((px, py))
    return sorted(found)


def check_c15_standalone(mult_7: int = 1729, mult_m8: int = 1520) -> tuple[bool, list[tuple[int, int]]]:
    """Direct check of Proposition 10's standalone predicate A_15(a_1(5), a_1(15))."""
    pairs = []
    for tx in range(7):
        a1_5 = 50 + 75 * tx
        if (a1_5 - 5) % 15 != 0:
            continue
        kx = (a1_5 - 5) // 15
        for kg in range(55):
            if 4 * kg + 2 * kx > 216:
                continue
            a1_15 = 5 + 15 * kg
            tr_x = integral_traces(0, a1_5)
            tr_y = integral_traces(10, 0)
            tr_g = integral_traces(0, a1_15)
            if tr_x is None or tr_y is None or tr_g is None:
                continue
            ok_mult = True
            for d0, X, Y, Z in (
                (mult_7, tr_x[0], tr_y[0], tr_g[0]),
                (mult_m8, tr_x[1], tr_y[1], tr_g[1]),
            ):
                for i in (-1, 4):
                    for j in (-1, 2):
                        val = d0 + i * X + j * Y + i * j * Z
                        if val < 0 or val % 15 != 0:
                            ok_mult = False
            if ok_mult:
                pairs.append((a1_5, a1_15))
    return (len(pairs) == 24 and sum(1 for _, b in pairs if b <= 500) == 17), sorted(pairs)


def check_semiprime_census(
    n_verts: int = 3250,
    n_edges: int = 92625,
    mult_7: int = 1729,
    mult_m8: int = 1520,
    expected_frob_counts: dict[int, int] | None = None,
) -> tuple[bool, dict]:
    if expected_frob_counts is None:
        expected_frob_counts = {21: 6, 39: 1, 55: 19, 57: 1}

    cyclic_results: dict[int, list] = {}
    frob_results: dict[int, list] = {}

    for idx_q, q in enumerate(PRIMES):
        for p in PRIMES[idx_q + 1:]:
            pq = p * q
            cyclic_results[pq] = enumerate_cyclic(p, q, n_verts, n_edges, mult_7, mult_m8)
            if (p - 1) % q == 0:
                frob_results[pq] = enumerate_frobenius(p, q, n_verts, n_edges, mult_7, mult_m8)

    expected_zero_cyclic = {21, 33, 39, 57, 65, 77, 91, 95, 133, 143, 209, 247}
    expected_c15_elim = [
        (50, 680),
        (125, 530),
        (125, 755),
        (200, 605),
        (275, 680),
        (350, 530),
        (425, 605),
    ]
    expected_c35 = [((16, 147, 15), (50, 175, 175), (1, 42, 0))]
    expected_c55 = [((5, 55, 5), (5, 385, 5), (5, 55, 5))]
    expected_f39 = [((0, 65, 0), (10, 0, 15))]
    expected_f57 = [((1, 57, 0), (10, 0, 15))]

    c15_all = cyclic_results[15]
    c15_surv = [t for t in c15_all if t[2][1] <= 500]
    c15_elim = sorted((t[0][1], t[2][1]) for t in c15_all if t[2][1] > 500)
    c15_pairs = sorted((t[0][1], t[2][1]) for t in c15_all)

    ok_a15, a15_pairs = check_c15_standalone(mult_7, mult_m8)

    zero_cyclic = {pq for pq, lst in cyclic_results.items() if len(lst) == 0}
    frob_counts = {pq: len(lst) for pq, lst in frob_results.items()}

    ok = (
        len(cyclic_results) == 15
        and len(frob_results) == 4
        and zero_cyclic == expected_zero_cyclic
        and len(c15_all) == 24
        and len(c15_surv) == 17
        and c15_elim == expected_c15_elim
        and ok_a15
        and a15_pairs == c15_pairs
        and cyclic_results[35] == expected_c35
        and cyclic_results[55] == expected_c55
        and frob_counts == expected_frob_counts
        and frob_results[39] == expected_f39
        and frob_results[57] == expected_f57
    )

    return ok, {
        "cyclic_counts": {pq: len(lst) for pq, lst in sorted(cyclic_results.items())},
        "zero_cyclic_count": len(zero_cyclic),
        "c15_total": len(c15_all),
        "c15_surviving": len(c15_surv),
        "c15_eliminated": c15_elim,
        "c35_profiles": cyclic_results[35],
        "c55_profiles": cyclic_results[55],
        "frob_counts": dict(sorted(frob_counts.items())),
        "f39_profiles": frob_results[39],
        "f57_profiles": frob_results[57],
    }


def main() -> None:
    # 1. Part 1: Scheme structure constants (check supplied tables in ./paper/anc if present)
    found_tables, scanned_files = find_supplied_scheme_tables(Path("./paper/anc"))
    print(
        f"[1-scan] Scanned {len(scanned_files)} files in ./paper/anc: "
        f"supplied p^(v) candidates={len(found_tables[4])}, "
        f"supplied p^(e) candidates={len(found_tables[5])}"
    )

    ok_uv, p_v_unique, msg_uv = derive_unique_p_from_P(VERTEX_V, VERTEX_K, VERTEX_M, VERTEX_P)
    ok_ue, p_e_unique, msg_ue = derive_unique_p_from_P(EDGE_V, EDGE_K, EDGE_M, EDGE_P)
    if not ok_uv or p_v_unique is None or not ok_ue or p_e_unique is None:
        raise RuntimeError(f"Unique p derivation failed: v={msg_uv}, e={msg_ue}")

    supplied_v_found = len(found_tables[4]) > 0
    supplied_e_found = len(found_tables[5]) > 0

    if supplied_v_found:
        ok_v = True
        info_v_list = []
        for item in found_tables[4]:
            ok_item, info_item = verify_scheme_table(
                VERTEX_V, VERTEX_K, VERTEX_M, VERTEX_P, item["table"]
            )
            matches_unique = item["table"] == p_v_unique
            ok_v = ok_v and ok_item and matches_unique
            info_v_list.append({
                "source": item["source"],
                "symbol": item["symbol"],
                "axis_mode": item["axis_mode"],
                "ok": ok_item,
                "matches_unique": matches_unique,
                **info_item,
            })
        p_v_ref = found_tables[4][0]["table"]
        info_v = info_v_list[0]
        print(f"[1a] Supplied vertex 3-class scheme tables verified: ok={ok_v} {info_v_list}")
    else:
        ok_v, info_v = verify_scheme_table(VERTEX_V, VERTEX_K, VERTEX_M, VERTEX_P, p_v_unique)
        p_v_ref = p_v_unique
        print(
            f"[1a] No literal supplied p^(v) table in paper text or ./paper/anc; "
            f"verified unique p^(v) forced by printed P^(v): ok={ok_v} {info_v}"
        )

    if supplied_e_found:
        ok_e = True
        info_e_list = []
        for item in found_tables[5]:
            ok_item, info_item = verify_scheme_table(
                EDGE_V, EDGE_K, EDGE_M, EDGE_P, item["table"]
            )
            matches_unique = item["table"] == p_e_unique
            ok_e = ok_e and ok_item and matches_unique
            info_e_list.append({
                "source": item["source"],
                "symbol": item["symbol"],
                "axis_mode": item["axis_mode"],
                "ok": ok_item,
                "matches_unique": matches_unique,
                **info_item,
            })
        p_e_ref = found_tables[5][0]["table"]
        info_e = info_e_list[0]
        print(f"[1b] Supplied edge   4-class scheme tables verified: ok={ok_e} {info_e_list}")
    else:
        ok_e, info_e = verify_scheme_table(EDGE_V, EDGE_K, EDGE_M, EDGE_P, p_e_unique)
        p_e_ref = p_e_unique
        print(
            f"[1b] No literal supplied p^(e) table in paper text or ./paper/anc; "
            f"verified unique p^(e) forced by printed P^(e): ok={ok_e} {info_e}"
        )

    # 2. Part 2: Four-cell rational PSD scan
    ok_psd, info_psd = check_four_cell_psd(0, 343, 344, 399)
    print(f"[2]  Four-cell PSD 0..343 / fail 344..399: ok={ok_psd} {info_psd}")

    # 3. Part 3: 19-semiprime displacement census
    ok_cen, info_cen = check_semiprime_census()
    print(
        f"[3]  19-semiprime census: ok={ok_cen} zero_cyclic={info_cen['zero_cyclic_count']} "
        f"C15={info_cen['c15_total']}->{info_cen['c15_surviving']} "
        f"C35={len(info_cen['c35_profiles'])} C55={len(info_cen['c55_profiles'])} "
        f"Frob={info_cen['frob_counts']}"
    )

    # 4. Negative controls (all must be rejected by the same checking functions)
    P_v_bad = [row[:] for row in VERTEX_P]
    P_v_bad[2][2] = 8  # corrupted eigenmatrix entry (true: 7)
    neg_v_P, neg_v_P_info = verify_scheme_table(VERTEX_V, VERTEX_K, VERTEX_M, P_v_bad, p_v_ref)

    P_e_bad = [row[:] for row in EDGE_P]
    P_e_bad[1][1] = 6  # corrupted eigenmatrix entry (true: 7)
    neg_e_P, neg_e_P_info = verify_scheme_table(EDGE_V, EDGE_K, EDGE_M, P_e_bad, p_e_ref)

    # Corrupt ONE entry of p^(v) and p^(e) while keeping true (k, m, P) untouched
    p_v_bad = [[vec[:] for vec in mat] for mat in p_v_ref]
    p_v_bad[2][2][3] += 1
    neg_v_p, neg_v_p_info = verify_scheme_table(VERTEX_V, VERTEX_K, VERTEX_M, VERTEX_P, p_v_bad)

    p_e_bad = [[vec[:] for vec in mat] for mat in p_e_ref]
    p_e_bad[1][1][2] += 1
    neg_e_p, neg_e_p_info = verify_scheme_table(EDGE_V, EDGE_K, EDGE_M, EDGE_P, p_e_bad)

    neg_psd_hi, neg_psd_hi_info = check_four_cell_psd(0, 344, 345, 399)
    neg_psd_lo, neg_psd_lo_info = check_four_cell_psd(0, 342, 343, 399)
    neg_cen_n, _ = check_semiprime_census(n_verts=3251)
    neg_cen_f, _ = check_semiprime_census(expected_frob_counts={21: 6, 39: 1, 55: 18, 57: 1})

    neg_controls = {
        "corrupted_vertex_P": neg_v_P,
        "corrupted_edge_P": neg_e_P,
        "corrupted_vertex_p_table": neg_v_p,
        "corrupted_edge_p_table": neg_e_p,
        "shifted_psd_pass_hi_344": neg_psd_hi,
        "shifted_psd_fail_lo_343": neg_psd_lo,
        "shifted_census_n3251": neg_cen_n,
        "shifted_frob55_count_18": neg_cen_f,
    }
    print(f"[NC] Negative controls (all must be False): {neg_controls}")
    print(
        f"     Details: vP={neg_v_P_info}, eP={neg_e_P_info}, "
        f"vp={neg_v_p_info}, ep={neg_e_p_info}, "
        f"psd_hi={neg_psd_hi_info}, psd_lo={neg_psd_lo_info}"
    )

    all_pos_ok = ok_v and ok_e and ok_psd and ok_cen
    all_neg_rejected = all(not v for v in neg_controls.values())
    both_supplied = supplied_v_found and supplied_e_found

    if not all_pos_ok:
        result_status = "FAILS"
    elif both_supplied:
        result_status = "HOLDS"
    else:
        result_status = "PART"

    if both_supplied:
        part1_checked = (
            f"supplied 64-entry p^(v) ({found_tables[4][0]['source']}:{found_tables[4][0]['symbol']}) "
            f"and 125-entry p^(e) ({found_tables[5][0]['source']}:{found_tables[5][0]['symbol']}) "
            f"tables verified directly against all triple-sum, homomorphism, valency, symmetry, and "
            f"nonnegativity identities and matched to unique tensors from printed P^(v), P^(e)"
        )
        part1_missing = ""
    else:
        missing_which = []
        if not supplied_v_found:
            missing_which.append("p^(v)")
        if not supplied_e_found:
            missing_which.append("p^(e)")
        part1_checked = (
            "unique 64-entry p^(v) and 125-entry p^(e) forced by printed (k, m, P) verified for all "
            "triple-sum, homomorphism, valency, symmetry, and nonnegativity identities"
        )
        part1_missing = (
            f"literal supplied {' and '.join(missing_which)} table(s) not printed in paper text "
            f"and not found as static literals in ./paper/anc/ (hosted only in external archive); "
        )

    summary = {
        "result": result_status,
        "checked": (
            f"{part1_checked}; "
            "all 10,320 nonempty principal minors and exact rational PSD on 0..343 plus "
            "{0,3}-minor/vector witnesses on 344..399; "
            "complete 19-semiprime cyclic and Frobenius displacement census (including C_15 24->17 cut)"
        ),
        "not_checked": (
            f"{part1_missing}"
            "general symbolic proofs in Sections 2-4 (Hoffman-Singleton, Brauer trace-rank, wreath no-go, "
            "gauge stabilizer, and theorems conditional on existence of Gamma)"
        ),
        "control": "REJECTED" if all_neg_rejected else "ACCEPTED",
        "numbers": (
            f"supplied_tables_found=(v:{supplied_v_found},e:{supplied_e_found}), "
            f"scheme_eqs={info_v.get('triple_sum_ok', 0)}+{info_e.get('triple_sum_ok', 0)}=189, "
            f"psd_minors={info_psd.get('minors_checked', 0)}, fail_t={info_psd.get('fail_count', 0)}, "
            f"cyclic_zero={info_cen['zero_cyclic_count']}, C15={info_cen['c15_total']}->{info_cen['c15_surviving']}, "
            f"C35={len(info_cen['c35_profiles'])}, C55={len(info_cen['c55_profiles'])}, "
            f"F21={info_cen['frob_counts'].get(21)}, F39={info_cen['frob_counts'].get(39)}, "
            f"F55={info_cen['frob_counts'].get(55)}, F57={info_cen['frob_counts'].get(57)}"
        ),
    }
    print(json.dumps(summary, ensure_ascii=True))


if __name__ == "__main__":
    main()
