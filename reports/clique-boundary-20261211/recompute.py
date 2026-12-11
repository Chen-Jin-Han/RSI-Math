"""Fresh reviewer recomputation from arXiv:2601.01869v1, (5)-(8).

No imports from either prior author's script or Lean file. Standard library only.
Permutation tuple lists vertices from lowest to highest rank; z tuples are in
vertex order (0,1,2). Exhaust all 6 orders and all 8 binary z assignments.
"""
import hashlib
import itertools
import json
import platform
from pathlib import Path


def main():
    vertices = tuple(range(3))
    original_edges = {frozenset(pair) for pair in itertools.combinations(vertices, 2)}
    removed_edges = {frozenset((0, 1))}
    residual_edges = original_edges - removed_edges
    p = 2
    rows = []
    for order in itertools.permutations(vertices):
        position = {vertex: index for index, vertex in enumerate(order)}
        outgoing = {u: [v for v in vertices if position[u] < position[v]] for u in vertices}
        feasible = []
        for z in itertools.product((0, 1), repeat=3):
            lhs5 = [z[u] + sum(frozenset((u, v)) in removed_edges for v in outgoing[u]) for u in vertices]
            lhs6 = [[u, v, z[u] + int(frozenset((u, v)) in removed_edges)] for u in vertices for v in outgoing[u]]
            if all(lhs >= 1 for lhs in lhs5) and all(entry[2] <= 1 for entry in lhs6) and sum(z) <= p:
                feasible.append({"z_vertex_order": z, "eq5_lhs": lhs5, "eq6_lhs_u_v_value": lhs6, "eq7_lhs": sum(z), "eq8": all(v in (0, 1) for v in z)})
        assert len(feasible) == 1, (order, feasible)
        # A's exact witness: zero iff some outgoing edge is removed.
        expected = tuple(int(not any(frozenset((u, v)) in removed_edges for v in outgoing[u])) for u in vertices)
        assert tuple(feasible[0]["z_vertex_order"]) == expected
        assert feasible[0]["eq7_lhs"] == p
        rows.append({"order_low_to_high": order, "outgoing": outgoing, "feasible_assignments": feasible})
    cliques = [subset for size in range(4) for subset in itertools.combinations(vertices, size)
               if all(frozenset(pair) in residual_edges for pair in itertools.combinations(subset, 2))]
    assert (0, 2) in cliques and len((0, 2)) >= p
    assert max(map(len, cliques)) == 2
    assert len(rows) == 6
    # Source provenance is recorded separately; this finite computation requires
    # no paper download or machine-specific path.
    manifest = json.loads(Path(__file__).with_name("manifest.json").read_text(encoding="utf8"))
    result = {"reviewer": "clique_review independent fresh-context agent", "python": platform.python_version(),
              "source_sha256_recorded_in_manifest": manifest["source_text_sha256"],
              "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "original_K3_edges": sorted(map(sorted, original_edges)), "removed_edges": [[0, 1]], "p": p,
              "permutations_checked": 6, "binary_assignments_checked": 48, "orders": rows,
              "residual_edges": sorted(map(sorted, residual_edges)), "all_residual_cliques": cliques,
              "maximum_residual_clique_size": 2, "A_residual_witness": [0, 2],
              "literal_no_clique_ge_p": False, "corrected_no_clique_gt_p": True,
              "result": "PASS: same K3 witness satisfies (5)-(8) for every order and refutes literal >=p conclusion only"}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
