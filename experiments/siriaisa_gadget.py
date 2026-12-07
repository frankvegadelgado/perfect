"""Siriaisa on the gadget graph h(H): does |D| <= i(h(H)) + (1 - eps0) * tau(H) hold?

For every test graph H without isolated vertices the script
  1. builds h(H) (every edge uv becomes the path u-a-b-c-d-v plus the square b-x-y-c),
  2. computes tau(H) exactly (n - maximum independent set, via a maximum clique of the complement),
     so that i(h(H)) = tau(H) + 2m by the identity of the paper,
  3. runs siriaisa on h(H), checks that the output is an independent dominating set,
  4. reports gap = |D| - i(h(H)), the ratio gap / tau(H), theta = 1 - gap / tau(H),
     and the size of the vertex cover decoded from D against tau(H).
The guarantee |D| <= i + (1 - eps0) tau holds on an instance exactly when gap / tau < 1.

Run:  python experiments/siriaisa_gadget.py            (default sizes)
      python experiments/siriaisa_gadget.py --max-n 28 --seeds 20 --verify-identity
Needs networkx and siriaisa (pip install siriaisa).
"""
from __future__ import annotations

import argparse
import itertools
import sys

import networkx as nx

try:
    from siriaisa import algorithm as sir
except ImportError:  # siriaisa not installed
    sys.exit("siriaisa is not installed: pip install siriaisa")


def gadget_graph(H: nx.Graph) -> nx.Graph:
    """h(H): vertices of H plus six gadget vertices per edge."""
    G = nx.Graph()
    G.add_nodes_from(("v", u) for u in H.nodes())
    for k, (u, v) in enumerate(H.edges()):
        a, b, c, d, x, y = (("g", k, t) for t in "abcdxy")
        G.add_edges_from([(("v", u), a), (a, b), (b, c), (c, d), (d, ("v", v)),
                          (b, x), (x, y), (y, c)])
    return G


def tau(H: nx.Graph) -> int:
    """Exact minimum vertex cover size."""
    clique, _ = nx.max_weight_clique(nx.complement(H), weight=None)
    return H.number_of_nodes() - len(clique)


def decode(H: nx.Graph, D: set) -> set:
    """Vertex cover of H from an IDS D of h(H): D on V(H) plus one end of each uncovered edge."""
    C = {u for (t, *rest) in D if t == "v" for u in rest}
    for u, v in H.edges():
        if u not in C and v not in C:
            C.add(u)
    return C


def min_ids_size(G: nx.Graph) -> int:
    """Exact i(G) by brute force (tiny graphs only)."""
    nodes = list(G.nodes())
    for r in range(1, len(nodes) + 1):
        for S in itertools.combinations(nodes, r):
            if sir.verify_independent_dominating_set(G, set(S)):
                return r
    return 0


def instances(max_n: int, seeds: int):
    for n in range(3, max_n + 1):
        yield f"path{n}", nx.path_graph(n)
        yield f"cycle{n}", nx.cycle_graph(n)
        yield f"star{n}", nx.star_graph(n - 1)
        yield f"K{n}", nx.complete_graph(n)
    yield "petersen", nx.petersen_graph()
    for n in range(6, max_n + 1, 2):
        for d in (3, 4, 5, 6):
            if d < n:
                for s in range(seeds):
                    yield f"reg{d}_n{n}_s{s}", nx.random_regular_graph(d, n, seed=s)
    for n in range(6, max_n + 1, 2):
        for p in (0.1, 0.2, 0.35, 0.5):
            for s in range(seeds):
                yield f"gnp{p}_n{n}_s{s}", nx.gnp_random_graph(n, p, seed=s)
    for n in range(6, max_n + 1, 2):
        for s in range(seeds):
            yield f"tree{n}_s{s}", nx.random_labeled_tree(n, seed=s) if hasattr(nx, "random_labeled_tree") else nx.random_tree(n, seed=s)
    for n in (8, 12, 16, 20):
        for s in range(seeds):
            yield f"planar{n}_s{s}", nx.random_regular_graph(3, n, seed=100 + s)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-n", type=int, default=24, help="largest |V(H)|")
    ap.add_argument("--seeds", type=int, default=10)
    ap.add_argument("--verify-identity", action="store_true",
                    help="also check i(h(H)) = tau(H)+2m by brute force (only for |V(h(H))| <= 24)")
    args = ap.parse_args()

    print(f"{'instance':22} {'n':>3} {'m':>3} {'tau':>4} {'i=tau+2m':>8} {'|D|':>5} {'gap':>4} {'gap/tau':>8} {'|C_D|':>6} {'|C_D|/tau':>9}")
    worst = None
    violations = 0
    count = 0
    for name, H in instances(args.max_n, args.seeds):
        H = H.copy()
        H.remove_nodes_from(list(nx.isolates(H)))
        if H.number_of_edges() == 0:
            continue
        H = nx.convert_node_labels_to_integers(H)
        n, m, t = H.number_of_nodes(), H.number_of_edges(), tau(H)
        G = gadget_graph(H)
        opt = t + 2 * m
        if args.verify_identity and G.number_of_nodes() <= 24:
            assert min_ids_size(G) == opt, f"identity fails on {name}"
        D = sir.find_independent_dominating_set(G)
        assert sir.verify_independent_dominating_set(G, D), f"not an IDS on {name}"
        C = decode(H, D)
        assert all(u in C or v in C for u, v in H.edges()), f"decode failed on {name}"
        assert len(C) + 2 * m <= len(D), f"decoding bound fails on {name}"
        gap = len(D) - opt
        r = gap / t
        count += 1
        if r >= 1:
            violations += 1
        if worst is None or r > worst[0]:
            worst = (r, name)
        print(f"{name:22} {n:3d} {m:3d} {t:4d} {opt:8d} {len(D):5d} {gap:4d} {r:8.3f} {len(C):6d} {len(C)/t:9.3f}")

    print()
    print(f"instances: {count}")
    print(f"largest gap/tau: {worst[0]:.3f} on {worst[1]}  (the guarantee with some eps0 > 0 needs gap/tau < 1 everywhere)")
    print(f"instances with gap/tau >= 1: {violations}")
    print("Note: a finite experiment cannot establish the guarantee on all graphs; one instance with gap/tau >= 1 refutes it.")


if __name__ == "__main__":
    main()
