r"""Checks for: coloring complexes of graphs (Steingrimsson 2001) up to 7 vertices.
Needs networkx (graph atlas, VF2).  Run: python3 check.py
Complex: Delta_G = chains  {} < S1 < ... < Sk < [d]  (proper nonempty subsets) such that some
block S_{i}\S_{i-1} (S0={}, S_{k+1}=[d]) contains both ends of an edge of G.
Facets = maximal chains with one 2-element step that is an edge (Steingrimsson, Thm 14)."""
import itertools, networkx as nx
from math import factorial as f, comb
from collections import Counter
from networkx.algorithms.isomorphism import GraphMatcher

def facets(d, edges):
    F = set()
    for (i, j) in edges:
        rest = [v for v in range(d) if v not in (i, j)]
        for perm in itertools.permutations(rest + ['e']):
            S, ch = set(), []
            for a in perm[:-1]:
                S |= {i, j} if a == 'e' else {a}
                ch.append(frozenset(S))
            F.add(frozenset(ch))
    return F

def incidence(F):
    G = nx.Graph()
    for k, fc in enumerate(F):
        G.add_node(('F', k), t=0)
        for v in fc:
            G.add_node(v, t=1); G.add_edge(('F', k), v)
    return G

def iso(d, E1, E2):
    return GraphMatcher(incidence(facets(d, E1)), incidence(facets(d, E2)),
                        node_match=lambda a, b: a['t'] == b['t']).is_isomorphic()

def invariant(d, edges):
    """Isomorphism invariant: multiset over complex vertices S of
    (number of facets through S, sorted list of that number for 1-skeleton neighbours)."""
    em = [(1 << i) | (1 << j) for i, j in edges]; full = (1 << d) - 1
    has = lambda B: any(e & B == e for e in em)
    ein = lambda B: sum(e & B == e for e in em)
    V = [S for S in range(1, full) if has(S) or has(full ^ S)]
    deg = {}
    for S in V:
        s = bin(S).count('1')
        deg[S] = ein(S) * f(s-1) * f(d-s) + ein(full ^ S) * f(s) * f(d-s-1)
    # sanity: degree formula agrees with facet enumeration (small d only)
    nb = {S: [] for S in V}
    for S in V:
        for T in V:
            if S != T and S & T == S and (has(S) or has(T ^ S) or has(full ^ T)):
                nb[S].append(T); nb[T].append(S)
    return tuple(sorted(Counter((deg[S], tuple(sorted(deg[T] for T in nb[S])))
                                for S in V).items()))

# 1. degree formula vs enumeration, d = 5, 6
for d in (5, 6):
    for E in ([(0, 1), (0, 2)], [(0, 1), (2, 3)], [(0, 1), (1, 2), (2, 0), (3, 4)]):
        c = Counter(v for fc in facets(d, E) for v in fc)
        em = [(1 << i) | (1 << j) for i, j in E]; full = (1 << d) - 1
        for S, k in c.items():
            m = sum(1 << x for x in S); s = len(S)
            a = sum(e & m == e for e in em); b = sum(e & (full ^ m) == e for e in em)
            assert k == a*f(s-1)*f(d-s) + b*f(s)*f(d-s-1)
print("degree formula OK")

# 2. Steingrimsson's two-edge claim: isomorphic for d = 4 only
for d in (4, 5, 6):
    print("d =", d, " P3 vs 2K2 complexes isomorphic:", iso(d, [(0, 1), (0, 2)], [(0, 1), (2, 3)]))

# 3. d = 4: all graphs, full isomorphism test
gs = [g for g in nx.graph_atlas_g() if g.number_of_nodes() == 4 and g.number_of_edges() > 0]
pairs = [(sorted(g.edges()), sorted(h.edges())) for g, h in itertools.combinations(gs, 2)
         if g.number_of_edges() == h.number_of_edges() and iso(4, list(g.edges()), list(h.edges()))]
print("d = 4 isomorphic pairs of non-isomorphic graphs:", pairs)

# 4. d = 5, 6, 7: invariant separates all graphs with at least one edge
for d in (5, 6, 7):
    gs = [g for g in nx.graph_atlas_g() if g.number_of_nodes() == d and g.number_of_edges() > 0]
    seen = Counter((g.number_of_edges(), invariant(d, list(g.edges()))) for g in gs)
    print("d =", d, ":", len(gs), "graphs,", len(seen), "distinct invariants")
    assert len(seen) == len(gs)

# 5. sum of squared facet-degrees: difference (shared pair) - (disjoint pair) > 0 for d >= 5
def C(n, k): return comb(n, k) if 0 <= k <= n else 0
for d in range(4, 40):
    a = lambda s: f(s-1)*f(d-s) if 1 <= s <= d else 0
    b = lambda s: f(s)*f(d-s-1) if 0 <= s <= d-1 else 0
    sh = sum(C(d-3, s-3)*a(s)**2 + C(d-3, s)*b(s)**2 for s in range(1, d))
    dj = sum(C(d-4, s-4)*a(s)**2 + C(d-4, s)*b(s)**2 + 2*C(d-4, s-2)*a(s)*b(s) for s in range(1, d))
    m = d - 4
    closed = 2*f(m)*sum((2*t-m)*(t+1)*(t+2)*f(t+1)*(m+1-t)*f(m+1-t) for t in range(m+1))
    assert sh - dj == closed and ((sh - dj > 0) == (d >= 5))
print("sum-of-squares identity and sign OK for 4 <= d < 40")
