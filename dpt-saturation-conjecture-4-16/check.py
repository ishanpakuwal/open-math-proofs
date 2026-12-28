"""Independent check of sat(n, T_3^2) = sat(n, [T_3^2, T_3^3]) = 3n - 2 for small n.

1. The construction (empty set, singletons, [n], pairs {1,i} and {i,n}) is saturated for n = 2..9.
2. A SAT solver finds no saturated family with at most 3n - 3 members, and finds one with 3n - 2.
Usage: python3 check.py [largest n for part 2, default 5]
"""
import sys
from itertools import combinations
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

PAIRS = [(1, 1, 0), (1, 0, 1), (0, 1, 1)]
F = {"T32": PAIRS, "T32T33": PAIRS + [(1, 1, 1)]}

def trace(S, T):
    return tuple(S >> t & 1 for t in T)

def contains(M, pats, n):
    return any(set(pats) <= {trace(S, T) for S in M} for T in combinations(range(n), 3))

def saturated(M, pats, n):
    return not contains(M, pats, n) and all(Y in M or contains(M | {Y}, pats, n) for Y in range(1 << n))

def construction(n):
    M = {0, (1 << n) - 1} | {1 << i for i in range(n)}
    for i in range(1, n - 1):
        M |= {1 | 1 << i, 1 << i | 1 << (n - 1)}
    return M

def solve(n, pats, k):
    """a saturated family with at most k members, or None"""
    x = {S: S + 1 for S in range(1 << n)}
    top = 1 << n
    clauses, e = [], {}
    for T in combinations(range(n), 3):
        for p in pats:
            top += 1
            e[T, p] = top
            members = [x[S] for S in x if trace(S, T) == p]
            clauses.append([-top] + members)
            clauses += [[-m, top] for m in members]
        clauses.append([-e[T, p] for p in pats])
    for Y in x:
        options = [x[Y]]
        for T in combinations(range(n), 3):
            if trace(Y, T) in pats:
                top += 1
                options.append(top)
                clauses += [[-top, e[T, p]] for p in pats if p != trace(Y, T)]
        clauses.append(options)
    card = CardEnc.atmost(list(x.values()), k, top_id=top, encoding=EncType.seqcounter)
    with Cadical153(bootstrap_with=clauses + card.clauses) as s:
        if not s.solve():
            return None
        model = set(s.get_model())
    return {S for S in x if x[S] in model}

for name, pats in F.items():
    for n in range(2, 10):
        M = construction(n)
        assert len(M) == 3 * n - 2 and saturated(M, pats, n)
    print(name, "construction saturated with 3n - 2 members for n = 2..9")
    for n in range(3, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 6):
        small, best = solve(n, pats, 3 * n - 3), solve(n, pats, 3 * n - 2)
        assert small is None and best is not None and saturated(best, pats, n) and len(best) == 3 * n - 2
        print(name, "n =", n, "minimum", 3 * n - 2)
