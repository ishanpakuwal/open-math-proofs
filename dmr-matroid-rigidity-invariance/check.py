"""Checks for the answer to Develin-Martin-Reiner, Question 8.2 (math/0503050).

Two representations of the uniform matroid U_{3,6} over Q:
  E1: six points on the conic y^2 = xz, v = (1, t, t^2), t = 0..5
  E2: six points in general position, not on a conic.
Both represent U_{3,6} (every 3 vectors independent).
R_d(M) is the matroid of the rows v_i (x) phi(v_i), phi a generic d x 3 matrix.
We compute the rank of the 6 x 3d rigidity matrix exactly with random integer phi
(a lower bound for the generic rank) and the rank of {v_i (x) v_i} (an upper bound,
since v (x) phi(v) = (I (x) phi)(v (x) v)).
"""
from fractions import Fraction
from itertools import combinations
import random

def rank(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def det3(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]))

E1 = [(1, t, t*t) for t in range(6)]
E2 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, 2, 3), (1, 3, 7)]

def tensor(v, w):
    return [a * b for a in v for b in w]

def rig_rank(E, d, trials=3):
    best = 0
    for _ in range(trials):
        phi = [[random.randint(-50, 50) for _ in range(3)] for _ in range(d)]
        rows = [tensor(v, [sum(phi[i][j]*v[j] for j in range(3)) for i in range(d)]) for v in E]
        best = max(best, rank(rows))
    return best

random.seed(0)
for name, E in (("conic", E1), ("general", E2)):
    assert all(det3(*T) != 0 for T in combinations(E, 3)), name  # U_{3,6}
    vv = rank([tensor(v, v) for v in E])
    print(name, "rank of v(x)v:", vv, " rank of R_d rows for d=3..6:", [rig_rank(E, d) for d in range(3, 7)])
# Expected: conic 5 and [5,5,5,5]; general 6 and [6,6,6,6].
# So the full ground set is dependent in R_d(M1) and independent in R_d(M2) for every d >= 3.

# Example 8.3 of the paper (3x3 grid, rank 3): R_3 bases are the 6-sets except the
# complements of the 8 affine lines; a complement of a line lies on a pair of lines (a conic).
G = [(1, a, b) for a in range(3) for b in range(3)]
bad = [S for S in combinations(range(9), 6) if rank([tensor(G[i], G[i]) for i in S]) < 6]
print("grid 6-sets dependent in R_infinity:", len(bad))
