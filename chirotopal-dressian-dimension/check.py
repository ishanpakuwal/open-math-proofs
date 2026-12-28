"""Independent numeric check of the counterexample to Conjecture 13.6 of arXiv:2212.11243.

For n = 11..15 and every residue c it (1) builds the vectors, (2) reads the chirotope off their
determinants, (3) tests the chi-tropical Pluecker relations directly, over every ordering of
every four labels, at random points of the cone, (4) computes the dimension of the cone's span,
and (5) computes the number of algebraically independent 3x3 minors from a Jacobian mod a prime.
It shares no code with the Lean proof."""
import itertools, math, random
import numpy as np
random.seed(1)
P = 2**31 - 1

def rank_mod(rows, p=P):
    rows = [np.array([x % p for x in r], dtype=object) for r in rows]
    rank, col, ncol = 0, 0, len(rows[0])
    while rank < len(rows) and col < ncol:
        piv = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if piv is None: col += 1; continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        rows[rank] = rows[rank] * pow(int(rows[rank][col]), -1, p) % p
        for i in range(rank + 1, len(rows)):
            if rows[i][col]: rows[i] = (rows[i] - rows[i][col] * rows[rank]) % p
        rank += 1; col += 1
    return rank

def minors_rank(n):
    X = [[random.randrange(P) for _ in range(n)] for _ in range(3)]
    rows = []
    for J in itertools.combinations(range(n), 3):
        row = [0] * (3 * n)
        for a in range(3):
            for b in range(3):
                r = [i for i in range(3) if i != a]; c = [J[i] for i in range(3) if i != b]
                row[3 * J[b] + a] = (-1) ** (a + b) * (X[r[0]][c[0]] * X[r[1]][c[1]] - X[r[0]][c[1]] * X[r[1]][c[0]])
        rows.append(row)
    return rank_mod(rows)

for n in range(11, 16):
    tri = list(itertools.combinations(range(n), 3))
    d = minors_rank(n)
    for c in range(n) if n <= 13 else (0, 1):
        th = [math.pi * (i - (c + .5) / 3) / n for i in range(n)]
        v = [(math.cos(t), math.sin(t), math.sin(3 * t)) for t in th]
        chi, low = {}, 9
        for J in itertools.permutations(range(n), 3):
            x = float(np.linalg.det([v[i] for i in J])); low = min(low, abs(x)); chi[J] = 1 if x > 0 else -1
        S = [J for J in tri if (sum(J) - c) % n == 0]
        bad = active = 0
        for trial in range(2):
            x = [random.randint(-50, 50) for _ in range(n)]
            s = {J: random.randint(1, 50) for J in S}
            pi = {J: s.get(J, 0) + sum(x[i] for i in J) for J in tri}
            q = lambda *J: pi[tuple(sorted(J))]
            for L in range(n):
                for a, b, e, f in itertools.permutations([i for i in range(n) if i != L], 4):
                    m = chi[L, a, e] * chi[L, b, f]
                    if chi[L, a, b] * chi[L, e, f] == m == chi[L, a, f] * chi[L, b, e]:
                        active += 1
                        bad += q(L, a, e) + q(L, b, f) != min(q(L, a, b) + q(L, e, f), q(L, a, f) + q(L, b, e))
        gens = [[int(J == I) for J in tri] for I in S] + [[int(i in J) for J in tri] for i in range(n)]
        dim = rank_mod(gens)
        assert bad == 0 and active > 0 and dim == len(S) + n and d == 3 * n - 8 and low > 1e-9
        if c < 2:
            print(f"n={n} c={c}: special triples {len(S)}, conjectured dimension {2*(n-4)}, cone spans {dim}, "
                  f"independent minors {d}, relations tested {active}, violations {bad}, smallest |det| {low:.1e}", flush=True)
    print(f"n={n}: all residues tested pass" + ("" if n <= 13 else " (c = 0, 1 only)"), flush=True)
