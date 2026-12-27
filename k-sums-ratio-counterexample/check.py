# Exact check of the counterexamples to Griffiths' Question 1.2.
from itertools import combinations
def ksums(A, k): return {sum(c) for c in combinations(A, k)}
for k, A in [(3, [0, 1, 6, 7, 8, 10, 17, 18]), (4, [1, 5, 13, 17, 32, 38, 40, 41, 65, 70])]:
    n = len(A); a = len(ksums(A, k + 1)); b = len(ksums(A, k))
    print(f"k={k} n={n} A={A}: |(k+1)^A|={a}, |k^A|={b}; (k+1)*{a}={(k+1)*a} > (n-k)*{b}={(n-k)*b}: {(k+1)*a > (n-k)*b}")
