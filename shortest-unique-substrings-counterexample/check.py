"""Independent brute-force check, straight from the definition of point SUSs
(Mieno, Inenaga, Bannai, CPM 2017).  Positions are 0-based; an interval is (start, length).

A substring S[i:i+L] is a SUS for position p if it occurs exactly once in S, its occurrence
contains p, and every substring of S that contains p and is shorter occurs at least twice.
PS(S) is the set of all intervals that are a SUS for some position."""
import itertools, sys

def occ(S, i, L):
    u = S[i:i+L]
    return sum(1 for k in range(len(S) - L + 1) if S[k:k+L] == u)

def is_sus(S, p, i, L):
    n = len(S)
    if not (L > 0 and i + L <= n and i <= p < i + L and occ(S, i, L) == 1):
        return False
    return all(occ(S, a, M) >= 2
               for M in range(1, L) for a in range(max(0, p - M + 1), min(p, n - M) + 1))

def PS(S):
    n = len(S)
    return {(i, L) for i in range(n) for L in range(1, n - i + 1)
            if any(is_sus(S, p, i, L) for p in range(i, i + L))}

def bound(S):
    return len(S) + len(set(S)) - 2

print("1. the two small counterexamples")
for w in ["abbbc", "aabaaaabb"]:
    P = PS(w)
    print(f"   {w}: n = {len(w)}, letters = {len(set(w))}, |PS| = {len(P)}, n + sigma - 2 = {bound(w)}")
    print("     intervals (start, length):", sorted(P))

print("2. the family S(t, k) = aabaaaab c (b d_1)(b d_2)...(b d_t) b^k, compared with n + sigma - 1")
bad = 0
for t in range(0, 7):
    for k in range(2, 15):
        S = [0,0,1,0,0,0,0,1,2] + sum(([1, 3 + j] for j in range(t)), []) + [1] * k
        P = PS(S)
        if len(P) != len(S) + len(set(S)) - 1:
            bad += 1
            print("   unexpected", t, k, len(P))
print(f"   t = 0..6, k = 2..14: {7*13} strings, mismatches {bad}")

print("3. exhaustive maxima over all strings (letters up to renaming)")
def words(n, s):
    def rec(pre, mx):
        if len(pre) == n:
            yield pre; return
        for a in range(min(mx + 2, s)):
            yield from rec(pre + (a,), max(mx, a))
    yield from rec((), -1)
for s, N in [(2, 15), (3, 10)]:
    for n in range(1, N + 1):
        best = max(len(PS(w)) for w in words(n, s))
        print(f"   sigma = {s}, n = {n:2d}: max |PS| = {best:2d}, n + sigma - 2 = {n + s - 2:2d}"
              + ("   <-- exceeds" if best > n + s - 2 else ""))
