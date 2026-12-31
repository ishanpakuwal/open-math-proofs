"""Checks the counting lemma behind the lower bound: for each even n < 12k (k >= 2),
compute the path counts P(H) = E(H) - O(H) of the 2q components H of the B-move graph
(class c = x mod 2k, parity of t + y with t = x div 2k), and report the first component with P <= 0.
Prints the n that survive (expected: 4k and 8k only)."""
import sys
def comps_ok(k, n):
    q = 2*k
    for c in range(q):
        T = len(range(c, n, q))
        for eps in (0, 1):
            E = O = 0
            for t in range(T):
                for y in range(q+1):
                    if (t+y) % 2 == eps:
                        if y % 2 == 0: E += 1
                        else: O += 1
            if T > 0 and E - O <= 0: return False
    return True
for k in range(2, int(sys.argv[1])+1):
    surv = [n for n in range(2, 12*k, 2) if comps_ok(k, n)]
    print(k, "surviving even n < 12k:", surv, "(4k, 8k) =", (4*k, 8*k))
