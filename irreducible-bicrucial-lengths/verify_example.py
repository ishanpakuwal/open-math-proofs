# Independent brute-force check of the example, straight from the definitions
# (all subsequences via itertools.combinations; no RSK, no LIS shortcuts).
import itertools
k, l = 5, 4
def has_inc(p, m): return any(all(c[i] < c[i+1] for i in range(m-1)) for c in itertools.combinations(p, m))
def has_dec(p, m): return any(all(c[i] > c[i+1] for i in range(m-1)) for c in itertools.combinations(p, m))
def avoids(p): return not has_inc(p, k) and not has_dec(p, l)
def extend(p, pos, slot): q = list(p); q.insert(pos, slot - 0.5); return q
def right_crucial(p): return all(not avoids(extend(p, len(p), s)) for s in range(1, len(p) + 2))
def left_crucial(p):  return all(not avoids(extend(p, 0, s)) for s in range(1, len(p) + 2))
def bicrucial(p): return avoids(p) and right_crucial(p) and left_crucial(p)
for sigma in ([6, 10, 4, 7, 8, 9, 1, 2, 3, 5], [4, 1, 6, 3, 2, 8, 5, 10, 9, 7]):
    print(sigma, "length", len(sigma))
    print("  (5,4)-bicrucial:", bicrucial(sigma))
    dels = [bicrucial(sigma[:i] + sigma[i+1:]) for i in range(len(sigma))]
    print("  bicrucial after deleting each entry:", dels)
    print("  irreducible:", bicrucial(sigma) and not any(dels))
