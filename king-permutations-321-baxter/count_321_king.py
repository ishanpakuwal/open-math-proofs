import sys
from functools import lru_cache
sys.setrecursionlimit(100000)
def count(n):
    @lru_cache(maxsize=None)
    def f(key):
        # key: tuple of (gt_m1, gt_m2, adj_last, prev_consec) for remaining sorted values
        if not key: return 1
        if not all(k[1] for k in key): return 0
        tot=0
        L=len(key)
        for idx,(g1,g2,al,pc) in enumerate(key):
            if not g2: continue
            if al: continue
            # place this value v
            newkey=[]
            # new m1: if g1, v becomes m1; new m2: if not g1, v becomes m2
            for j,(h1,h2,bl,qc) in enumerate(key):
                if j==idx: continue
                if g1:
                    n1 = j>idx  # > v
                    n2 = h2     # m2 unchanged
                else:
                    n1 = h1
                    n2 = j>idx  # v is new m2
                adj = (j==idx+1 and key[idx+1][3]) or (j==idx-1 and pc)
                qc2 = qc and j-1!=idx
                newkey.append((n1,n2,adj,qc2))
            tot+=f(tuple(newkey))
        return tot
    return f(tuple((True,True,False,i>0) for i in range(n)))
print([count(n) for n in range(0,int(sys.argv[1])+1)])
