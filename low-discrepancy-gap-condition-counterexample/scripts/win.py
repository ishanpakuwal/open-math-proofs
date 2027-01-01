# Independent check: no coloring of {1..T} satisfies the necessary local conditions.
# Conditions (any valid partition of N restricted to [1,T] satisfies them):
#  (a) each class's points in [1,T] lie in a closed width-1 strip: max g - min g <= 1, g_n = f_n - n/pi (n = rank within window; shift-invariant)
#  (b) a class that has appeared must receive its next element no later than (n+1)/pi + min g + 1.
import sys
from fractions import Fraction as F
sys.setrecursionlimit(10000)
def ok_window(pi,T):
    k=len(pi); inv=[1/p for p in pi]
    cnt=[0]*k; gmin=[None]*k; gmax=[None]*k
    def rec(t):
        if t>T: return True
        for i in range(k):
            g=t-(cnt[i]+1)*inv[i]
            if cnt[i] and max(gmax[i],g)-min(gmin[i],g)>1: continue
            if any(j!=i and cnt[j] and (cnt[j]+1)*inv[j]+gmin[j]+1<t+1 for j in range(k)): continue
            sv=(cnt[i],gmin[i],gmax[i])
            cnt[i]+=1; gmin[i]=g if sv[1] is None else min(sv[1],g); gmax[i]=g if sv[2] is None else max(sv[2],g)
            if rec(t+1): return True
            cnt[i],gmin[i],gmax[i]=sv
        return False
    return rec(1)
if __name__=="__main__":
    q=int(sys.argv[1]); parts=list(map(int,sys.argv[2:]))
    pi=[F(p,q) for p in parts]
    T=1
    while ok_window(pi,T): T+=1
    print(parts,q,'no valid coloring of [1,%d]'%T)
