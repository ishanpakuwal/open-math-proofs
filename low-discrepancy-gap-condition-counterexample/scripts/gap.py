# Decide: partition of {1,2,...} into F_i (density pi_i), each F_i's points within a closed width-1 strip
# f_n - n/pi_i in [c_i, c_i+1]. State per i: None (no element yet) or (lo, hi) = window [lo,hi] for
# the time of the NEXT element, stored relative to current time t (t = next position to fill).
import sys
from fractions import Fraction as F
from functools import lru_cache
sys.setrecursionlimit(100000)
def feasible(pi):
    k=len(pi); inv=[1/p for p in pi]
    # state: tuple of (glo, ghi, n_rel) ... simpler: per i store (a,b): next element time must be in [t+a, t+b]
    # after placing element of i at time t with window of g = [G1,G2] ...
    # Represent per i: (gmin, gmax) relative: we keep the allowed g-interval [gmax-1, gmin+1] and next index.
    # next time window: f in [(n+1)inv + gmax-1, (n+1)inv + gmin+1]; store relative to t.
    start=tuple(None for _ in range(k))
    def step(state):
        # state entries: None or (lo,hi) window for next element relative to t (t=0 now) plus slack info
        outs=[]
        for i in range(k):
            s=state[i]
            if s is not None and not (s[0]<=0<=s[1]): continue
            # all others must have hi >= 1 (can wait)
            ok=True
            for j in range(k):
                if j!=i and state[j] is not None and state[j][1]<1: ok=False;break
            if not ok: continue
            new=[]
            for j in range(k):
                if j==i:
                    if s is None:
                        # g = 0 - (1)inv... use g relative: allowed interval for g: [g-1,g+1]; next time = inv + g' with g' in [g-1,g+1] -> relative to t=0: [inv-1, inv+1]
                        lo,hi=inv[i]-1,inv[i]+1
                    else:
                        # placed at relative time 0 within [lo,hi]: the strip tightens: next window = shift by inv, and
                        # intersect: new g range: previous allowed g-interval [A,B] where window=[lo,hi] corresponds to [A,B];
                        # placing at 0 means g0 = A + (0-lo). New allowed = [max(A,g0-1), min(B,g0+1)].
                        A_lo,A_hi=s[2],s[3]
                        g0=A_lo+(0-s[0])
                        nA_lo=max(A_lo,g0-1); nA_hi=min(A_hi,g0+1)
                        lo=inv[i]+(nA_lo-g0); hi=inv[i]+(nA_hi-g0)
                        new.append((lo-1,hi-1,nA_lo-g0,nA_hi-g0)); continue
                    new.append((lo-1,hi-1,F(-1),F(1)))
                else:
                    sj=state[j]
                    new.append(None if sj is None else (sj[0]-1,sj[1]-1,sj[2],sj[3]))
            outs.append(tuple(new))
        return outs
    # normalise g-interval representation: store (lo,hi,Alo,Ahi) where Alo/Ahi are g-bounds relative to g at window lo.. keep as is
    # DFS for reachable cycle among states with all born
    seen={}; stack=[start]; graph={}
    while stack:
        s=stack.pop()
        if s in graph: continue
        nx=step(s); graph[s]=nx
        for t in nx:
            if t not in graph: stack.append(t)
        if len(graph)>2_000_000: return None
    # cycle detection among states where all born (Tarjan-lite: iterative removal of states with no successors)
    succ={s:[t for t in v] for s,v in graph.items()}
    alive=set(x for x in succ if all(e is not None for e in x))
    changed=True
    while changed:
        changed=False
        for s in list(alive):
            if not any(t in alive for t in succ[s]): alive.discard(s); changed=True
    # reachable from start to alive?
    reach=set();st=[start]
    while st:
        x=st.pop()
        if x in reach: continue
        reach.add(x); st.extend(succ[x])
    return bool(reach & alive), len(graph)
if __name__=="__main__":
    pi=[F(x) for x in sys.argv[1:]]
    assert sum(pi)==1
    print(pi, feasible(pi))

def solve(pi, T=200):
    # brute-force DFS on actual sequences with independent check, to validate
    k=len(pi); inv=[1/p for p in pi]
    seqs=[[] for _ in range(k)]
    def okset(i):
        f=seqs[i]; g=[x-(n+1)*inv[i] for n,x in enumerate(f)]
        return max(g)-min(g)<=1
    def deadline_ok(t):
        for i in range(k):
            f=seqs[i]
            if not f: continue
            g=[x-(n+1)*inv[i] for n,x in enumerate(f)]
            latest=(len(f)+1)*inv[i]+min(g)+1
            if latest< t: return False
        return True
    def rec(t):
        if t>T: return all(seqs)
        if not deadline_ok(t): return False
        for i in range(k):
            seqs[i].append(t)
            if okset(i) and rec(t+1): return True
            seqs[i].pop()
        return False
    r=rec(1); return r, seqs
