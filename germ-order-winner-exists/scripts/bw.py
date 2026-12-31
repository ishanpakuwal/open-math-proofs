import sys
from fractions import Fraction as Fr
def winner(D,q,L=40):
    M=max(D); S=1<<M
    def acts(s): 
        a=[0]
        if all(not (s>>(d-1))&1 for d in D): a.append(1)
        return a
    nxt=lambda s,a: ((s<<1)|a)&(S-1)   # bit d-1 = position t-d
    pol=[0]*S
    while True:
        # evaluate: V = r + q V(next); deterministic functional graph -> solve by cycle detection
        V=[None]*S
        for s0 in range(S):
            if V[s0] is not None: continue
            path=[];pos={};s=s0
            while V[s] is None and s not in pos:
                pos[s]=len(path);path.append(s);s=nxt(s,pol[s])
            if V[s] is None:  # cycle from pos[s]
                cyc=path[pos[s]:]
                # value at cycle start: sum_{i} q^i r_i /(1-q^len)
                tot=Fr(0)
                for i,c in enumerate(cyc): tot+=q**i*pol[c]
                V[cyc[0]]=tot/(1-q**len(cyc))
                for c in reversed(cyc[1:]): V[c]=pol[c]+q*V[nxt(c,pol[c])]
                path=path[:pos[s]]
            for c in reversed(path): V[c]=pol[c]+q*V[nxt(c,pol[c])]
        ch=False
        for s in range(S):
            best=max(acts(s),key=lambda a:(a+q*V[nxt(s,a)], a==pol[s]))
            if best+q*V[nxt(s,best)] > pol[s]+q*V[nxt(s,pol[s])]: pol[s]=best; ch=True
        if not ch: break
    s=0;out=''
    for t in range(L): a=pol[s]; out+=str(a); s=nxt(s,a)
    return out
D=list(map(int,sys.argv[1].split(',')))
for e in (3,5,8):
    print(e,winner(D,1-Fr(1,10**e)))
