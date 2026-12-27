import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
exec(open('search_common.py').read().split("cex=[]")[0].replace("n=int(sys.argv[1])","n=int(sys.argv[1])"))
def RG2(E):
    nb=[0]*n
    for i,j in E: nb[i]|=1<<j; nb[j]|=1<<i
    A={0:[1]}
    full=(1<<n)-1
    for S in range(1,full+1):
        tot=[0]*(len(E)+1)
        I=S
        while I:
            # I nonempty subset of S
            ind=True; T=I
            while T:
                v=(T&-T).bit_length()-1; T&=T-1
                if nb[v]&I: ind=False;break
            if ind:
                R=S&~I
                # descents: edges u in I -> w in R with u>w
                d=0; T=I
                while T:
                    u=(T&-T).bit_length()-1; T&=T-1
                    d+=bin(nb[u]&R&((1<<u)-1)).count('1')
                sgn=1 if bin(I).count('1')%2 else -1
                for k,c in enumerate(A[R]): tot[k+d]+=sgn*c
            I=(I-1)&S
        while len(tot)>1 and tot[-1]==0: tot.pop()
        A[S]=tot
    return A[full]
# sanity
import random
for _ in range(20):
    E=[p for p in pairs if random.random()<0.5]
    assert RG(E)==RG2(E), E
cex=[];tot=0
for mask in range(1<<len(pairs)):
    E=[pairs[k] for k in range(len(pairs)) if mask>>k&1]
    tot+=1
    p=RG2(E); f=qfactor(p); g=nicepeo(E)
    if f!=g: cex.append((E,f,g,p))
print("n",n,"graphs",tot,"mismatches",len(cex))
for c in cex[:10]: print(c)
import networkx as nx
def qf(p):
    if p==[1]: return []
    for a in range(len(p),1,-1):
        r=divide(p,a)
        if r is not None:
            s=qf(r)
            if s is not None: return [a]+s
    return None
ch=0
for E,f,g,p in cex:
    G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E)
    if nx.is_chordal(G): ch+=1
print("chordal among mismatches:",ch)
if cex:
    E,f,g,p=min(cex,key=lambda c:len(c[0]))
    print(E, p, qf(p), RG(E)==p)
chs=[c for c in cex if nx.is_chordal(nx.Graph(c[0]))]
for E,f,g,p in sorted(chs,key=lambda c:len(c[0]))[:4]:
    G=nx.Graph(E); print("chordal",E,p,qf(p), "chrom roots/exponents:", sorted(len(set())for _ in [0]))
