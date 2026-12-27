"""Brute force: count all cyclic descent maps (Definition 1.3 of Adin-Elizalde-Roichman) on SYT(lam/nu).
Usage: python3 brute_force_maps.py 3,3 0,0"""
import itertools, sys
from collections import Counter
lam=tuple(map(int,sys.argv[1].split(','))); nu=tuple(map(int,sys.argv[2].split(',')))
R=len(lam); n=sum(lam)-sum(nu)
tabs=[]
def go(state,lastrow,k,D):
    if state==lam: tabs.append(frozenset(D)); return
    for i in range(R):
        if state[i]<lam[i] and (i==0 or state[i-1]>state[i]):
            ns=list(state); ns[i]+=1
            go(tuple(ns),i,k+1,D+([k-1] if lastrow is not None and i>lastrow else []))
go(nu,None,1,[])
print('n',n,'#SYT',len(tabs),'des values',sorted({len(D) for D in tabs}))
rot=lambda J: frozenset((x%n)+1 for x in J)
valid=0
for bits in itertools.product([0,1],repeat=len(tabs)):
    c=[D|{n} if b else D for D,b in zip(tabs,bits)]
    if any(len(J)==0 or len(J)==n for J in c): continue
    cnt=Counter(c)
    if all(cnt[J]==cnt.get(rot(J),0) for J in cnt): valid+=1
print('number of cyclic descent maps',valid)
