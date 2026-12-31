"""Prints how a middle class (class 3) joins its left ports to its right ports in the construction (step 2 of the proof).
Usage: python3 reduction_check.py k"""
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from construct import edges
k=int(sys.argv[1]); F=edges(k); q=2*k; n=12*k
adj={}
for a,b in F:
    adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
c0=3  # a generic class
cls=lambda p:p[0]%q
# ports: edges from class c0 to class c0-1 (left) and c0+1 (right)
def portname(a,b):
    return (b[0]//q, a[1])  # (t of other cell?) use own t and own y
L=[];R=[]
for a in [p for p in adj if cls(p)==c0]:
    for b in adj[a]:
        if cls(b)==c0-1: L.append(a)
        if cls(b)==c0+1: R.append(a)
print("left ports",sorted((p[0]//q,p[1]) for p in L))
print("right ports",sorted((p[0]//q,p[1]) for p in R))
# trace internal paths from each port
def trace(a,via):
    prev=via;cur=a;length=1
    while True:
        nxt=[b for b in adj[cur] if b!=prev]
        if len(adj[cur])==2 and adj[cur][0]==adj[cur][1]: nxt=[adj[cur][0]]
        b=nxt[0] if prev is not None else None
        # find exit: neighbour outside class
        outs=[b for b in adj[cur] if cls(b)!=c0 and b!=prev]
        if outs and cur!=a or (cur==a and len([b for b in adj[cur] if cls(b)!=c0])==2):
            return cur,outs[0] if outs else None,length
        ins=[b for b in adj[cur] if cls(b)==c0 and b!=prev]
        prev,cur=cur,ins[0]; length+=1
done=set()
for a in L+R:
    for via in [b for b in adj[a] if cls(b)!=c0]:
        if (a,via) in done: continue
        end,out,ln=trace(a,via)
        side=lambda b:'L' if cls(b)==c0-1 else 'R'
        print(f"{side(via)}{(a[0]//q,a[1])} -> {side(out)}{(end[0]//q,end[1])}  len {ln}")
        done.add((a,via)); done.add((end,out))
