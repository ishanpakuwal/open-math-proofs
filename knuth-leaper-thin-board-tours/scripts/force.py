import sys
k=int(sys.argv[1]); n=int(sys.argv[2]); m=2*k+1
V=[(x,y) for x in range(n) for y in range(m)]
adj={v:set() for v in V}
for (x,y) in V:
    for dx,dy in [(1,2*k),(2*k,1)]:
        for sx in (1,-1):
            for sy in (1,-1):
                u=(x+sx*dx,y+sy*dy)
                if u in adj: adj[(x,y)].add(u)
# forcing: edges status: forced set F, removed R
F=set(); 
def e(a,b): return (a,b) if a<b else (b,a)
cur={v:set(adj[v]) for v in V}
changed=True
# union-find for subtour detection on forced edges
def comp_check():
    par={}
    def f(a):
        while par.get(a,a)!=a: a=par[a]
        return a
    for (a,b) in F:
        ra,rb=f(a),f(b)
        if ra==rb: return True
        par[ra]=rb
    return False
while changed:
    changed=False
    for v in V:
        d=len(cur[v])
        if d<2: print("contradiction: vertex",v,"degree",d); sys.exit()
        fv=[u for u in cur[v] if e(u,v) in F]
        if d==2:
            for u in cur[v]:
                if e(u,v) not in F: F.add(e(u,v)); changed=True
        if len(fv)>2: print("contradiction: >2 forced at",v); sys.exit()
        if len(fv)==2 and d>2:
            for u in list(cur[v]):
                if e(u,v) not in F: cur[v].discard(u); cur[u].discard(v); changed=True
    # subtour: forced edge closing a cycle smaller than all
    if len(F)<len(V):
        # remove edges that would close forced paths
        par={}
        def f(a):
            while par.get(a,a)!=a: a=par[a]
            return a
        for (a,b) in F:
            ra,rb=f(a),f(b)
            if ra==rb: print("contradiction: short cycle"); sys.exit()
            par[ra]=rb
        for v in V:
            for u in list(cur[v]):
                if e(u,v) not in F and f(u)==f(v):
                    cur[v].discard(u); cur[u].discard(v); changed=True
print("no contradiction; forced",len(F),"of",len(V))
