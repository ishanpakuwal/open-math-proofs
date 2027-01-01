import itertools, re
exec(open('wit.py').read().split("W=[]")[0])  # adj, gen, cnt, cert
def witness(p):
    for v in range(10):
        if p[v]==0: continue
        for u in range(10):
            if p[u]!=0: continue
            if cert(*(cnt(p,v,v,p[v],d) for d in range(3)),*(cnt(p,u,v,p[v],d) for d in range(3))): return (v,u)
tot=[4,2,2,2]
chunks=[]; cases=[]
for pre in itertools.product(range(4),repeat=3):
    rem=list(tot)
    for s in pre: rem[s]-=1
    name='c'+''.join(map(str,pre))
    if min(rem)<0:
        cases.append((pre,None,name)); continue
    W=[witness(list(pre)+r) for r in gen(7,rem)]
    chunks.append((pre,rem,name,W)); cases.append((pre,rem,name))
out=[]
for pre,rem,name,W in chunks:
    ws=','.join(f'({v},{u})' for v,u in W)
    out.append(f"theorem {name} : allW ((gen 7 {rem[0]} {rem[1]} {rem[2]} {rem[3]}).map (fun r => [{pre[0]},{pre[1]},{pre[2]}] ++ r))\n    [{ws}] = true := by\n  decide +kernel\n")
open('chunks.lean','w').write('\n'.join(out))
# table proof cases
lines=[]
for pre,rem,name in cases:
    if rem is None:
        lines.append(f"  · exfalso; simp at h0 h1 h2 h3 hs; omega")
    else:
        lines.append(f"  · exact use_chunk p _ _ _ {rem[0]} {rem[1]} {rem[2]} {rem[3]} _ {name} hx hy hz\n      (by simp at h0 h1 h2 h3; rw [show r.count 0 = {rem[0]} by omega, show r.count 1 = {rem[1]} by omega,\n        show r.count 2 = {rem[2]} by omega, show r.count 3 = {rem[3]} by omega] at hr; exact hr)")
open('cases.lean','w').write('\n'.join(lines))
print(len(chunks),len(cases))
