import pickle
PS=pickle.load(open('PS.pkl','rb'))
def ie(e): return '⟨%s, %d⟩'%('true' if e[0] else 'false', e[1])
def pc(p):
    if p[0]=='tok': return '.tok %d %s'%(p[1],ie(p[2]))
    _,pat,lo,hi,desc=p
    return '.run [%s] %s %s %s'%(', '.join('(%d, %d)'%q for q in pat),ie(lo),ie(hi),'true' if desc else 'false')
out=[]
for r,P in enumerate(PS):
    out.append('def P%d : List Pc := [%s]'%(r,',\n  '.join(pc(p) for p in P)))
open('pieces.lean.txt','w').write('\n\n'.join(out)+'\n')
