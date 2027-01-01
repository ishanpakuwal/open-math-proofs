import sys,itertools,ast
q=int(sys.argv[1]); sys.argv=[sys.argv[0],str(q),'psl']
src=open('pglf.py').read().split("keys=")[0]
exec(src)
sol=set(ast.literal_eval(open(f'sol_psl_{q}.txt').read()))
X=[t for t in itertools.permutations(range(q+1),5) if cls(t) in sol]
open(f'set_q{q}.txt','w').write('\n'.join(' '.join(map(str,t)) for t in X))
print(len(X))
