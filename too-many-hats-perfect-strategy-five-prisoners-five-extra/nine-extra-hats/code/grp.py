import os,sys,itertools
V=int(sys.argv[1]); os.environ['N']='5'; os.environ['V']=str(V)
name=sys.argv[2]
src=open('od.py').read().split("if __name__")[0]
exec(src)
idP=tuple(range(5))
def P(f): return (tuple(f(x) for x in range(V)),idP)
gens=[]
if V==12:
    # points 0..10 = F11, 11 = inf
    INF=11
    inv=lambda a:pow(a,9,11)
    def mob(a,b,c,d):
        def f(x):
            if x==INF: return INF if c==0 else a*inv(c)%11
            den=(c*x+d)%11
            return INF if den==0 else (a*x+b)*inv(den)%11
        return f
    if name=='M11':
        import ast
        gens=[(tuple(g),idP) for g in ast.literal_eval(open('m11gens.txt').read())]
    if name=='L2_11fix':
        import ast
        from sympy.combinatorics import Permutation, PermutationGroup
        G=PermutationGroup([Permutation(g) for g in ast.literal_eval(open('m11gens.txt').read())])
        St=G.stabilizer(11)
        gens=[(tuple(g.array_form),idP) for g in St.generators]
    if name=='11:5': gens=[P(mob(1,1,0,1)),P(mob(3,0,0,1))]
    if name=='11:10': gens=[P(mob(1,1,0,1)),P(mob(2,0,0,1))]
    if name=='M12': gens=[P(mob(1,1,0,1)),P(mob(3,0,0,1)),P(mob(0,10,1,0)),P(lambda x: x if x in (INF,0) else pow(x,3,11)*inv(9)%11 if pow(x,5,11)==1 else None)]
if V==13:
    if name.startswith('13:'):
        m=int(name[3:]); g=2  # primitive root mod 13
        a=pow(g,12//m,13)
        gens=[P(lambda x:(x+1)%13),P(lambda x:a*x%13)]
    if name=='PSL33':
        # points of PG(2,3): normalized vectors
        pts=[]
        for v in itertools.product(range(3),repeat=3):
            if v==(0,0,0): continue
            f=[c for c in v if c][0]; w=tuple(c*f%3 for c in v)  # normalize first nonzero to 1 (f^-1=f mod3)
            if w not in pts: pts.append(w)
        def mat(M):
            def f(i):
                v=pts[i]; w=[sum(M[r][c]*v[c] for c in range(3))%3 for r in range(3)]
                fz=[c for c in w if c][0]; w=tuple(c*fz%3 for c in w); return pts.index(w)
            return f
        gens=[P(mat([[1,1,0],[0,1,0],[0,0,1]])),P(mat([[0,1,0],[0,0,1],[1,0,0]])),P(mat([[1,0,0],[0,1,1],[0,0,1]])),P(mat([[2,0,0],[0,1,0],[0,0,2]]))]
if V==16:
    # F16 = F2[t]/(t^4+t+1), elements as ints 0..15
    def gm(a,b):
        r=0
        for i in range(4):
            if b>>i&1: r^=a<<i
        for i in (7,6,5,4):
            if r>>i&1: r^=0b10011<<(i-4)
        return r
    g=2
    if name=='AGL1_16': gens=[P(lambda x:x^1),P(lambda x:gm(x,g))]
    if name=='AGaL1_16': gens=[P(lambda x:x^1),P(lambda x:gm(x,g)),P(lambda x:gm(x,x))]
    if name=='AGL1_16_5': gens=[P(lambda x:x^1),P(lambda x:gm(x,gm(g,gm(g,g))))]  # 16:5
    if name=='AGL2_4':
        m4=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
        def L(M):
            def f(x):
                u,v=x>>2,x&3
                return (m4[M[0][0]][u]^m4[M[0][1]][v])<<2|(m4[M[1][0]][u]^m4[M[1][1]][v])
            return f
        gens=[P(lambda x:x^1),P(lambda x:x^4),P(L([[1,1],[0,1]])),P(L([[0,1],[1,0]])),P(L([[2,0],[0,1]]))]
    if name=='AGaL2_4':
        # F4 pairs: x = (u,v) u,v in F4 ; F4 as {0,1,w,w^2}: ints 0..3 with w=2, w^2=3
        m4=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
        def L(M,frob=False):
            def f(x):
                u,v=x>>2,x&3
                if frob: u,v=m4[u][u],m4[v][v]
                a=m4[M[0][0]][u]^m4[M[0][1]][v]; b=m4[M[1][0]][u]^m4[M[1][1]][v]
                return a<<2|b
            return f
        gens=[P(lambda x:x^1),P(lambda x:x^4),P(L([[1,1],[0,1]])),P(L([[0,1],[1,0]])),P(L([[2,0],[0,1]])),P(L([[1,0],[0,1]],True))]
    if name=='AGL4_2':
        def L(M):
            def f(x):
                bits=[x>>i&1 for i in range(4)]
                return sum((sum(M[r][c]*bits[c] for c in range(4))%2)<<r for r in range(4))
            return f
        I=[[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
        E=[[1,1,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]; C=[[0,0,0,1],[1,0,0,0],[0,1,0,0],[0,0,1,0]]
        gens=[P(lambda x:x^1),P(L(E)),P(L(C))]
for g in gens: assert sorted(g[0])==list(range(V)),name
run(gens,f'V{V}_{name}')
