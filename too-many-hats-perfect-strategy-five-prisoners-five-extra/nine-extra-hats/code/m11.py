import random
from sympy.combinatorics import Permutation, PermutationGroup
INF=11; inv=lambda a:pow(a,9,11)
def perm(f): return Permutation([f(x) for x in range(12)])
s=perm(lambda x: INF if x==INF else (x+1)%11)
t=perm(lambda x: 0 if x==INF else INF if x==0 else (-inv(x))%11)
d=Permutation([[2,10],[3,4],[5,9],[6,7]],size=12)
M12=PermutationGroup([s,t,d]); print('M12 order',M12.order())
random.seed(1)
St=M12.stabilizer(INF); print('stab',St.order())
for trial in range(2000):
    a,b=St.random(),St.random()
    H=PermutationGroup([a,b])
    if H.order()!=660: continue
    for tr2 in range(200):
        g=M12.random()
        if g(INF)==INF: continue
        K=PermutationGroup([a,b,g])
        o=K.order()
        if o==7920 and K.is_transitive():
            print('found M11 on 12, 3-trans:',K.is_transitive(), [list(x.array_form) for x in K.generators]); open('m11gens.txt','w').write(repr([list(x.array_form) for x in K.generators])); raise SystemExit
        if o!=95040: pass
print('not found')
