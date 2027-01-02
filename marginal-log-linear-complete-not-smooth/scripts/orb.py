import sympy as sp, itertools
exec(open('ex.py').read().split('Jf=')[0])
print('uniform det', sp.Matrix(J.subs({qi:1 for qi in q[:7]})).det())
w=[sp.Rational(1,20),5,1,sp.Rational(1,20),sp.Rational(1,10),sp.Rational(1,2),10]
print('witness det', sp.Matrix(J.subs(dict(zip(q[:7],w)))).det())
# orbits of flagged
fl=[[('1','1'),('2','23'),('3','123'),('12','12'),('13','13'),('23','23'),('123','123')],
[('1','1'),('2','23'),('3','123'),('12','12'),('13','13'),('23','123'),('123','123')],
[('1','1'),('2','123'),('3','23'),('12','12'),('13','13'),('23','23'),('123','123')],
[('1','12'),('2','123'),('3','3'),('12','12'),('13','13'),('23','23'),('123','123')],
[('1','13'),('2','2'),('3','123'),('12','12'),('13','13'),('23','23'),('123','123')],
[('1','13'),('2','2'),('3','123'),('12','12'),('13','123'),('23','23'),('123','123')],
[('1','123'),('2','2'),('3','13'),('12','12'),('13','13'),('23','23'),('123','123')],
[('1','123'),('2','12'),('3','3'),('12','12'),('13','13'),('23','23'),('123','123')]]
def canon(P):
    best=None
    for perm in itertools.permutations('123'):
        m=str.maketrans('123',''.join(perm))
        s=tuple(sorted((''.join(sorted(a.translate(m))),''.join(sorted(b.translate(m)))) for a,b in P))
        best=s if best is None or s<best else best
    return best
print(len(set(canon(P) for P in fl)), set(canon(P) for P in fl))
