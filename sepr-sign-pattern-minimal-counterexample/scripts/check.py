# Exact check: the 5x5 sign pattern Q has a unique sepr-sequence but fails
# condition (2) of Hogben-Lin-Olesky-van den Driessche, Conjecture 3.8 (arXiv 1807.04874).
import sympy as sp, itertools
Q=[[-1,1,1,0,-1],[1,-1,0,0,0],[-1,0,1,0,0],[0,0,0,-1,0],[0,-1,0,-1,0]]
n=5
X={(i,j):sp.Symbol(f'x{i+1}{j+1}',positive=True) for i in range(n) for j in range(n) if Q[i][j]}
M=sp.Matrix(n,n,lambda i,j: Q[i][j]*X[(i,j)] if Q[i][j] else 0)
def signed(p):
    p=sp.expand(p)
    if p==0: return 0
    cs={sp.sign(c) for c in sp.Poly(p,*X.values()).coeffs()}
    return cs.pop() if len(cs)==1 else None   # None = ambiguous (both signs occur among terms)
minors={s:sp.expand(M.extract(list(s),list(s)).det()) for k in range(1,n+1) for s in itertools.combinations(range(n),k)}
for k in range(1,n+1):
    print(k,{''.join(str(i+1) for i in s):signed(minors[s]) for s in minors if len(s)==k})
m=lambda t: minors[tuple(int(c)-1 for c in t)]
# Level 3 certificate: x44*[123] + x33*[124] is a single negative monomial
cert=sp.expand(X[(3,3)]*m('123')+X[(2,2)]*m('124'))
print('x44*[123]+x33*[124] =',cert)
assert cert==-X[(0,2)]*X[(1,1)]*X[(2,0)]*X[(3,3)]
assert signed(m('125'))==1 and signed(m('234'))==1 and signed(m('135'))==0
assert [signed(m(t)) for t in ('123','124','134')]==[None]*3
assert all(signed(minors[s]) in (1,0) or signed(minors[s]) is None for s in minors if len(s)==3)
print('OK')
