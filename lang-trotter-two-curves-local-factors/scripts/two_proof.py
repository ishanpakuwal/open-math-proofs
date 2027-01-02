# l = 2: reduce everything to residue-class sums, S_k for k large, exact fractions.
from fractions import Fraction as F
def Qm(m):
    M=2**m; N=[0]*M
    for b in range(M):
        for c in range(M): N[b*c%M]+=1
    Q=[0]*M
    for a in range(M):
        for d in range(M): Q[d]+=N[(d-a*a)%M]
    return Q
Q2,Q3=Qm(2),Qm(3)
lam=F(3,2)
# eps on odd d depends on d mod 8 (cited formula, n = 2): rho = Q_3(d)/64 for odd d
epsodd={c: lam-F(Q3[c],64) for c in range(1,8,2)}
print('eps odd classes',epsodd)
# class sums: sum_{y mod 2^m, y=e mod 2^j} eps(y) = 2^(m-j)*lam - 2^(m-3j) Q_j(e); divided by 2^m:
def cls(j,e,Q): return lam/2**j - F(Q[e % 2**j], 2**(3*j))
# all quantities below divided by 2^m (or 2^k)
# g0(w): G_m(w)/2^m, w odd.  y odd: eps(y) by class, y-w even: class sum mod 8. y even symmetric.
def g0(w):
    s=F(0)
    for c in range(1,8,2):
        s+=epsodd[c]*cls(3,(c-w)%8,Q3)      # y odd, y = c mod 8
        s+=epsodd[(c)]*cls(3,(c+w)%8,Q3)    # y even with y-w = c mod 8  -> y = c+w
    return s
# g1(w): nu(delta)=1, delta=2w
def g1(w):
    d=2*w
    s=sum(epsodd[c]*epsodd[(c-d)%8] for c in range(1,8,2))/8
    s+=F(3,4)*cls(2,0,Q2)*2              # y = 0 mod 4 (partner nu=1) and y = 2 mod 4 (partner = 0 mod 4)
    return s
# g2(w): delta=4w
def g2(w):
    s=sum(epsodd[c]*epsodd[(c-4*w)%8] for c in range(1,8,2))/8
    s+=F(1,4)*F(9,16)
    s+=F(1,4)*g0(w)/4       # y=4z: (1/4) G_{m-2}(w), and G_{m-2}/2^m = g0/4
    return s
for w in (1,3,5,7): print('w',w,'g0',g0(w),'g1',g1(w),'g2',g2(w))
# recurrence g(b) = 5/16 + g(b-2)/16 for b >= 3 ; S_k = 33/2 + 2 g(alpha-2), alpha >= 3
def g(b,w):
    if b==1: return g1(w)
    if b==2: return g2(w)
    return F(5,16)+g(b-2,w)/16
for a in range(3,12):
    vals={33/F(2)+2*g(a-2,w) for w in (1,3,5,7)}
    conj=F(103,6)-F(7,3*2**(2*a-3))
    print('alpha',a,vals, 'conj',conj, vals=={conj})
# Case alpha=1: s1 odd, s2 even, x even, delta = s1^2-s2^2 = 1 or 5 mod 8. S_k = (1/16) sum_{c even mod 8} Q_3(c) rho(c-delta)
for dl in (1,5):
    Fv=sum(Q3[c]*(lam-epsodd[(c-dl)%8]) for c in range(0,8,2))
    print('alpha1 delta',dl,'S =',Fv/16)
