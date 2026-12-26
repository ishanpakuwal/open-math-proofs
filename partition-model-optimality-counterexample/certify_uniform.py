"""Rigorous upper bound for E_{p~Dir(1,1,1)} D(p||E), E = {q_t ∝ (1, M t, t^2): t>0} (1-dim exponential family on
[3] with sufficient statistic T=(0,1,2) and reference measure nu=(1,M,1)), compared with the exact value for every
partition model of dimension 1.
Method: split the simplex into n^2 congruent triangles; on each triangle c use one fixed member q^(c) of E. Then
  D(p||E) <= sum_j p_j log p_j - sum_j p_j log q^(c)_j   for p in c,
and with the uniform density 2 on the simplex,
  E D(p||E) <= E[sum_j p_j log p_j] + sum_c sum_j (-log q^(c)_j) * 2*area(c)*centroid_j(c),
where E[sum p log p] = psi(2)-psi(4) = -5/6 exactly. Everything else is a finite sum of logarithms, evaluated in
interval arithmetic (mpmath.iv), so the bound is rigorous. Partition models (blocks {i},{j,k}):
  E D(p||M) = (2/3)(psi(2)-psi(3)+log 2) = (2/3)(log 2 - 1/2) exactly.
"""
from mpmath import iv, mpf
iv.dps=30
M=iv.mpf('1.28'); n=200
def q_of(m):          # moment-matching member: E_q T = m
    A=2-m; B=M*(1-m); C=-m
    t=(-B+iv.sqrt(B*B-4*A*C))/(2*A)
    Z=1+M*t+t*t
    return [1/Z, M*t/Z, t*t/Z]
# simplex in coordinates (p1,p2), p3=1-p1-p2; grid of small triangles
h=iv.mpf(1)/n; total=iv.mpf(0)
area=h*h/2
for i in range(n):
    for j in range(n-i):
        tris=[((i,j),(i+1,j),(i,j+1))]
        if i+j+1<n: tris.append(((i+1,j),(i+1,j+1),(i,j+1)))
        for tr in tris:
            c1=sum(v[0] for v in tr)/iv.mpf(3)*h; c2=sum(v[1] for v in tr)/iv.mpf(3)*h; c3=1-c1-c2
            # choose the member of E matched to the centroid (any choice is valid for an upper bound)
            m=float((c2+2*c3).mid); q=q_of(iv.mpf(m))
            total+= 2*area*(-(c1*iv.log(q[0])+c2*iv.log(q[1])+c3*iv.log(q[2])))
ub=iv.mpf(-5)/6+total
pm=iv.mpf(2)/3*(iv.log(2)-iv.mpf(1)/2)
print("n =",n,", M =",M)
print("upper bound for E D(p||E):  [%s, %s]"%(ub.a,ub.b))
print("every 1-dim partition model: E D(p||M) = (2/3)(log 2 - 1/2) in [%s, %s]"%(pm.a,pm.b))
print("conjecture fails at a = 1:", ub.b < pm.a)
