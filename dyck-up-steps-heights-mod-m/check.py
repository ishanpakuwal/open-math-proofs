from fractions import Fraction as Fr
from math import comb
N=22
def mul(a,b):
    c=[0]*N
    for i,ai in enumerate(a):
        if ai:
            for j in range(N-i): c[i+j]+=ai*b[j]
    return c
def inv(a):
    r=[Fr(0)]*N; r[0]=Fr(1,1)/a[0]
    for n in range(1,N): r[n]=-sum(a[k]*r[n-k] for k in range(1,n+1))/a[0]
    return r
def G(c,m,Y):
    F=[Fr(1)]+[Fr(0)]*(N-1)
    for h in range(N+1,0,-1):
        w = Y if h%m==c%m else 1
        F=inv([Fr(1)]+[-w*v for v in F[:N-1]])
    return F
def u(n):
    p=[0]*N
    if n<0: return p
    for k in range(n//2+1): p[k]=(-1)**k*comb(n-k,k)
    return p
X=[0,1]+[0]*(N-2)
def sub(a,b): return [p-q for p,q in zip(a,b)]
def sc(s,a): return [s*v for v in a]
for Y in (Fr(3),Fr(-2,7)):
  for m in range(4,10):
    g2=G(m-2,m,Y); g1=G(1,m,Y)
    R1=sc(1-Y,mul(mul(X,u(m-4)),inv(sub(u(m-2),sc(Y,mul(X,u(m-3)))))))
    a=sub(g2,g1)==R1; b=sub(g2,sc(Y,g1))==R1
    out=f"Y={Y} m={m} (i) plain {a} y-ver {b}"
    if m>=6:
        g3=G(m-3,m,Y); gg=G(2,m,Y)
        den=[p-q+r for p,q,r in zip(u(m-2),sc(Y,mul(X,u(m-4))),mul(mul(X,X),u(m-5)))]
        R2=sc(1-Y,mul(mul(mul(X,X),u(m-6)),inv(den)))
        out+=f" | (ii) plain {sub(g3,gg)==R2} y-ver {sub(g3,sc(Y,gg))==R2}"
    print(out)
print("general k")
ok=True
for Y in (Fr(3),Fr(-2,7),Fr(5,3)):
  for m in range(3,13):
    for k in range(1,m-1):
      g=sub(G(m-1-k,m,Y),G(k,m,Y))
      e=sc(1-Y,X)
      num=sc(1-Y,mul([0]*k+[1]+[0]*(N-k-1),u(m-2*k-2))) if m-2*k-2>=0 else sc(-(1-Y),mul([0]*k+[1]+[0]*(N-k-1),u(2*k-m)) ) if False else None
      # use delta' = u_a u_{b-1} - u_{a-1} u_b directly
      a=k-1;b=m-k-2
      def uu(n): 
          if n==-1: return [0]*N
          return u(n)
      dp=sub(mul(uu(a),uu(b-1)),mul(uu(a-1),uu(b)))
      den=[p+q for p,q in zip(u(m-1),mul(e,mul(uu(a),uu(b))))]
      R=mul(mul(e,dp),inv(den))
      if g!=R: ok=False; print("FAIL",Y,m,k)
      if m-2*k-2>=-1:
          cl=[0]*N
          t=mul([0]*(k-1)+[1]+[0]*(N-k),uu(m-2*k-2)) if k>=1 else None
          if dp!=t: ok=False; print("delta' closed form fail",m,k)
print("all ok" if ok else "some fail")
