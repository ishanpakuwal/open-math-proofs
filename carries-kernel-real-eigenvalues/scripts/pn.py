import sympy as sp, sys
q,t=sp.symbols('q t')
def P(b,n):
    N=n+2
    a=sp.Poly(sp.expand(sum(t**i for i in range(b))**N),t).all_coeffs()[::-1]
    return sp.Poly(sum(a[b*r-1]*q**r for r in range(1,(len(a))//b+2) if b*r-1<len(a)),q)
if __name__=="__main__":
 b=int(sys.argv[1]); 
 for n in range(1,int(sys.argv[2])+1):
     p=P(b,n); d=p.degree(); pr=sp.Poly(sp.cancel(p.as_expr()/q),q)
     r=pr.count_roots()
     print(b,n,'deg',pr.degree(),'real',r, 'neg roots only' if pr.count_roots(0,sp.oo)==0 else 'HAS POS',flush=True)
     if r<pr.degree(): print("NONREAL"); break
 