# exact Python mirror of the Lean definitions
def nx(k,x): return 0 if x+1==k else x+1
def pr(k,x): return k-1 if x==0 else x-1
def r1(k,x): return 0 if x==0 else (2*x-1 if 2*x<=k else 2*(k-x))
def rm1(k,x): return 0 if x==0 else (2*(k-x)-1 if 2*(k-x)<=k else 2*x)
def mC(k,r): return 0 if r==0 else 2*r-1
def mB(k,r): return 2*r+2 if r+2<=k else 2*k-1
def mA(k,s): return 3*k if s==0 else (3*k+1 if s==1 else 3*k+1+s)
CL=['A','B','C','D','f','g']
def verts(k):
    return [(c,i) for c in 'ABCD' for i in range(k)]+[('f',0),('g',0)]
def ad(k,u,v):
    (c,i),(d,j)=u,v
    if c>d: (c,i),(d,j)=(d,j),(c,i)
    p=(c,d)
    if p==('A','A') or p==('B','B') or p==('C','C') or p==('D','D'): return i!=j
    if p==('A','B') or p==('A','C'): return i==nx(k,j)
    if p==('A','g') or p==('B','g') or p==('B','C') or p==('f','g'): return True
    if p==('B','D'): return i==j
    if p==('C','D'): return j==i or j==nx(k,i)
    return False
def kS(k,al,rh):
    def f(v):
        c,i=v
        return {'f':0,'g':1}[c] if c in 'fg' else (2+al(i) if c=='A' else 2+'ABCD'.index(c)*k+rh(i))
    return f
def kR(k,rh,ga):
    def f(v):
        c,i=v
        if c=='f': return 4*k+1
        if c=='g': return 3*k+2
        if c=='D': return k-1-rh(i)
        if c=='C': return k+mC(k,k-1-ga(i))
        if c=='B': return k+mB(k,k-1-rh(i))
        return mA(k,k-1-ga(pr(k,i)))
    return f
def keys(k):
    al_e=lambda i:r1(k,i); rh_e=lambda i:r1(k,nx(k,i)); ga_e=lambda i:rm1(k,nx(k,i))
    al_o=lambda i:rm1(k,i); rh_o=lambda i:rm1(k,nx(k,i)); ga_o=lambda i:r1(k,nx(k,nx(k,i)))
    Se=kS(k,al_e,rh_e); Re=kR(k,rh_e,ga_e); So=kS(k,al_o,rh_o); Ro=kR(k,rh_o,ga_o)
    Ssh=kS(k,lambda i:r1(k,nx(k,i)),lambda i:r1(k,nx(k,nx(k,i))))
    return {'C1e':(Se,Re),'C2e':(Re,So),'C1o':(So,Ro),'C2o':(Ro,Ssh)}
