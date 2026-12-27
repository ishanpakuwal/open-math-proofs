import itertools, sympy as sp
u=sp.symbols('u')
def ok(d):
    s=len(d)
    for i in range(s):
        tot=0
        for L in range(s):
            tot+=d[(i+L)%s]
            if tot>1: return False
    return True
for s in range(1,6):
    for t in range(1,7):
        cnt=0
        for d in itertools.product(range(-t-1,2),repeat=s):
            if sum(d)==-t and ok(d): cnt+=1
        rhs=sp.series((1+1/(1-u))**s,u,0,t+1).removeO().coeff(u,t)
        print(s,t,cnt,rhs,cnt==rhs)
