import sys
from zeta import zeta
def pat(w,n,L=400):
    sh=[w[i:i+L] for i in range(n)]
    if len(set(sh))<n: raise ValueError("tie")
    srt=sorted(range(n),key=lambda i:sh[i]); pi=[0]*n
    for r,i in enumerate(srt): pi[i]=r+1
    return pi
def prefix(D,L):
    x='0'*L
    if D>=2:
        for k in range(1,D): x+=str(k)+'0'
        for k in range(1,D): x+=str(k-1)+str(D-1)
    if not x.endswith(str(D-1)): x+=str(D-1)
    return x
def build(u,p,L=None):
    a=u+p
    D=int(a[0])
    if L is None: L=len(a)+2
    x=prefix(D,L)
    if p=='':   # finite greedy t=u
        w=x+u+'0'*400; n=len(x)+len(u)+1; k=None
    else:
        M=60; w=x+u+p*M+str(D)*400; n=len(x)+len(u)+len(p)+1
    pi=pat(w,n); z=zeta(pi)
    ok = ''.join(map(str,z))==w[:n-1]
    return x,w,n,pi,z,ok
if __name__=='__main__':
    for arg in sys.argv[1:]:
        u,p=(arg.split('|')+[''])[:2]
        x,w,n,pi,z,ok=build(u,p)
        l=pi.index(n)+1; c=pi[n-1]; k=pi.index(c-1)+1 if c>1 else None
        print(arg,'prefix',x,'n',n,'zeta==digits',ok,'l',l,'c',c,'k',k)
        print('  pi',pi)
