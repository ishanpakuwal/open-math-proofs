from mpmath import mp, quad, beta, log, mpf
mp.dps=25
def phi(a,n,p,R):
    num=quad(lambda t: t**(p/2-a/2-1)*(1-t)**(a/2-1)*(1-R*t)**((n-p-a-1)/2),[0,1])
    den=quad(lambda t: t**(p/2-a/2-1)*(1-t)**(a/2-1)*(1-R*t)**((n-p-a+1)/2),[0,1])
    return (n-p-1)/(n-a-1)*num/den
def D0(a,n,p):
    k=n-p-1
    dens=lambda b: b**(p/2-1)*(1-b)**(k/2-1)/beta(mpf(p)/2,mpf(k)/2)
    f=lambda b: dens(b)*((phi(a,n,p,b)-1)*(1-b)*(n-1)/k - log(phi(a,n,p,b)))
    return quad(f,[0,0.5,0.9,0.99,1])
if __name__=="__main__":
  for (n,p,a) in [(12,10,2),(12,10,3),(12,10,6),(12,10,8)]:
    print(n,p,a, D0(mpf(a),mpf(n),mpf(p)),flush=True)
