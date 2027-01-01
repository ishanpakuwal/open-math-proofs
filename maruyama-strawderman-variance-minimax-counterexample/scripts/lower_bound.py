# explicit lower bound L(p,k,a) <= Delta(beta=0) ; find least p (a = round(c p), a even or any) with L > 0
from mpmath import mp, log, sqrt, digamma, mpf
mp.dps=30
def L(p,k,a):
    m=mpf(p-a)/(a-k-2)
    return -1-log(mpf(k)/(p+k-a))-log(7+3*sqrt(m))-log(2)/2-(digamma(mpf(p+k)/2)-digamma(mpf(k)/2))/2
for k in [1,3,10,100]:
    for c in [0.5]:
        p=k+10
        while True:
            a=int(c*p)
            if a>k+2 and L(p,k,a)>0: break
            p=int(p*1.05)+1
        print("k",k,"c",c,"first p with L>0 ~",p,"L=",float(L(p,k,int(c*p))),"L at 10p:",float(L(10*p,k,int(c*10*p))))
