import mpmath as mp
mp.mp.dps=50
def bis(f,lo,hi):
    flo=f(lo)
    for _ in range(200):
        mid=(lo+hi)/2; fm=f(mid)
        if (fm>0)==(flo>0): lo,flo=mid,fm
        else: hi=mid
    return lo
def roots(tau):
    tau=mp.mpf(tau); u=55-tau; w=2*tau; m=mp.mpf(108); e=55+tau
    f=lambda p:(m/e)**p+(w/e)**p-2
    c3=lambda p:(m/e)**p+(w/e)**p+2*(u/e)**p-2
    c2=lambda p:2*(u/e)**p+2*(w/e)**p-1
    p0=bis(f,mp.mpf(2),mp.mpf(1000)); b=bis(c3,mp.mpf(2),p0+1) if c3(2)<0 else None
    q2=bis(c2,mp.mpf(1),mp.mpf(1000))
    return p0,b,q2
for t in [45,46,46.5,47,48,50,52,52.9]:
    print(t,[mp.nstr(x,12) for x in roots(t)])
lo,hi=mp.mpf(46),mp.mpf(47)
for _ in range(80):
    mid=(lo+hi)/2; p0,b,q2=roots(mid)
    if b<q2: lo=mid
    else: hi=mid
print('tau*',lo, 't*=',lo/109)
