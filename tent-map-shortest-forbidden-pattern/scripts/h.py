def h(mu,x,d=200):
    if d==0: return 0.5
    if x<=0.5: return 0.5*h(mu,2*mu*x,d-1)
    return 1-0.5*h(mu,2*mu*(1-x),d-1)
for n,ma in [(4,0.809017),(5,0.919643),(6,0.963781),(8,0.991791),(12,0.999509)]:
    c=2**(n-1)/(2**(n-1)+1)
    print(n, h(ma-1e-6,ma-1e-6), h(ma+1e-6,ma+1e-6), c)
