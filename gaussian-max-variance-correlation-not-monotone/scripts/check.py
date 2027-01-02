# 50-digit check of Theorem 2's example with the exact quadrant-moment formula (exact.py) and the triangle formula.
exec(open('exact.py').read().split('print(var_max3([[1,0')[0])
def tri(r12,r13,r23):
    d=[sqrt(2*(1-r)) for r in (r12,r13,r23)]; P=sum(d); s=P/2
    A=sqrt(s*(s-d[0])*(s-d[1])*(s-d[2])); return 1+A/pi-P**2/(8*pi)
h,s8=mpf(1)/2,mpf(7)/8
for r in (mpf(41)/50, mpf(679)/800):
    print(mp.nstr(r,6), mp.nstr(var_max3([[1,r,h],[r,1,s8],[h,s8,1]])[0],30), mp.nstr(tri(r,h,s8),30))
