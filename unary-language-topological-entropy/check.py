# exact check of the counting bounds for the word x (rational h, integer arithmetic)
from fractions import Fraction as Q
def y(q):
    if q==0: return 1 if 0>>0&1 else 0   # log2 0 = 0 by convention, bit 0 of 0
    e=q.bit_length()-1; j=q-(1<<e); return (e>>j)&1 if j<64 else 0
for h in (Q(0),Q(1,3),Q(1,2),Q(3,5),Q(2,3),Q(1)):
    L=1<<18
    b=[(i*h.numerator)//h.denominator for i in range(L+1)]
    x=''.join(str(y(b[i])) if b[i+1]==b[i]+1 else '0' for i in range(L))
    r=[]
    for N in (1,2,3,4,6,8):
        c=len({x[i:i+N] for i in range(L-N)}); m=int(N*h)
        assert c<=(N+2)*2**(m+1)
        if m<=3: assert 2**m<=(N+2)*c   # factors for m<=3 all occur in this range
        r.append(c)
    print('h =',h,' factors of length 1,2,3,4,6,8:',r)
