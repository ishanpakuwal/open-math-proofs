import sys
from fam import graph, lexplus, rot
def sigma0(k):
    T="X0 K0 K3 K5 Y0 K6 K1 K-2 K4 KRUN K-5 K-6 K-7 K2 K-3 K-1 K-4 Y-3 Y-1 Y-5 X-5 Y-6 X-3 Y2 Y3 X3 Y-2 X-2 Y5 Y4 X2 X5 Y1 X1 Y6 X6 Y-4 X-4 Y-8 Y-7 X-7 X4 X-1 YXRUN X-8 X-6".split()
    out=[]
    base={'K':0,'X':k,'Y':2*k}
    for t in T:
        if t=='KRUN': out+= [i%k for i in range(7,k-8+1)]
        elif t=='YXRUN':
            for i in range(7,k-9+1): out+=[2*k+i%k, k+i%k]
        else: out.append(base[t[0]]+int(t[1:])%k)
    return tuple(out)
