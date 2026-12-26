# independent check: count words of length 9 over positive integers, by letter sum, avoiding u in generalized factor order
import numpy as np, sys
D=45
def count(u,N=9):
    n=len(u); M=max(u)
    # letter classes 1..M-1 exact, M means >=M
    lett=[]
    for v in range(1,M):
        p=np.zeros(D,dtype=object); p[v]=1; lett.append((v,p))
    p=np.zeros(D,dtype=object)
    for s in range(M,D): p[s]=1
    lett.append((M,p))
    st={():np.array([1]+[0]*(D-1),dtype=object)}
    for pos in range(N):
        new={}
        for key,poly in st.items():
            for v,lp in lett:
                w=key+(v,)
                if len(w)>=n and all(u[j]<=w[len(w)-n+j] for j in range(n)): continue
                k2=w[-(n-1):]
                conv=np.convolve(poly,lp)[:D]
                if k2 in new: new[k2]=new[k2]+conv
                else: new[k2]=conv
        st=new
    return sum(st.values())
a=count((2,1,4,3,5,6)); b=count((2,1,5,6,3,4))
for s in range(D):
    if a[s]!=b[s]: print("sum",s,"avoiders",a[s],b[s])
