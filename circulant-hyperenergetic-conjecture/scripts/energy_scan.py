import numpy as np
worst=(9,None)
for r in range(5,81):
  Nmax = 6000 if r<=20 else 2500
  for N in range(2*r+3, Nmax):
    k=np.arange(1,N); th=np.pi*k/N
    D=np.sin((2*r+1)*th)/np.sin(th)
    P=np.clip(D-1,0,None).sum(); t=N-2*r-1
    m=P/t
    if m<worst[0]: worst=(m,(r,N))
    if P<=t: print("FAIL",r,N)
print("min P/t",worst)
