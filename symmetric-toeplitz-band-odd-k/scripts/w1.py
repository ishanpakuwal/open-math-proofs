import sys; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from m2lib import model
import time
for k in [3,5,7,9,21,41,61,81,101]:
    K=k*k+k; c=0
    for n in range(1,2*K):
        M=model(n,k)
        if M['mu'] and M['mu'][0]==-1 and len(M['cyc'][0])%2==1 and (not M['cs'] or M['cs'][-1]==0): c+=1
    print(k,c,round(c/k/k,4),flush=True)
