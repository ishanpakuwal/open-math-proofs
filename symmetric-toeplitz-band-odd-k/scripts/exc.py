import sys; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from m2lib import model
bad=0
for k in range(1,40,2):
    K=k*k+k
    prev=None
    for n in range(1,2*K+3):
        M=model(n,k); mu=M['mu'][0] if M['mu'] else None
        if prev is not None and mu is not None and prev is not None and prev!=mu: bad+=1
        prev=mu
        Nn=len(M['cyc'])
        if n>1 and abs(Nn-Nprev)!=1: bad+=1
        Nprev=Nn
print("bad",bad)
