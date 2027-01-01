# values A_k,B_k along slope with case [2] for all k>K
import sys, math
from fractions import Fraction
def run(a, K=0, tK=None):
    # a: list of partial quotients a_1..a_n ; q_{-1}=0? use q_0=1,q_{-1}=0
    q=[0,1]  # q_{-1}, q_0
    for x in a: q.append(x*q[-1]+q[-2])
    # q index shift: q_k = q[k+1]
    eta=lambda k: q[k]/q[k+1]
    vals=[]
    t = tK if tK is not None else 0.5*eta(K+1)
    # t_k for k>K via t_k = eta_k (t_{k-1}+eta_{k-1})
    tprev=t; 
    for k in range(K+1,len(a)+1):
        if k==K+1: tk=tprev
        else: tk=eta(k)*(tprev+eta(k-1))
        e=eta(k)
        A=1+(1+e)/(tk+1+e); B=1+(tk+e)/(1+e)
        vals.append((k,A,B,min(A,B)))
        tprev=tk
    return vals
r1=(48+math.sqrt(10))/31; rmax=math.sqrt(10)-1.5
def block(m): return [2,1,1]*m+[2,1,1,1]
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='per':
        for n in range(1,12):
            a=[1]+block(n)*int(200/(3*n+4)+3)
            v=run(a,K=1)
            last=v[-(3*n+4)*2:]
            print(n, min(x[3] for x in last), r1-min(x[3] for x in last))
    else:
        ms=[int(x) for x in sys.argv[2:]]
        a=[1]
        for m in ms: a+=block(m)
        v=run(a,K=1)
        # report min per block
        pos=2
        for m in ms:
            L=3*m+4
            seg=[x for x in v if pos<=x[0]<pos+L]
            mn=min(seg,key=lambda x:x[3])
            print(m, 'block min %.12f at phase %d'%(mn[3],mn[0]-pos), 'r1-min=%.3e'%(r1-mn[3]))
            pos+=L
