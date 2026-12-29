import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lst import states, qterms, amp1
def Phi(t):
    q=[x for _,x in t]
    if all(x==0 for x in q): return 1
    if q[0]==1 and q[-1]==-1 and all(x==0 for x in q[1:-1]): return -2
    return 0
if __name__=="__main__":
  for h in (2,4,6):
     for L in range(h+2,15,2):
         bad=0;n=0
         for s in states(L,h+1):
             if sum(q for _,q in s)!=-1: continue
             n+=1
             if sum(c*Phi(t) for c,t in qterms(L,s,amp1)): bad+=1
         print(h,L,n,'bad',bad,flush=True)
