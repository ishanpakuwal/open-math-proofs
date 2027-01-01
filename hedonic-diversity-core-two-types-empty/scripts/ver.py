from fractions import Fraction as F
from core2 import make
def chk(tot,o1,o2):
    rank=[{F(t):i for i,t in enumerate(o.split())} for o in (o1,o2)]
    # single-peaked check
    for r in rank:
        order=sorted(r,key=r.get); th=sorted(r)
        lo=hi=th.index(order[0])
        for t in order[1:]:
            i=th.index(t)
            assert i==lo-1 or i==hi+1, "not SP"
            lo=min(lo,i); hi=max(hi,i)
    core,_,_=make([(0,1,tot[0]),(0,0,tot[1]),(1,1,tot[2]),(1,0,tot[3])])
    return core(rank,find_all=True)
print(chk([5,1,3,1],"7/8 6/7 5/6 4/5 7/9 8/9 1/1 3/4 5/7 2/3 3/5 1/2 1/3 0/1","4/5 5/6 7/9 6/7 3/4 7/8 8/9 5/7 2/3 3/5 1/2 1/3 0/1 1/1"))
print(chk([0,4,3,6],"1/6 1/7 2/11 1/8 1/5 1/9 1/10 2/9 3/13 1/11 1/4 0/1 3/11 2/7 3/10 1/3 3/8 2/5 3/7 1/2 3/5 2/3 3/4 1/1","1/9 1/8 1/10 1/7 1/11 1/6 0/1 2/11 1/5 2/9 3/13 1/4 3/11 2/7 3/10 1/3 3/8 2/5 3/7 1/2 3/5 2/3 3/4 1/1"))
