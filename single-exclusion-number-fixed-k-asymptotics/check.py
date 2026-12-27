import itertools,sys
from cyc import spans, diamonds_from
def brute(n,tr):
    trs=[set(t) for t in tr]
    for u in range(2,n):
        for U in itertools.combinations(range(n),u):
            U=set(U)
            if not any(len(t&U)==2 for t in trs): return False
    return True
tr11=diamonds_from(11,[(0,10,2,6)]); print('n=11',len(tr11),'brute',brute(11,tr11))
# STS(13) + E
n=13
D={tuple(sorted(((a+s)%n,(b+s)%n,(c+s)%n))) for (a,b,c) in [(0,1,4),(0,2,8)] for s in range(n)}
blk={}
for B in D:
    for p in itertools.combinations(B,2): blk[p]=B
print('STS13 blocks',len(D), 'D alone spans?',spans(n,D))
# greedy E: maximise newly served blocks
served=set(); E=[]
cand=[t for t in itertools.combinations(range(n),3) if t not in D]
while len(served)<len(D):
    best=max(cand,key=lambda t:len({blk[p] for p in itertools.combinations(t,2)}-served))
    E.append(best); served|={blk[p] for p in itertools.combinations(best,2)}
F=D|set(E); print('E',len(E),'total',len(F),'4/9 C(n,2)=',4/9*78,'spans',spans(n,F),'brute',brute(n,F))
