import itertools,sys
from s import nbases
def run(n):
    bad=0;tot=0
    for w in itertools.permutations(range(n)):
        B=[sum(1<<p for p in range(n) if w[p]<=w[k]) for k in range(n)]
        R=[sum(1<<p for p in range(k,n)) for k in range(n)]
        vals=set()
        for mask in range(1<<n):
            cols=[]
            for k in range(n):
                if mask>>k&1: cols+= [B[k]&R[k], B[k]|R[k]]
                else: cols+=[B[k],R[k]]
            vals.add(nbases(cols,n))
        tot+=1
        if len(vals)>1:
            bad+=1
            if bad<=3: print(w,vals)
    print(n,"bad",bad,"of",tot)
for n in range(2,int(sys.argv[1])+1): run(n)
