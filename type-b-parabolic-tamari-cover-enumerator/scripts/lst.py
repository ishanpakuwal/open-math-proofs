import itertools,sys
succ=lambda v: 1 if v==-1 else v+1
def elems(n,t):
    reg=lambda i: 0 if abs(i)<=t else i
    idx=[i for i in range(-n,n+1) if i!=0]
    out=[]
    for perm in itertools.permutations(range(1,n+1)):
        for signs in itertools.product([1,-1],repeat=n):
            p={i+1:perm[i]*signs[i] for i in range(n)}
            P=lambda i: p[i] if i>0 else -p[-i]
            if any(P(i)>=P(i+1) for i in range(1,t)) or (t>=1 and P(1)<0): continue
            bad=False
            for i in idx:
                for k in idx:
                    if k<=i or P(i)!=succ(P(k)): continue
                    for j in range(max(i+1,1),k):
                        if len({reg(i),reg(j),reg(k)})<3: continue
                        if (j>t and P(j)>P(i)) or (j<=t and P(j)<P(k)): bad=True;break
                    if bad:break
                if bad:break
            if bad: continue
            c=sum(1 for i in range(1,n+1) if P(i)==-1)
            c+=sum(1 for i in range(1,n+1) for k in range(i+1,n+1) if P(i)==succ(P(k)))
            c+=sum(1 for i in range(1,n+1) for k in range(i+1,n+1) if P(-k)==succ(P(i)))
            out.append((tuple(P(i) for i in range(1,n+1)),c))
    return out
if __name__=='__main__':
    n,t=int(sys.argv[1]),int(sys.argv[2])
    for w,c in sorted(elems(n,t),key=lambda x:(x[1],x[0])): print(c,w)
