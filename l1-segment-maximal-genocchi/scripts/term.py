import itertools,sys
def N(u):
    n=len(u); lo=[min(i,u[i]) for i in range(n)]; hi=[max(i,u[i]) for i in range(n)]
    dp={0:1}
    for i in range(n):
        nd={}
        for m,c in dp.items():
            for v in range(lo[i],hi[i]+1):
                if not m>>v&1: nd[m|1<<v]=nd.get(m|1<<v,0)+c
        dp=nd
    return sum(dp.values())
def moves(u):
    n=len(u)
    for i in range(n):
        for j in range(i+1,n):
            x,y=u[i],u[j]
            if x>i and y>j and x>y: return True   # U,U nested (j's interval inside i's): [j,y] sub [i,x]
            if x<i and y<j and x>y: return True   # D,D nested: [y,j] contains [x,i]
            if x<y and i<=x and y<=j: return True
            if x<y and x<=i and j<=y: return True
    return False
if __name__=="__main__":
  for n in range(1,int(sys.argv[1])+1):
    T=[u for u in itertools.permutations(range(n)) if not moves(u)]
    print(n,len(T),[(''.join(str(a+1) for a in u),N(u)) for u in T])
