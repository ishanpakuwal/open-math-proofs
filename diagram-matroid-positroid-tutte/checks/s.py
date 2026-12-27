import itertools,sys
def nbases(cols,n):
    # cols: list of row-bitmasks for each column
    m=len(cols); full=(1<<n)-1; cnt=0
    # DP over columns: dict from (number chosen) -> set of matched-row-masks? Need count of subsets. Use dp over columns of map rowmask-> number of column subsets achieving? overcounts multiple matchings.
    for I in itertools.combinations(range(m),n):
        reach={0}
        for c in I:
            new=set()
            for S in reach:
                av=cols[c]&~S
                while av:
                    b=av&-av; av^=b; new.add(S|b)
            reach=new
            if not reach: break
        if full in reach: cnt+=1
    return cnt
def run(n):
    bad=0
    for w in itertools.permutations(range(n)):
        cols=[0]*(2*n)
        for p in range(n):
            for c in range(w[p],n): cols[c]|=1<<p
            for i in range(p+1): cols[n+i]|=1<<p
        base=nbases(cols,n); seq=[base]
        for i in range(n):
            a,b=n+i,w[i]
            ra,rb=cols[a],cols[b]
            cols[a]=ra&rb; cols[b]=ra|rb
            seq.append(nbases(cols,n))
        if len(set(seq))>1:
            bad+=1
            if bad<=5: print(w,seq)
    print(n,"bad",bad)
if __name__=="__main__":
  for n in range(2,int(sys.argv[1])+1): run(n)
