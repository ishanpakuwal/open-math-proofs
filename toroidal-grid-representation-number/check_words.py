"""Brute-force check that a word is a 3-uniform representation of the toroidal grid C_m x C_n.
Letters are written 'ij' = (row i, column j), rows mod m, columns mod n."""
import sys,itertools
def check(word,m,n):
    pos={}
    for t,x in enumerate(word): pos.setdefault((int(x[0]),int(x[1:])),[]).append(t)
    V=[(i,j) for i in range(m) for j in range(n)]
    assert set(pos)==set(V), 'vertex set'
    assert all(len(pos[v])==3 for v in V), 'not 3-uniform'
    def adj(a,b):
        return (a[0]==b[0] and (a[1]-b[1])%n in (1,n-1)) or (a[1]==b[1] and (a[0]-b[0])%m in (1,m-1))
    for u,v in itertools.combinations(V,2):
        s=sorted([(t,0) for t in pos[u]]+[(t,1) for t in pos[v]])
        alt=all(s[i][1]!=s[i+1][1] for i in range(5))
        if alt!=adj(u,v): return False,(u,v)
    return True,None
if __name__=='__main__':
    for f in sys.argv[1:]:
        m,n=map(int,f.split('_')[-1].split('.')[0].split('x'))
        w=open(f).read().split()
        print(f,'C_%d x C_%d:'%(m,n),check(w,m,n))
