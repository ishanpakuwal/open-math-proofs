import numpy as np, itertools
def build(k,j,q,H,col,TD):
    """H: list of edges on vertices 0..h-1, col[e] in 0..k-1 proper; TD: list of blocks, each block = tuple of k points; point = (colour, idx)."""
    h=1+max(max(e) for e in H)
    V={}; E=set()
    def vid(x):
        if x not in V: V[x]=len(V)
        return V[x]
    def add(a,b): E.add((min(vid(a),vid(b)),max(vid(a),vid(b))))
    for B in range(len(TD)):
        for (a,b) in H: add(('H',B,a),('H',B,b))
    points={p for blk in TD for p in blk}
    for p in points:
        i=p[0]
        if i>=j: continue
        blocks=[B for B,blk in enumerate(TD) if p in blk]
        for ei,e in enumerate(H):
            if col[ei]!=i: continue
            m=('M',p,ei)
            for B in blocks:
                add(m,('H',B,e[0])); add(m,('H',B,e[1]))
            add(m,('S',i))
    for B in range(len(TD)):
        for a in range(h):
            add(('G',B,a),('H',B,a)); add(('G',B,a),('hub',))
    n=len(V); A=np.zeros((n,n),bool)
    for a,b in E: A[a,b]=A[b,a]=True
    return A,V
