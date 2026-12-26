import numpy as np, itertools, sys
def tables(adj, kmax, attack=True):
    """adj: n x n bool. Returns W[k]: array shape (n,)*k + (n,) : cops-to-move with cop tuple, robber r -> cops win.
    Also returns R[k]: robber-to-move position (after cop move) is lost for robber."""
    n=len(adj); A=adj.astype(bool); C=A|np.eye(n,dtype=bool)  # closed nbhd
    W={}; R={}
    # k=0: robber always wins
    W[0]=np.zeros((n,),bool); R[0]=np.zeros((n,),bool)
    for k in range(1,kmax+1):
        shape=(n,)*k+(n,)
        # immediate: cops to move win if some cop in N[r]
        idx=np.indices(shape)
        imm=np.zeros(shape,bool)
        for i in range(k): imm|=C[idx[i],idx[k]]
        occ=np.zeros(shape,bool)   # robber position occupied by a cop (after cop move -> captured)
        for i in range(k): occ|=(idx[i]==idx[k])
        # count cops at vertex x for each tuple: needed for robber moves
        Wk=imm.copy()
        while True:
            # robber-to-move loses at (S,r) if occ or all options lead to Wk
            Rk=occ.copy()
            allbad=np.ones(shape,bool)
            for x in range(n):
                # robber at r moves to x if x in N[r]
                nb=C[:,x]  # r with x in N[r]
                # cops at x?
                atx=np.zeros((n,)*k,bool)
                ii=np.indices((n,)*k)
                for i in range(k): atx|=(ii[i]==x)
                # non-attack move: no cop at x -> state Wk[S,x]
                res=np.where(atx[...,None], True, Wk[...,x][...,None]*np.ones(n,bool))
                # attack: cop at x, x != r, x adjacent to r -> remove one cop at x -> W[k-1][S', x]
                if attack:
                    att=np.zeros((n,)*k,bool)
                    # for each position i holding x, remove it (multiset equivalence)
                    done=np.zeros((n,)*k,bool)
                    for i in range(k):
                        sel=(ii[i]==x)&~done
                        # remaining tuple
                        rest=[ii[j] for j in range(k) if j!=i]
                        val=W[k-1][tuple(rest)+(np.full((n,)*k,x),)] if k>1 else np.full((n,)*k, W[0][x])
                        att=np.where(sel,val,att); done|=sel
                    res=np.where(atx[...,None], att[...,None]*np.ones(n,bool), res)
                else:
                    pass
                # only matters where x in N[r]; also attack only if x!=r (x==r with cop => occ anyway)
                allbad&= np.where(nb[None]*np.ones((n,)*k+(1,),bool) if False else np.broadcast_to(nb,shape), res, True)
            Rk|=allbad
            # cops to move win at (S,r) if exists cop move S->S' with Rk[S',r]
            D=Rk.copy()
            for i in range(k):
                D=np.moveaxis(np.tensordot(C.astype(np.int32),np.moveaxis(D,i,0).astype(np.int32),axes=(1,0))>0,0,i)
            newW=imm|D
            if (newW==Wk).all(): break
            Wk=newW
        W[k]=Wk; R[k]=Rk
    return W
def copnum(adj,kmax,attack):
    n=len(adj); C=adj|np.eye(n,dtype=bool)
    W=tables(adj,kmax,attack)
    for k in range(1,kmax+1):
        Wk=W[k]
        # cops place S; robber places r not on a cop (any r not in S); then cops move. Cops win iff exists S st all r notin S -> Wk[S,r]
        ii=np.indices((n,)*k); occ=np.zeros((n,)*k+(n,),bool)
        for i in range(k): occ|=(ii[i][...,None]==np.arange(n))
        ok=(Wk|occ).all(axis=-1)
        if ok.any(): return k
    return None
