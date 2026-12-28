def rank(M):
    M=[r[:] for r in M]; rk=0; rows=len(M); cols=len(M[0])
    for c in range(cols):
        p=next((i for i in range(rk,rows) if M[i][c]),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]
        for i in range(rows):
            if i!=rk and M[i][c]: M[i]=[a^b for a,b in zip(M[i],M[rk])]
        rk+=1
    return rk
