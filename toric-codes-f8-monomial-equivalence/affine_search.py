def affeq(P,Q,m):
    S={(a%m,b%m) for a,b in Q}
    if len({(a%m,b%m) for a,b in P})!=len(P) or len(S)!=len(Q): return 'collision'
    sols=[]
    for a in range(m):
     for b in range(m):
      for c in range(m):
       for d in range(m):
        from math import gcd
        if gcd((a*d-b*c)%m,m)!=1: continue
        for s in range(m):
         for t in range(m):
          if {((a*u+b*v+s)%m,(c*u+d*v+t)%m) for u,v in P}==S: sols.append((a,b,c,d,s,t))
    return sols
P74=[(0,1),(0,0),(1,0),(2,0),(3,0),(4,0),(-1,-1)]
P77=[(-1,1),(-1,0),(0,0),(1,0),(2,0),(3,0),(1,-1)]
P76=[(-1,1),(-1,0),(0,0),(1,0),(2,0),(3,0),(0,-1)]
P75=[(-1,1),(-1,0),(-1,-1),(0,0),(1,0),(2,0),(3,0)]
r=affeq(P74,P77,7); print('4~7',len(r),r[:2])
r=affeq(P76,P75,7); print('6~5',len(r),r[:2])
