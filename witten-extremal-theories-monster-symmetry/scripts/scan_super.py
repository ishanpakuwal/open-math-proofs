D=(1,4371,96255,1139374); N=3724378
ch={'2a':(1,-493,4863,-26962),'2b':(1,275,2047,8878),'2c':(1,-53,103,782),'2d':(1,19,255,-338)}
ok={}
for b1 in range(0,2):
  for b3 in (0,1):
    for b5 in range(0,6):
      for b2 in range(b3,b5+1):
        if b1>b3: continue
        r=81-16*b5-64*b3
        if r>=1: ok.setdefault(-166+256*b5+4096*b2+33792*b3+196608*b1,[]).append((b1,b3,b2,b5,r))
print(sorted(ok))
sols=[]
for d in range(4):
  for c in range(N//D[2]+1):
    for b in range(N//D[1]+1):
      a=N-b*D[1]-c*D[2]-d*D[3]
      if a<0: break
      sols.append((a,b,c,d))
print(len(sols), min(s[0] for s in sols), min(sum(s) for s in sols))
S2=[s for s in sols if s[0]>=2]
for k,x in ch.items():
    good=[s for s in S2 if sum(p*q for p,q in zip(s,x)) in ok]; print(k,len(good),good[:5])
    mod=[s for s in S2 if (sum(p*q for p,q in zip(s,x))+166)%256==0]; print('  mod 256 only',len(mod))
al=[s for s in S2 if all(sum(p*q for p,q in zip(s,x)) in ok for x in ch.values())]
print('all four',len(al),al[:20])
for s in al[:20]+[(7,4,3,3)]: print(s,{k:sum(p*q for p,q in zip(s,x)) for k,x in ch.items()})
# mod-only for all four
m=[s for s in S2 if all((sum(p*q for p,q in zip(s,x))+166)%256==0 for x in ch.values())]; print('mod 256 all four',len(m),m[:8])
print('--- subsets'); import itertools
val={s:{k:sum(p*q for p,q in zip(s,x)) for k,x in ch.items()} for s in S2}
for r in (1,2,3):
  for sub in itertools.combinations(ch,r):
    print(sub,sum(all(val[s][k] in ok for k in sub) for s in S2))
# looser: drop the supersymmetry inequalities, keep b>=0 and twisted Ramond count >=1 (b1/2 excluded by it)
loose=set()
for b3 in (0,1):
  for b5 in range(6):
    if 81-16*b5-64*b3<1: continue
    for b2 in range(0,1000):
      for b1 in range(0,20): loose.add(-166+256*b5+33792*b3+4096*b2+196608*b1)
print('loose all four',sum(all(v[k] in loose for k in ch) for v in val.values()))
# 2.B : e copies of 96256
print('2.B centre:',[e for e in range(0,39) if N-2*96256*e in ok])
print('Monster 2A,2B:',[b for b in range(0,19) if N-b*196883>=2 and (N-b*196883+4371*b in ok or N-b*196883+275*b in ok)])
