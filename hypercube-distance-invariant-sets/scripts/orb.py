import numpy as np, random, itertools, sys
n=int(sys.argv[1]); N=1<<n; trials=int(sys.argv[2]); maxorb=int(sys.argv[3])
pc=np.array([bin(i).count('1') for i in range(N)])
D=pc[np.arange(N)[:,None]^np.arange(N)[None,:]]
def app(p,t,x):
  y=0
  for i in range(n):
    if x>>i&1: y|=1<<p[i]
  return y^t
def di(C):
  H=np.array([np.bincount(D[c,C],minlength=n+1) for c in C])
  return (H==H[0]).all()
def sdi(C):
  ref=None
  sub=D[np.ix_(C,C)]
  for v in range(len(C)):
    a=sub[v][:,None]; b=sub[v][None,:]
    key=(a*(n+1)+b)*(n+1)+sub
    h=np.bincount(key.ravel(),minlength=(n+1)**3)
    if ref is None: ref=h
    elif (h!=ref).any(): return False
  return True
random.seed(int(sys.argv[4]) if len(sys.argv)>4 else 1)
found=0
for tr in range(trials):
  gens=[]
  for _ in range(random.choice([1,2])):
    p=list(range(n)); random.shuffle(p); t=random.randrange(N); gens.append((p,t))
  seen=[-1]*N; orbs=[]
  for x in range(N):
    if seen[x]>=0: continue
    o=[x]; seen[x]=len(orbs); st=[x]
    while st:
      y=st.pop()
      for p,t in gens:
        z=app(p,t,y)
        if seen[z]<0: seen[z]=len(orbs); o.append(z); st.append(z)
    orbs.append(o)
  if len(orbs)>maxorb or len(orbs)<3: continue
  k=len(orbs)
  for mask in range(1,1<<k):
    if bin(mask).count('1')<2: continue
    C=[x for i in range(k) if mask>>i&1 for x in orbs[i]]
    if len(C)>N//2: continue
    if di(C) and not sdi(C):
      print("FOUND n",n,"C",sorted(C)); found+=1; sys.exit()
print("none",trials)
