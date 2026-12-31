exec(open('cn3.py').read().split("random.seed(5)")[0])
import random, itertools
random.seed(7)
best=None
def conn(Tu,Td):
    V=[('u',x) for x in Tu]+[('d',x) for x in Td]
    if not V: return False
    adj=lambda a,b: a[0]!=b[0] and sum(abs(p-q) for p,q in zip(a[1],b[1]))==1
    seen={V[0]};st=[V[0]]
    while st:
        a=st.pop()
        for b in V:
            if b not in seen and adj(a,b): seen.add(b);st.append(b)
    return len(seen)==len(V)
found=[]
for t in range(20000):
    d=random.randint(3,5)
    U,D=setup(d)
    Tu={u for u in U if random.random()<0.75}; Td={v for v in D if random.random()<0.8}
    if len(Tu)!=len(Td) or not conn(Tu,Td): continue
    r=mats(d,Tu,Td,2)
    if r is None or r[0]=='AE': continue
    if r[0]!=r[1] and r[0]>0:
        found.append((len(Tu),d,r,sorted(set(U)-Tu),sorted(set(D)-Td)))
found.sort()
for f in found[:5]: print(f)
print(len(found))
