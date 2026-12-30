import pickle
cat,certs=pickle.load(open('catalogue.pkl','rb'))
from collections import defaultdict
grp=defaultdict(list); gi={}
for k,(par,P) in enumerate(cat):
    gi[k]=len(grp[len(par)]); grp[len(par)].append(k)
OFF=131072
def packrec(par,P):
    f=[len(par)]+par+[c+OFF for p in P for c in p]
    assert all(0<=x<2**18 for x in f)
    return sum(x<<(18*j) for j,x in enumerate(f))
def packcert(t,pi,sg):
    f=[t]+pi+sg; assert all(0<=x<2048 for x in f)
    return sum(x<<(11*j) for j,x in enumerate(f))
L=["namespace Heitzig",""]
for s in range(1,14):
    L.append(f"def recs{s} : List Nat := [\n"+",\n".join(str(packrec(*cat[k])) for k in grp[s])+"]\n")
    if s<13:
        rows=["["+",".join(str(packcert(gi[t],pi,sg)) for t,pi,sg in certs[k])+"]" for k in grp[s]]
        L.append(f"def certs{s} : List (List Nat) := [\n"+",\n".join(rows)+"]\n")
L.append("def recs : Nat → List Nat\n"+"".join(f"  | {s} => recs{s}\n" for s in range(1,14))+"  | _ => []\n")
L.append("def certs : Nat → List (List Nat)\n"+"".join(f"  | {s} => certs{s}\n" for s in range(1,13))+"  | _ => []\n")
L.append("end Heitzig")
open('HZData.lean','w').write("\n".join(L))
