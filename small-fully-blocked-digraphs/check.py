# Plain check of both graphs from the definitions (no solver).
import itertools
def cay(m,S): return {(x,(x+s)%m) for x in range(m) for s in S}
def cyc(E,n): return sum(1 for a,b,c in itertools.permutations(range(n),3) if (a,b) in E and (b,c) in E and (c,a) in E)//3
E15=cay(15,{1,2,4,8})
assert all((b,a) not in E15 for a,b in E15)
assert cyc(E15,15)==0
assert all(any((a,c) in E15 and (c,b) in E15 for c in range(15)) for a,b in E15)
U={frozenset(e) for e in E15}
print("15-vertex graph: FBD; triangles per edge:",sorted({sum(1 for c in range(15) if frozenset((a,c)) in U and frozenset((b,c)) in U) for a,b in E15}))
E25=cay(25,{1,2,3,4,6,7,13}); c0=cyc(E25,25)
inc=[]
for e in E25:
    F=(E25-{e})|{(e[1],e[0])}; inc.append(cyc(F,25)-c0)
print("25-vertex graph: 3-cycles",c0,"; change after each of the",len(E25),"flips: min",min(inc),"max",max(inc))
