import itertools
from verify_lib import rank
# generic matrices in (x,y,z); each entry is set of variables
sp={
'd1':[['x','0','y','0'],['y','y','0','z'],['0','z','0','0']],
'd2':[['x','0','y','z'],['y','y','0','0'],['0','z','0','0']],
'd3':[['x','0','z','0'],['y','y','0','z'],['0','z','0','0']],
'd4':[['x','0','y','z'],['y','y','z','0'],['0','z','0','0']],
'd5':[['y','0','z','z'],['0','z','x','0'],['x','x','0','y']],
'e':[['x','0','y','z','0'],['y','y','0','0','z'],['0','z','0','0','0']],
}
def ev(e,v):
    if e=='0': return 0
    return sum(v['xyz'.index(c)] for c in e.split('+'))%2
for name,G in sp.items():
    best=0
    for h in itertools.product((0,1),repeat=3):
        if not any(h): continue
        # hyperplane: vectors v with h.v=0
        vs=[v for v in itertools.product((0,1),repeat=3) if any(v) and sum(a*b for a,b in zip(h,v))%2==0]
        mr=min(rank([[ev(e,v) for e in r] for r in G]) for v in vs)
        best=max(best,mr)
    print(name,'max mrk over hyperplanes',best)
