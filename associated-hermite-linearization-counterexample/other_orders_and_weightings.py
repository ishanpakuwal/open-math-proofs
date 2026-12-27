exec(open('check_all.py').read().split('bad=[]')[0])
import itertools
def gf2(sizes,rule):
    blocks=[]; pos=0
    for s in sizes: blocks.append(list(range(pos,pos+s))); pos+=s
    blk={v:i for i,b in enumerate(blocks) for v in b}; tot=0
    for M in matchings(list(range(pos))):
        if any(blk[a]==blk[b] for a,b in M): continue
        w=1
        for (a,b) in M:
            if rule=='noright': f=not any(a<p<b<q for (p,q) in M)
            elif rule=='noleft': f=not any(p<a<q<b for (p,q) in M)
            elif rule=='nonnested': f=not any(p<a and b<q for (p,q) in M)
            elif rule=='nonesting': f=not any(a<p and q<b for (p,q) in M)
            w*= c if f else 1
        tot+=w
    return sp.expand(tot)
for sizes in [(4,4,4),(2,2,3,3),(1,3,3,3)]:
    lhs=L(sp.prod([H[s] for s in sizes]))
    hits=[(o,rule) for o in set(itertools.permutations(sizes)) for rule in ('noright','noleft','nonnested','nonesting') if sp.expand(gf2(list(o),rule)-lhs)==0]
    print(sizes,hits)
