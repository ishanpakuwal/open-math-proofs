import itertools,sys
sys.argv=['x','none']
exec(open('od.py').read().split("if __name__")[0])
X=set(tuple(map(int,l.strip())) for l in open('sol_psl29.txt'))
def ix(a,b): return 3*(a%3)+(b%3)
def mul(x,y): a,b=divmod(x,3);c,d=divmod(y,3); return ix(a*c-b*d,a*d+b*c)
add=lambda x,y: ix(x//3+y//3,x%3+y%3)
inv={x:y for x in range(1,9) for y in range(1,9) if mul(x,y)==ix(1,0)}
neg=lambda x: ix(-(x//3),-(x%3))
t=tuple([add(x,1) for x in range(9)]+[9]); m=tuple([mul(x,mul(ix(1,1),ix(1,1))) for x in range(9)]+[9])
r=tuple([9 if x==0 else neg(inv[x]) for x in range(9)]+[0])
G=closure([(t,idP),(m,idP),(r,idP)])
orbs=[];seen=set()
for v in sorted(X):
    if v in seen: continue
    o={act(g,v) for g in G}; seen|=o; orbs.append((v,len(o)))
print(len(orbs),orbs)
# extra symmetries: position perms, frobenius, PGL element
frob=tuple([ix(x//3,-(x%3)) for x in range(9)]+[9]); pg=tuple([mul(x,ix(0,1)) for x in range(9)]+[9])
for name,s in [('frob',frob),('pgl',pg)]:
    print(name,all(act((s,idP),v) in X for v in X))
for tau in itertools.permutations(range(5)):
    if all(act((idS,tau),v) in X for v in X): print('pos sym',tau)
