# independent check of the chain counterexample (exact rational-ish via mpmath)
import mpmath as mp, random, itertools
mp.mp.dps=30
phi=lambda x,m: mp.e**(-(x-m)**2/2)/mp.sqrt(2*mp.pi)
sig=lambda e: 1/(1+mp.e**(-e))
def root(x): return mp.mpf(1)/2 if x==0 else phi(x,0)/2
def mid(t,par): return mp.mpf(1)/2 if t==0 else phi(t,1 if par!=0 else 0)/2
def leaf(x,t):
    e=0 if t==0 else t-mp.mpf(1)/2
    return 1-sig(e) if x==0 else sig(e)*phi(x,0)
def G(z,t,s): return root(z)*mid(t,z)*leaf(s,t)
def H(z,t,s): return root(s)*mid(t,s)*leaf(z,t)
mx=0
for _ in range(5000):
    v=[0 if random.random()<.3 else mp.mpf(random.gauss(0,3)) for _ in range(3)]
    a,b=G(*v),H(*v); mx=max(mx,abs(a-b)/max(a,b))
print('max rel diff',mx)
# normalisation of each conditional
print('root',0.5+mp.quad(lambda x:phi(x,0)/2,[-mp.inf,mp.inf]))
for p in [0,1.3]: print('mid',0.5+mp.quad(lambda x:mid(x,p),[-mp.inf,mp.inf]))
for t in [0,0.7,-2]: print('leaf',leaf(0,t)+mp.quad(lambda x:leaf(x,t),[-mp.inf,mp.inf]))
# faithfulness: marginals over indicators/ values; test CI's numerically
# P(s!=0 | z) for z=0 and z nonzero
def Ps1(zind):
    m=1 if zind else 0
    return mp.mpf(1)/4+mp.quad(lambda t: phi(t,m)/2*sig(t-0.5),[-mp.inf,mp.inf])
print('P(s!=0|z=0)',Ps1(0),'P(s!=0|z!=0)',Ps1(1))
# z vs t | s : P(z!=0 | t, s) should depend on t for fixed s ; from H: z|t is leaf -> depends on t. and on s? G: z _||_ s | t holds. check t vs s | z: from G t|z mid, s|t leaf -> dependent.
# P(z!=0 | s=0) vs P(z!=0|s!=0)? symmetric to above. z-t given s: H says z|t,s = leaf(z,t) depends on t -> dependent. t-s given z: G says s|t,z=leaf(s,t) depends on t -> dependent.
# z _||_ t marginally? P(t!=0)=1/2 both; t|z mean differs -> dependent.
