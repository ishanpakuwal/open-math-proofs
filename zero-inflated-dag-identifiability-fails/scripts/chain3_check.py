# p_G: z -> t -> s ; p_G': s -> t -> z. density wrt (delta0+Leb)^3. mu=1, pi=1/2, P(t!=0|.)=1/2
import math,random
ph=lambda y,m:math.exp(-(y-m)**2/2)/math.sqrt(2*math.pi)
sg=lambda x:1/(1+math.exp(-x))
root=lambda y:.5 if y==0 else .5*ph(y,0)
mid=lambda t,a:.5 if t==0 else .5*ph(t,1 if a else 0)          # t | neighbour's indicator
leaf=lambda y,t:(lambda p:1-p if y==0 else p*ph(y,0))(.5 if t==0 else sg(t-.5))
m=0
for _ in range(20000):
    z,t,s=[random.choice([0,random.gauss(0,2)]) for _ in range(3)]
    a=root(z)*mid(t,z)*leaf(s,t); b=root(s)*mid(t,s)*leaf(z,t)
    m=max(m,abs(a/b-1))
print("max rel diff",m)
