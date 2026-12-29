# Exact extremal sequence x -> ceil((1+(l x/T)^w) x): number of terms <= T against the bound.
from math import ceil, log, log2
def count(T,l,w):
    x,n=1,0
    while x<=T:
        n+=1
        x=max(x+1,ceil((1+(l*x/T)**w)*x-1e-9))
    return n
def bound(T,l,w):
    return (1+2/w)*(T/l)**(w/(w+1))+3+log(max(1,log2(l)))/log(1+w)
worst={}
for w in (1,.5,.25):
    for e in range(1,13):
        T=10**e
        for l in (.01,.1,1,2,10,1000,T):
            if l>T: continue
            n=count(T,l,w); assert n<=bound(T,l,w)
            if l<=1: worst[w]=max(worst.get(w,(0,)),(n/(T/l)**(w/(w+1)),T,l))
print("bound holds in every case; largest n/(T/l)^(w/(w+1)) for l<=1:",worst)
for e in (3,6,9,12,60,150): print("l=T=1e%d, w=1: n ="%e,count(10**e,10**e,1))
