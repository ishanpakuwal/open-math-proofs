exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'check_brute.py')).read().split('for n in range')[0])
w=x+y+1; e=x*y+x+y
def guess(k,l): return sp.expand(sum(sp.binomial(k,j)*sp.binomial(l,j)*e**j*w**(k+l-2*j) for j in range(min(k,l)+1)))
for k,l in [(1,1),(2,2),(2,3),(3,2),(1,3),(3,3),(2,4)]:
    print(k,l,sp.expand(G(k,l)-guess(k,l))==0)
