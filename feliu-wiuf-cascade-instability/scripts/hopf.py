exec(open('ex1.py').read().split('for (e1')[0])
R=sp.Rational
for q in [10**4,10**5]:
    v=[R(1,1000),R(2,10**6),R(1,1000),1,R(1,10),1,q,1,R(2,10**6),R(1,1000),1,R(2*10**6,11)+R(1,10**6),R(1,10**6)]
    print(q,test(v))
