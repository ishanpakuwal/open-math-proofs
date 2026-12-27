exec(open('check_all.py').read().split('bad=[]')[0])
for sizes in [(4,4,4),(2,2,3,3),(1,3,3,3)]:
    lhs=L(sp.prod([H[s] for s in sizes])); rhs=gf(list(sizes))
    print(sizes,'L_c =',sp.expand(lhs),'| matchings =',rhs,'| diff =',sp.factor(lhs-rhs), '| at c=1:',lhs.subs(c,1),rhs.subs(c,1))
