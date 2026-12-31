import sympy as sp, pickle
a,D,d5,rts=pickle.load(open('liu.pkl','rb'))
mu=sp.Symbol('mu',positive=True)
print('a_i coeffs all >=0:',[all(x>=0 for x in sp.Poly(sp.numer(sp.together(ai)),mu).all_coeffs()) for ai in a[1:]], 'denoms', [sp.denom(sp.together(ai)) for ai in a[1:]][:2])
for k in range(1,5):
    pk=sp.Poly(sp.numer(sp.together(D[k])),mu); print('D%d'%k,'deg',pk.degree(),'all coeff >=0:',all(x>=0 for x in pk.all_coeffs()),'denom',sp.denom(sp.together(D[k])))
print('D5 squarefree:', sp.gcd(d5, d5.diff(mu)).degree()==0, 'denom', sp.denom(sp.together(D[5])))
lo,hi=sp.Rational(1155119,10000),sp.Rational(1155120,10000)
print('one sign change in D5 coefficients:',sum(1 for x,y in zip(d5.all_coeffs(),d5.all_coeffs()[1:]) if x*y<0)==1)
print('root in',lo,hi,'sign D5 at lo,hi',sp.sign(d5.eval(lo)),sp.sign(d5.eval(hi)))
pickle.dump((lo,hi),open('root.pkl','wb'))
