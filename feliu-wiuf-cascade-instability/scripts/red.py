import sympy as sp
E,F1,F2,S0,P0,S1,P1,X1,X2,Y1,Y2=sp.symbols('E F1 F2 S0 P0 S1 P1 X1 X2 Y1 Y2',positive=True)
a1,b1,c1,a2,b2,c2,d1,e1,g1,d2,e2,g2=sp.symbols('a1 b1 c1 a2 b2 c2 d1 e1 g1 d2 e2 g2',positive=True)
# a=a^E, b=b^E, c=c^E ; d=a^F, e=b^F, g=c^F
Eb,F1b,F2b,Sb,Pb=sp.symbols('Eb F1b F2b Sb Pb')
v=[X1,X2,S1,P1,Y1,Y2]
sub={E:Eb-X1,F1:F1b-Y1,F2:F2b-Y2,S0:Sb-S1-X1-X2-Y1,P0:Pb-P1-X2-Y2}
f=[a1*E*S0-(b1+c1)*X1,
   a2*S1*P0-(b2+c2)*X2,
   c1*X1+e1*Y1+(b2+c2)*X2-(d1*F1+a2*P0)*S1,
   e2*Y2+c2*X2-d2*F2*P1,
   d1*F1*S1-(e1+g1)*Y1,
   d2*F2*P1-(e2+g2)*Y2]
fr=[sp.expand(x.subs(sub)) for x in f]
J=sp.Matrix(6,6,lambda i,j: sp.diff(fr[i],v[j]))
back={Eb:E+X1,F1b:F1+Y1,F2b:F2+Y2,Sb:S0+S1+X1+X2+Y1,Pb:P0+P1+X2+Y2}
J=J.subs(back).applyfunc(sp.expand)
sp.pprint(J)
import pickle; pickle.dump(J,open('J.pkl','wb'))
