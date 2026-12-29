# Family P_c = conv(+-e1, +-e2, +-(1,1,c)): closed-form G_i and both sides of Problem 5.1 (exact).
# Cross-check against check_exact.py for small c.
from fractions import Fraction as F
for c in range(3,61):
    P=7+2*(c//3); I=1+2*((c-1)//3)          # lattice points in P_c and in its interior
    G3=F(4*c,3); G2=F(P-I-2,2); G1=P-1-G3-G2  # Ehrhart coefficients via G(1)=#P, reciprocity -G(-1)=#int P
    lhs=(G2**2-2*G3*G1)/G3**2                 # sum of gamma_i^2
    rhs=F(9,4*c*c)+F(1,2)                     # sum (lambda_i/2)^2 with lambda=(3/c,1,1)
    print(c,"G=",G1,G2,G3,"sum gamma^2=",lhs,"sum (lambda/2)^2=",rhs,"VIOLATED" if lhs>rhs else ("equal" if lhs==rhs else "holds"))
