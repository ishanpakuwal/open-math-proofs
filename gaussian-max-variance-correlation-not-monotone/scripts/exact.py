from mpmath import mp, mpf, asin, sqrt, pi, matrix, lu_solve
mp.dps=50
def orth(S2):  # S2 2x2 cov of (U,V): returns P, EUU, EUV, EVV over {U>0,V>0}
    s1=sqrt(S2[0][0]); s2=sqrt(S2[1][1]); r=S2[0][1]/(s1*s2)
    P=mpf(1)/4+asin(r)/(2*pi); q=sqrt(1-r*r)/(2*pi)
    return P, s1*s1*(P+r*q), s1*s2*(r*P+q), s2*s2*(P+r*q)
def var_max3(S):
    S=[[mpf(x) for x in row] for row in S]
    EM=mpf(0); EM2=mpf(0)
    for i in range(3):
        j,k=[t for t in range(3) if t!=i]
        # U=Zi-Zj, V=Zi-Zk
        cU=[S[i][t]-S[j][t] for t in range(3)]; cV=[S[i][t]-S[k][t] for t in range(3)]
        vU=cU[i]-cU[j]; vV=cV[i]-cV[k]; cUV=cU[i]-cU[k]
        cZU=S[i][i]-S[i][j]; cZV=S[i][i]-S[i][k]
        det=vU*vV-cUV**2
        be=(cZU*vV-cZV*cUV)/det; ga=(cZV*vU-cZU*cUV)/det
        ve=S[i][i]-(be*cZU+ga*cZV)
        P,EUU,EUV,EVV=orth([[vU,cUV],[cUV,vV]])
        # E[Zi 1]: E[U 1{U>0,V>0}] = s1*(1+r)/(2 sqrt(2pi)) ... use general: E[U1]= (sU/(2sqrt(2pi)))(1+r)
        s1=sqrt(vU); s2=sqrt(vV); r=cUV/(s1*s2)
        EU=s1*(1+r)/(2*sqrt(2*pi)); EV=s2*(1+r)/(2*sqrt(2*pi))
        EM+=be*EU+ga*EV
        EM2+=be*be*EUU+2*be*ga*EUV+ga*ga*EVV+ve*P
    return EM2-EM**2, EM
print(var_max3([[1,0,0],[0,1,0],[0,0,1]]))
from fractions import Fraction as F
for c in ['0.86','0.88','0.89','0.90']:
    print(c, mp.nstr(var_max3([[1,mpf(c),mpf('0.85')],[mpf(c),1,mpf('0.55')],[mpf('0.85'),mpf('0.55'),1]])[0],20))
