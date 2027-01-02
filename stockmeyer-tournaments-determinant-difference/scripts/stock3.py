from sympy import *
d,a,b,c,f=symbols('d a b c f')
K=Matrix([[a,b],[c,f]])
I2=eye(2);Z=zeros(2)
C0=eye(2);CJ=ones(2,2);C1=CJ-C0
def step(d,K,Cu,Cv):
    G=K/d
    Gb=diag(G,G); Cb=Matrix(BlockMatrix([[Z,Cu],[Cv,Z]]))
    S=eye(4)+Gb*Cb
    det_=simplify(d**2*S.det())
    Hinv=Gb-Gb*Cb*S.inv()*Gb
    ev=Matrix([0,0,1,1]); od=Matrix([1,1,0,0])
    Kn=Matrix([[ (ev.T*Hinv*ev)[0], (ev.T*Hinv*od)[0]],[ (od.T*Hinv*ev)[0],(od.T*Hinv*od)[0]]])*det_
    return factor(det_), Kn.applyfunc(factor)
# A_n: Cu=C0, Cv=C1 (order odds block first, evens second)
dn,Kn=step(d,K,C0,C1)
print('det A_n =',dn)
DB=step(d,K,C0,C1+CJ)[0]; DC=step(d,K.T,C1,C0+CJ)[0]
print('diff =',factor(DB-DC))
