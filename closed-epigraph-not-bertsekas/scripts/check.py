import numpy as np
Phi=lambda a,b: 2*b+max(np.exp(-a),abs(b)) if b>=-1 else np.inf
Psi=lambda a,b: b if b>=-1 else np.inf
# inf Phi, inf Psi
print(min(Phi(a,b) for a in np.linspace(-5,40,200) for b in np.linspace(-1,1,201)))
# E' = {(w2,r): w2>=-2, r>=w2}: check min over decompositions equals w2 and is attained at b1=-1
for w2 in [-2,-1.5,-1,-0.3,0,0.7]:
    best=min(Phi(a,b1)+Psi(0,w2-b1) for b1 in np.linspace(-1,w2+1,401) for a in np.linspace(0,40,81))
    print(w2,best,Phi(0,-1)+Psi(0,w2+1))
# level sets at eps=1 : Phi<=0, Psi<=0 ; sup of b over Phi<=0
bs=[b for b in np.linspace(-1,0,100001) for a in [50] if Phi(a,b)<=0]
print(max(bs), Phi(1e6,0)>0)
