exec(open('dx.py').read().split('R=[]')[0])
import math
n1=(F(-1),F(2)); n2=(F(4),F(-3)); u=(F(-2),F(-5)); z=(F(-7,2),F(3))
PA=lambda x:pcone(x,n1,n2); PB=lambda x:pl(x,u)
def nrm(v): return math.sqrt(float(dot(v,v)))
b=z; M=[]
for n in range(30): b=PB(PA(b)); M.append(b)
b=z;p=(F(0),F(0));q=(F(0),F(0)); D=[]
for n in range(30):
    a=PA(add(b,p)); p=sub(add(b,p),a); bn=PB(add(a,q)); q=sub(add(a,q),bn); b=bn; D.append((b,a))
for n in range(0,30,3):
    bm=M[n]; bd,ad=D[n]
    print(n,'MAP',['%.3g'%float(x) for x in bm],'%.3g'%nrm(bm),' Dyk b',['%.3g'%float(x) for x in bd],'%.3g'%nrm(bd),'a on n1?',dot(n1,ad)==0,'n2?',dot(n2,ad)==0)
print('MAP ratio',float(dot(M[20],M[20])/dot(M[19],M[19]))**0.5,'Dyk ratio',float(dot(D[20][0],D[20][0])/dot(D[19][0],D[19][0]))**0.5)
def cos2(e,u): return float(dot(e,u)**2/(dot(e,e)*dot(u,u)))
e1=(n1[1],-n1[0]); e2=(n2[1],-n2[0])
print('cos^2 edge1',cos2(e1,u),'edge2',cos2(e2,u))
# structural check
uu=dot(u,u)
b=z;p=(F(0),F(0));q=(F(0),F(0))
rho1=F(dot(e1,u)**2, dot(e1,e1)*uu); rho2=F(dot(e2,u)**2, dot(e2,e2)*uu)
print('rho1',rho1,'rho2',rho2)
s_coef=dot(n1,u)/dot(n1,n1)
for n in range(6):
    a=PA(add(b,p)); p=sub(add(b,p),a); bn=PB(add(a,q)); q=sub(add(a,q),bn); b=bn
    c=dot(b,u)/uu
    # p = lam n1 ?
    lam = p[0]/n1[0]
    print(n,'b=c u with c=',c,' p parallel n1:',sc(lam,n1)==p,'lam',lam,' invariant lam>= -s_coef*c/(1-rho1):', lam >= -s_coef*c/(1-rho1))
# edge ray directions: A = {n1.x<=0, n2.x<=0}; ray of E1 inside A: e1 or -e1 with n2.(ray)<=0
r1 = e1 if dot(n2,e1)<=0 else sc(-1,e1); r2 = e2 if dot(n1,e2)<=0 else sc(-1,e2)
print('proj of u onto E1 along ray r1 positive:', dot(u,r1)>0, ' proj onto E2 ray positive:', dot(u,r2)>0)
print('n1.u',dot(n1,u),'n2.u',dot(n2,u))
