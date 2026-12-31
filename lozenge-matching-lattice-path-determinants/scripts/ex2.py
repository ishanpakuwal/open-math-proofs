exec(open('cn3.py').read().split("random.seed(5)")[0])
U,D=setup(4)
ru=[(0,0,3),(0,1,2),(0,2,1),(2,1,0),(3,0,0)]; rd=[(0,1,1)]
Tu=set(U)-set(ru);Td=set(D)-set(rd)
k=2;A=[];E=[]
for u in U:
    n=list(u)
    nd=None if n[k]==0 else (n[0],n[1],n[2]-1)
    inU=u in Tu; inD=(nd in Td) if nd else False
    pt=(4-1-u[1],u[0])
    if inU and not inD: A.append((u,pt))
    if inD and not inU: E.append((u,pt))
print("A",A);print("E",E)
print(sorted(U),sorted(D))
print(mats(4,Tu,Td,2), abs(Nprime(4,Tu,Td).det()), Nprime(4,Tu,Td))
import sympy as sp
