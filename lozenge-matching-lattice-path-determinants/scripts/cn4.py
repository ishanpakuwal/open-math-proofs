exec(open('cn3.py').read().split("random.seed(5)")[0])
import random,sys
random.seed(int(sys.argv[1]))
mis=0;tested=0;nz=0
for trial in range(400):
    d=random.randint(6,9)
    U,D=setup(d)
    rd=random.randint(1,6); ru=d+rd
    # remove ups preferentially along boundary? random
    Tu=set(U)-set(random.sample(U,ru)); Td=set(D)-set(random.sample(D,rd))
    Ul=sorted(Tu); Dl=sorted(Td)
    Z=sp.Matrix(len(Ul),len(Dl),lambda i,j: 1 if sum(abs(x-y) for x,y in zip(Ul[i],Dl[j]))==1 else 0)
    Np=Nprime(d,Tu,Td)
    if Np is None: continue
    tested+=1
    dz,dn=abs(Z.det(method='bareiss')),abs(Np.det(method='bareiss'))
    if dz or dn: nz+=1
    if dz!=dn:
        mis+=1; print('MISMATCH d',d,sorted(set(U)-Tu),sorted(set(D)-Td),dz,dn); break
print('tested',tested,'nonzero',nz,'mismatch',mis)
