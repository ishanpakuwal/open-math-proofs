exec(open('tw.py').read().split("if __name__")[0])
import sys
L=int(sys.argv[1])
def path(ms):
    n=len(ms)+1; M=[[2]*n for _ in range(n)]
    for i in range(n): M[i][i]=1
    for i,m in enumerate(ms): M[i][i+1]=M[i+1][i]=m
    return M
cases=[]
for a in [4,5,0]: cases.append(('path',(a,3,a)))
for a,b in [(3,3),(3,4),(4,3),(4,4),(0,3)]: cases.append(('path',(b,a,3,a,b)))
cases.append(('path',(4,5,4)))
cases.append(('path',(3,5,3)))
for nm,ms in cases:
    M=path(ms); n=len(M); th=list(range(n))[::-1]
    r=run(M,th,L)
    print(nm,ms,'#T',r[0],'bad',len(r[1]),[(r[2][v],r[3][v],r[4][v],r[5][v]) for v in r[1]][:2],flush=True)
# trees with branching: s2-s3 central (m=3), s2 has leaves s0,s1 ; s3 has leaves s4,s5
for (m1,m3) in [(3,3),(4,3),(3,5),(0,3)]:
    n=6; M=[[2]*n for _ in range(n)]
    for i in range(n): M[i][i]=1
    E=[(0,2,m1),(1,2,m1),(2,3,m3),(3,4,m1),(3,5,m1)]
    for i,j,m in E: M[i][j]=M[j][i]=m
    th=[4,5,3,2,0,1]
    r=run(M,th,L); print('star',m1,m3,'#T',r[0],'bad',len(r[1]),[(r[2][v],r[3][v],r[4][v],r[5][v]) for v in r[1]][:2],flush=True)
