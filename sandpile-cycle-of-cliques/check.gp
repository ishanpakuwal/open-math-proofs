G(r,n)={my(N=r+r*(n-2),A=matrix(N,N),L);for(e=0,r-1,my(vs=vector(n));vs[1]=e+1;vs[2]=(e+1)%r+1;for(j=3,n,vs[j]=r+e*(n-2)+(j-2));for(a=1,n,for(b=a+1,n,A[vs[a],vs[b]]=1;A[vs[b],vs[a]]=1)));L=-A;for(i=1,N,L[i,i]=sum(j=1,N,A[i,j]));L}
inv(r,n)={my(L=G(r,n),N=#L,M=matrix(N-1,N-1,i,j,L[i,j]),d=matsnf(M));select(x->x>1,d)}
chk(r,n)={my(d=inv(r,n),q=concat(vector(r*(n-2)-2,i,n),[2*r*n]));print(r," ",n," ",vecsort(d)==vecsort(q)," ",d)}
for(r=3,9,for(n=3,9,chk(r,n)))
