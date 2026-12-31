#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  int k=atoi(argv[1]); long K=(long)k*k+k; long n0=atol(argv[2]), n1=atol(argv[3]);
  int *Tinv=malloc(sizeof(int)*(k+2)); char*seen=malloc(k+2);
  for(long n=n0;n<n1;n++){
    long m=n+k; int r=m%k, s=m%(k+1); long q=m/(k+1); int eps=(q%2)?-1:1;
    for(int j=0;j<=k;j++){Tinv[j]=-1;seen[j]=0;}
    for(int j=0;j<k;j++){int t=(((j-r)%k+k)%k+s)%(k+1); Tinv[t]=j;}
    long c=0; int cur=k; seen[k]=1; int h=0;
    while(Tinv[cur]>=0){int prev=Tinv[cur]; int g=(cur>=s)?-eps:eps; c=1-c*g; cur=prev; seen[cur]=1;h++;}
    int N=0,len=0,mu=0;
    for(int j=0;j<k;j++) if(!seen[j]){ int y=j; int L=0,M=1; do{int t=(((y-r)%k+k)%k+s)%(k+1); int g=(t>=s)?-eps:eps; M*=-g; seen[t]=1; L++; y=t;}while(y!=j); N++; len=L; mu=M;}
    printf("%ld r=%d s=%d N=%d l=%d mu=%d h=%d c=%ld\n",n,r,s,N,len,mu,h,c);
  }
}
