#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  int k=atoi(argv[1]); long K=(long)k*k+k; long cnt=0;
  int *Tinv=malloc(sizeof(int)*(k+2)); char*seen=malloc(k+2);
  for(long n=1;n<2*K;n++){
    long m=n+k; int r=m%k, s=m%(k+1); long q=m/(k+1); int eps=(q%2)?-1:1;
    for(int j=0;j<=k;j++){Tinv[j]=-1;seen[j]=0;}
    for(int j=0;j<k;j++){int t=(((j-r)%k+k)%k+s)%(k+1); Tinv[t]=j;}
    long c=0; int cur=k; seen[k]=1;
    while(Tinv[cur]>=0){int prev=Tinv[cur]; int g=(cur>=s)?-eps:eps; c=1-c*g; cur=prev; seen[cur]=1;}
    int j0=-1; for(int j=0;j<k;j++) if(!seen[j]){j0=j;break;}
    if(j0<0) continue;
    int len=0; int mu=1; int y=j0;
    do{ int t=(((y-r)%k+k)%k+s)%(k+1); int g=(t>=s)?-eps:eps; mu*=-g; len++; y=t;}while(y!=j0);
    if(mu==-1 && (len%2==1) && c==0) cnt++;
  }
  printf("%d %ld %.5f\n",k,cnt,(double)cnt/k/k);
}
