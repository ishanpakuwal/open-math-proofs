#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n;
long long Ncount(unsigned S){ long long dp[8]={0},nd[8]; dp[0]=1;
  for(int i=1;i<=n;i++){ memset(nd,0,sizeof nd);
    for(int s=0;s<8;s++) if(dp[s]){ if(!((S>>(i-1))&1)){ nd[s>>1]+=dp[s]; continue;}
      for(int d=-1;d<=1;d++){int slot=i+d; if(slot<1||slot>n) continue; int b=1<<(d+1); if(s&b) continue; nd[(s|b)>>1]+=dp[s];}}
    memcpy(dp,nd,sizeof dp);}
  long long t=0; for(int s=0;s<8;s++) t+=dp[s]; return t;}
int main(int a,char**v){n=atoi(v[1]); unsigned F=1u<<n; long long *mx=malloc(sizeof(long long)*F);
  for(unsigned S=0;S<F;S++){ long long b=0; for(int i=0;i<n;i++) if((S>>i)&1){ long long x=mx[S^(1u<<i)]; if(x>b)b=x;} mx[S]=Ncount(S)+b;}
  printf("n=%d max=%lld order(last..first):",n,mx[F-1]);
  unsigned S=F-1; while(S){ long long need=mx[S]-Ncount(S); for(int i=0;i<n;i++) if(((S>>i)&1)&&mx[S^(1u<<i)]==need){printf(" %d",i+1);S^=1u<<i;break;} }
  printf("\n");}
