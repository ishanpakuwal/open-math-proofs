#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n;
long long Ncount(unsigned S){
  // state: bits (slot i-1 used, slot i used, slot i+1 used) before processing i; slots 1..n
  long long dp[8]={0},nd[8]; dp[0]=1;
  for(int i=1;i<=n;i++){
    memset(nd,0,sizeof nd);
    for(int s=0;s<8;s++) if(dp[s]){
      // s bit0 = slot i-1, bit1 = slot i, bit2 = slot i+1
      if(!((S>>(i-1))&1)){ int t=(s>>1); nd[t]+=dp[s]; continue;}
      for(int d=-1;d<=1;d++){int slot=i+d; if(slot<1||slot>n) continue; int b=1<<(d+1); if(s&b) continue; int s2=s|b; nd[s2>>1]+=dp[s];}
    }
    memcpy(dp,nd,sizeof dp);
  }
  long long t=0; for(int s=0;s<8;s++) t+=dp[s]; return t;}
int main(int a,char**v){n=atoi(v[1]); unsigned F=1u<<n; long long *N=malloc(sizeof(long long)*F), *mx=malloc(sizeof(long long)*F), *mn=malloc(sizeof(long long)*F);
  long long mk[40],cntk[40]; for(int k=0;k<=n;k++){mk[k]=-1;cntk[k]=0;}
  for(unsigned S=0;S<F;S++){N[S]=Ncount(S); int k=__builtin_popcount(S); if(mk[k]<0||N[S]<mk[k]){mk[k]=N[S];cntk[k]=1;} else if(N[S]==mk[k]) cntk[k]++;}
  for(unsigned S=0;S<F;S++){ long long b=-1,c=-1; if(S==0){mx[S]=mn[S]=N[S];continue;}
    for(int i=0;i<n;i++) if((S>>i)&1){ long long x=mx[S^(1u<<i)], y=mn[S^(1u<<i)]; if(x>b)b=x; if(c<0||y<c)c=y;}
    mx[S]=N[S]+b; mn[S]=N[S]+c;}
  long long sum=0; for(int k=0;k<=n;k++) sum+=mk[k];
  printf("n=%d min=%lld sum_levelmin=%lld max=%lld\n",n,mn[F-1],sum,mx[F-1]);
  printf(" levelmins:"); for(int k=0;k<=n;k++) printf(" %lld(%lld)",mk[k],cntk[k]); printf("\n");
}
