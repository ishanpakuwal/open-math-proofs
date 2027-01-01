#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n; int u[16]; long long best; int nbest; long long dp[1<<12];
int lo[16],hi[16];
long long cnt(){
  for(int i=0;i<n;i++){lo[i]=i<u[i]?i:u[i];hi[i]=i<u[i]?u[i]:i;}
  memset(dp,0,sizeof(long long)<<n); dp[0]=1;
  for(int m=0;m<(1<<n);m++){ if(!dp[m])continue; int i=__builtin_popcount(m); if(i==n)continue;
    for(int v=lo[i];v<=hi[i];v++) if(!(m>>v&1)) dp[m|1<<v]+=dp[m];}
  return dp[(1<<n)-1];
}
int used[16];
void rec(int i){ if(i==n){ long long c=cnt(); if(c>best){best=c;nbest=0;} if(c==best){ if(nbest<6){printf("  ");for(int k=0;k<n;k++)printf("%d",u[k]+1);printf("\n");} nbest++;} return;}
  for(int v=0;v<n;v++) if(!used[v]){used[v]=1;u[i]=v;rec(i+1);used[v]=0;} }
int main(int c,char**a){ for(n=1;n<=atoi(a[1]);n++){best=0;nbest=0; rec(0); printf("n=%d max=%lld #argmax=%d\n",n,best,nbest); fflush(stdout);} }
