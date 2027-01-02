#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#define n 5
#define N 32
int pc[N];
int main(int argc,char**argv){
  for(int i=0;i<N;i++)pc[i]=__builtin_popcount(i);
  uint32_t wm[n+1]={0}; for(int i=0;i<N;i++) wm[pc[i]]|=1u<<i;
  // xor-permutation of a mask: perm[v](mask) computed via byte tables would be complex; do bit loop
  long long ndi=0,nex=0;
  for(uint64_t m=1;m<(1ull<<N);m+=2){
    uint32_t M=(uint32_t)m; int d0[n+1];
    for(int k=0;k<=n;k++) d0[k]=__builtin_popcount(M&wm[k]);
    int ok=1; int C[N],c=0; for(int i=0;i<N;i++) if(M>>i&1) C[c++]=i;
    for(int a=1;a<c&&ok;a++){int v=C[a]; int d[n+1]={0};
      for(int b=0;b<c;b++) d[pc[v^C[b]]]++;
      for(int k=0;k<=n;k++) if(d[k]!=d0[k]){ok=0;break;}}
    if(!ok) continue; ndi++;
    // strong check
    static int T0[n+1][n+1][n+1],T[n+1][n+1][n+1];
    memset(T0,0,sizeof T0);
    for(int x=0;x<c;x++)for(int y=0;y<c;y++) T0[pc[C[x]]][pc[C[y]]][pc[C[x]^C[y]]]++;
    for(int a=1;a<c;a++){int v=C[a]; memset(T,0,sizeof T);
      for(int x=0;x<c;x++)for(int y=0;y<c;y++) T[pc[v^C[x]]][pc[v^C[y]]][pc[C[x]^C[y]]]++;
      if(memcmp(T,T0,sizeof T)){nex++; if(nex<=5){printf("EX mask %08x :",M); for(int b=0;b<c;b++)printf(" %d",C[b]); printf("\n"); fflush(stdout);} break;}}
  }
  printf("DI %lld  notSDI %lld\n",ndi,nex);
}
