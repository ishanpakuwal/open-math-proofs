#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,L,r,B,N; int sig[64]; int pw[64][64]; // pw[k][v]=sigma^k(v)
int orb[64][64]; int b[256]; int usedo[4096]; long nodes=0,found=0,maxf; long lim=2000000; unsigned long long rs=88172645463325252ULL; unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;} int abort_=0;
int canon(int u,int v){int best=1<<30; for(int k=0;k<r;k++){int a=pw[k][u],c=pw[k][v]; int x=a<c?a*n+c:c*n+a; if(x<best)best=x;} return best;}
int oid[64][64];
void out(){printf("FOUND:"); for(int k=0;k<r;k++)for(int i=0;i<B;i++)printf(" %d",pw[k][b[i]]); printf("\n"); fflush(stdout);}
int check_full(){ // verify gaps on full sequence
  int s[4096]; for(int k=0;k<r;k++)for(int i=0;i<B;i++)s[k*B+i]=pw[k][b[i]];
  int last[64],first[64]; for(int v=0;v<n;v++)last[v]=-1;
  for(int p=0;p<N;p++){int v=s[p]; if(last[v]>=0&&p-last[v]<L)return 0; if(last[v]<0)first[v]=p; last[v]=p;}
  for(int v=0;v<n;v++) if(first[v]+N-last[v]<L) return 0; return 1;}
void rec(int i){
  nodes++; if(nodes>lim){abort_=1;return;}
  if(i==B){ int o=oid[b[B-1]][sig[b[0]]]; if(b[B-1]==sig[b[0]]||usedo[o])return;
    // cross-block constraints for j-i > B-L
    for(int x=0;x<B;x++)for(int y=x+1;y<B;y++) if(y-x>B-L && b[y]==sig[b[x]]) return;
    if(check_full()){found++; if(found<=3) out(); if(found>=maxf) exit(0);} return;}
  int ord[64]; for(int k=0;k<n;k++)ord[k]=k; for(int k=n-1;k>0;k--){int j=xr()%(k+1);int t=ord[k];ord[k]=ord[j];ord[j]=t;}
  for(int kk=0;kk<n;kk++){ int v=ord[kk]; if(abort_)return;
    if(b[i-1]==v) continue; int o=oid[b[i-1]][v]; if(usedo[o]) continue;
    int ok=1; for(int j=i-1;j>=0&&i-j<L;j--) if(b[j]==v){ok=0;break;} if(!ok)continue;
    // cross: pairs (x,i) with i-x > B-L : b_i != sigma(b_x)
    for(int x=0;x<i;x++) if(i-x>B-L && v==sig[b[x]]){ok=0;break;} if(!ok)continue;
    usedo[o]=1; b[i]=v; rec(i+1); usedo[o]=0;
  }
}
int main(int argc,char**argv){ n=atoi(argv[1]); L=atoi(argv[2]); r=atoi(argv[3]); maxf=argc>5?atol(argv[5]):1; N=n*(n-1)/2; B=N/r;
 // sigma: cycles of length r on first floor(n/r)*r vertices, rest fixed
 int c=n/r; for(int v=0;v<n;v++) sig[v]=v; for(int q=0;q<c;q++) for(int t=0;t<r;t++) sig[q*r+t]=q*r+(t+1)%r;
 for(int v=0;v<n;v++){pw[0][v]=v;} for(int k=1;k<=r;k++)for(int v=0;v<n;v++)pw[k][v]=sig[pw[k-1][v]];
 // orbit ids
 int map[4096]; memset(map,-1,sizeof map); int no=0; for(int u=0;u<n;u++)for(int v=0;v<n;v++) if(u!=v){int cn=canon(u,v); int key=cn; // compress
   int f=-1; for(int z=0;z<no;z++) if(map[z]==key){f=z;break;} if(f<0){map[no]=key;f=no++;} oid[u][v]=f;}
 if(no!=B){printf("orbits %d != B %d\n",no,B);return 0;}
 rs^=atol(argv[4])*2654435761ULL; lim=argc>6?atol(argv[6]):2000000; b[0]=0;
 for(long t=0;;t++){ nodes=0; abort_=0; memset(usedo,0,sizeof usedo); rec(1); if(found) break; if(t%50==0){printf("restart %ld\n",t);fflush(stdout);} } printf("n=%d L=%d r=%d nodes=%ld found=%ld\n",n,L,r,nodes,found);}
