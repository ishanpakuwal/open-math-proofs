// random restricted walks on random D-regular graphs (pairing model, reject multi/loops)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int n,D,k,cnt[8],adj[64][64],nb[64][16];
uint64_t rs=88172645463325252ULL; static inline uint64_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int gen(){int pts[1024],m=n*D;for(int t=0;t<100;t++){for(int i=0;i<m;i++)pts[i]=i/D;memset(adj,0,sizeof adj);int ok=1;
 for(int i=m-1;i>0;i--){int j=rnd()%(i+1);int x=pts[i];pts[i]=pts[j];pts[j]=x;}
 for(int i=0;i<m;i+=2){int a=pts[i],b=pts[i+1];if(a==b||adj[a][b]){ok=0;break;}adj[a][b]=adj[b][a]=1;}
 if(ok){for(int v=0;v<n;v++){int c=0;for(int w=0;w<n;w++)if(adj[v][w])nb[v][c++]=w;}return 1;}}return 0;}
int moves(const signed char*p,int*mu,int*mw){int m=0;
 for(int u=0;u<n;u++){int t=p[u];if(t<0)continue;int own=0,emp=0,ty=-2,mono=1;
  for(int j=0;j<D;j++){int q=p[nb[u][j]];if(q<0)emp=1;else if(q==t)own++;else{if(ty==-2)ty=q;else if(ty!=q)mono=0;}}
  if(emp||own!=1||!mono)continue;
  for(int w=0;w<n;w++){if(p[w]>=0||adj[u][w])continue;int o2=0,e2=0,ty2=-2,two=0;
   for(int j=0;j<D;j++){int q=p[nb[w][j]];if(q<0)e2=1;else if(q==t)o2++;else{if(ty2==-2)ty2=q;else if(ty2!=q)two=1;}}
   if(e2||o2!=1||!two)continue; mu[m]=u;mw[m]=w;m++;}}
 return m;}
int main(int argc,char**argv){n=atoi(argv[1]);D=atoi(argv[2]);k=atoi(argv[3]);int E=atoi(argv[4]);long G=atol(argv[5]);rs+=atoi(argv[6]);
 long mx=0,tot=0; signed char p[64],hist[4096][64];int mu[4096],mw[4096];
 for(long g=0;g<G;g++){if(!gen())continue;
  for(int st=0;st<200;st++){ for(int i=0;i<n;i++)p[i]=(i<E)?-1:(int)(rnd()%k);
   for(int i=n-1;i>0;i--){int j=rnd()%(i+1);signed char x=p[i];p[i]=p[j];p[j]=x;}
   int L=0; while(L<4000){memcpy(hist[L++],p,n);int m=moves(p,mu,mw);if(!m)break;int i=rnd()%m;p[mw[i]]=p[mu[i]];p[mu[i]]=-1;
     for(int h=0;h<L;h++)if(!memcmp(hist[h],p,n)){printf("CYCLE n=%d D=%d len=%d\n",n,D,L-h);
       for(int a=0;a<n;a++){for(int b=a+1;b<n;b++)if(adj[a][b])printf("%d-%d ",a,b);}printf("\n");for(int a=0;a<n;a++)printf("%d ",hist[h][a]);printf("\n");return 0;}}
   tot+=L-1; if(L-1>mx)mx=L-1;}}
 printf("none n=%d D=%d k=%d E=%d maxlen=%ld totmoves=%ld\n",n,D,k,E,mx,tot);}
