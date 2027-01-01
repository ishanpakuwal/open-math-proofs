#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int n,D,k,P,Q,adj[64][64],nb[64][16];
uint64_t rs=88172645463325252ULL; static inline uint64_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int gen(){int pts[1024],m=n*D;for(int t=0;t<1000;t++){for(int i=0;i<m;i++)pts[i]=i/D;memset(adj,0,sizeof adj);int ok=1;
 for(int i=m-1;i>0;i--){int j=rnd()%(i+1);int x=pts[i];pts[i]=pts[j];pts[j]=x;}
 for(int i=0;i<m;i+=2){int a=pts[i],b=pts[i+1];if(a==b||adj[a][b]){ok=0;break;}adj[a][b]=adj[b][a]=1;}
 if(ok){for(int v=0;v<n;v++){int c=0;for(int w=0;w<n;w++)if(adj[v][w])nb[v][c++]=w;}return 1;}}return 0;}
void rat(const signed char*p,int v,int t,int*a,int*m){int c[16]={0};for(int j=0;j<D;j++){int q=p[nb[v][j]];if(q>=0)c[q]++;}
 *a=c[t];*m=0;for(int s=0;s<k;s++)if(s!=t&&c[s]>*m)*m=c[s];}
static inline int less(int a1,int m1,int a2,int m2){ if(a1+m1==0)a1=0,m1=1; if(a2+m2==0)a2=0,m2=1; return a1*(a2+m2)<a2*(a1+m1);}
static inline int disc(int a,int m){ if(a+m==0)return 1; return a*Q<P*(a+m);}
int main(int argc,char**argv){n=atoi(argv[1]);D=atoi(argv[2]);k=atoi(argv[3]);P=atoi(argv[4]);Q=atoi(argv[5]);long G=atol(argv[6]);
 long neg=0,zero=0,pos=0;signed char p[64];
 for(long g=0;g<G;g++){if(!gen())continue;for(int it=0;it<100;it++){for(int i=0;i<n;i++)p[i]=rnd()%k;
  for(int x=0;x<n;x++){int t=p[x];int a,m;rat(p,x,t,&a,&m);if(!disc(a,m))continue;
   for(int y=x+1;y<n;y++){int r=p[y];if(r==t)continue;int b,mb;rat(p,y,r,&b,&mb);if(!disc(b,mb))continue;
    p[x]=r;p[y]=t;int a2,m2,b2,mb2;rat(p,y,t,&a2,&m2);rat(p,x,r,&b2,&mb2);p[x]=t;p[y]=r;
    if(less(a,m,a2,m2)&&less(b,mb,b2,mb2)){int d=a2-a+b2-b;if(d<0)neg++;else if(d==0)zero++;else pos++;}}}}}
 printf("D=%d k=%d tau=%d/%d  dM<0:%ld =0:%ld >0:%ld\n",D,k,P,Q,neg,zero,pos);}
