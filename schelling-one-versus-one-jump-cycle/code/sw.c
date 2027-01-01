// random improving-swap walks (1-1 model), tau=P/Q; detect cycles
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
void rat(const signed char*p,int v,int t,int*a,int*m){int c[8]={0};for(int j=0;j<D;j++){int q=p[nb[v][j]];if(q>=0)c[q]++;}
 *a=c[t];*m=0;for(int s=0;s<k;s++)if(s!=t&&c[s]>*m)*m=c[s];}
// ratio a/(a+m) (0 if a+m=0) ; less(a1,m1,a2,m2): r1<r2
static inline int less(int a1,int m1,int a2,int m2){ if(a1+m1==0)a1=0,m1=1; if(a2+m2==0)a2=0,m2=1; return a1*(a2+m2)<a2*(a1+m1);}
static inline int disc(int a,int m){ if(a+m==0)return 1; return a*Q<P*(a+m);}
int moves(signed char*p,int*mx,int*my){int c=0;
 for(int x=0;x<n;x++){int t=p[x];if(t<0)continue;int a,m;rat(p,x,t,&a,&m);if(!disc(a,m))continue;
  for(int y=x+1;y<n;y++){int r=p[y];if(r<0||r==t)continue;int b,mb;rat(p,y,r,&b,&mb);if(!disc(b,mb))continue;
   p[x]=r;p[y]=t;int a2,m2,b2,mb2;rat(p,y,t,&a2,&m2);rat(p,x,r,&b2,&mb2);p[x]=t;p[y]=r;
   if(less(a,m,a2,m2)&&less(b,mb,b2,mb2)){mx[c]=x;my[c]=y;c++;}}}
 return c;}
int main(int argc,char**argv){n=atoi(argv[1]);D=atoi(argv[2]);k=atoi(argv[3]);int E=atoi(argv[4]);P=atoi(argv[5]);Q=atoi(argv[6]);long G=atol(argv[7]);rs+=atoi(argv[8]);
 static signed char hist[20000][64];signed char p[64];int mx[8192],my[8192];long mxl=0;
 for(long g=0;g<G;g++){if(!gen())continue;
  for(int st=0;st<50;st++){for(int i=0;i<n;i++)p[i]=(i<E)?-1:(int)(rnd()%k);
   for(int i=n-1;i>0;i--){int j=rnd()%(i+1);signed char x=p[i];p[i]=p[j];p[j]=x;}
   int L=0;while(L<20000){memcpy(hist[L++],p,n);int c=moves(p,mx,my);if(!c)break;int i=rnd()%c;signed char tt=p[mx[i]];p[mx[i]]=p[my[i]];p[my[i]]=tt;
    for(int h=L-1;h>=0&&h>L-400;h--)if(!memcmp(hist[h],p,n)){printf("CYCLE n=%d D=%d k=%d tau=%d/%d len=%d\n",n,D,k,P,Q,L-h);
      for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(adj[a][b])printf("%d-%d ",a,b);printf("\n");for(int a=0;a<n;a++)printf("%d ",hist[h][a]);printf("\n");return 0;}}
   if(L>mxl)mxl=L;}}
 printf("none n=%d D=%d k=%d E=%d tau=%d/%d maxlen=%ld\n",n,D,k,E,P,Q,mxl);}
