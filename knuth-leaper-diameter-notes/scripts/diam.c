#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){int r=atoi(argv[1]),s=atoi(argv[2]);int m=r+s,n=2*s,N=m*n;
int *adj=malloc(sizeof(int)*N*8),*deg=calloc(N,sizeof(int));int dx[8]={r,s,r,s,-r,-s,-r,-s},dy[8]={s,r,-s,-r,s,r,-s,-r};
for(int x=0;x<m;x++)for(int y=0;y<n;y++){int i=x*n+y;for(int k=0;k<8;k++){int X=x+dx[k],Y=y+dy[k];if(X>=0&&X<m&&Y>=0&&Y<n)adj[i*8+deg[i]++]=X*n+Y;}}
int *d=malloc(sizeof(int)*N),*q=malloc(sizeof(int)*N);int best=0,bs=0,bt=0;
for(int src=0;src<N;src++){for(int i=0;i<N;i++)d[i]=-1;d[src]=0;int h=0,t=0;q[t++]=src;
 while(h<t){int u=q[h++];for(int k=0;k<deg[u];k++){int w=adj[u*8+k];if(d[w]<0){d[w]=d[u]+1;q[t++]=w;}}}
 if(t<N){printf("disconnected\n");return 0;}
 int u=q[t-1];if(d[u]>best){best=d[u];bs=src;bt=u;}}
printf("%d %d %d (%d,%d)-(%d,%d)\n",r,s,best,bs/n,bs%n,bt/n,bt%n);}
