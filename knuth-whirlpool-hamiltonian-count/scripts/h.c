#include <stdio.h>
#include <stdlib.h>
int m,n,N,lab[16][16];long long cnt;
int vort(int i,int j){int a=lab[i][j],b=lab[i][j+1],c=lab[i+1][j+1],d=lab[i+1][j];
 /* cyclic a b c d: vortex if increasing around cycle from its min: clockwise or ccw */
 int v[4]={a,b,c,d};int k=0;for(int t=1;t<4;t++)if(v[t]<v[k])k=t;
 int x0=v[k],x1=v[(k+1)%4],x2=v[(k+2)%4],x3=v[(k+3)%4];
 if(x0<x1&&x1<x2&&x2<x3)return 1; if(x0<x3&&x3<x2&&x2<x1)return 1; return 0;}
int ok(int i,int j){ /* check any complete 2x2 containing (i,j) */
 for(int di=-1;di<=0;di++)for(int dj=-1;dj<=0;dj++){int a=i+di,b=j+dj;if(a<0||b<0||a+1>=m||b+1>=n)continue;
  if(lab[a][b]&&lab[a][b+1]&&lab[a+1][b]&&lab[a+1][b+1]&&!vort(a,b))return 0;}
 return 1;}
void go(int i,int j,int k){lab[i][j]=k;if(!ok(i,j)){lab[i][j]=0;return;}
 if(k==N){cnt++;lab[i][j]=0;return;}
 int di[4]={1,-1,0,0},dj[4]={0,0,1,-1};
 for(int t=0;t<4;t++){int a=i+di[t],b=j+dj[t];if(a>=0&&b>=0&&a<m&&b<n&&!lab[a][b])go(a,b,k+1);}
 lab[i][j]=0;}
int main(int c,char**v){m=atoi(v[1]);n=atoi(v[2]);N=m*n;for(int i=0;i<m;i++)for(int j=0;j<n;j++)go(i,j,1);printf("%d %d %lld\n",m,n,cnt);}
