// tolerance Schelling jump games, lambda=3 balanced (s each), graphs from stdin (graph6); tolerance t=[1,a1/D,a2/D]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,adj[24][24],st[24],L,cnt[6],D,A[6];
static void util(int v,int t,long*num,long*den){long x=0,y=0;for(int w=0;w<n;w++)if(adj[v][w]&&st[w]){y++;int d=abs(st[w]-t);x+=A[d];}*num=x;*den=y*D;}
static int better(long n1,long d1,long n2,long d2){if(d2==0)return 0;if(d1==0)return n2>0;return n2*d1>n1*d2;}
int isNE(){for(int u=0;u<n;u++)if(st[u]){int t=st[u];long a,b;util(u,t,&a,&b);st[u]=0;for(int w=0;w<n;w++)if(!st[w]&&w!=u){long c,d;util(w,t,&c,&d);if(better(a,b,c,d)){st[u]=t;return 0;}}st[u]=t;}return 1;}
int rec(int v){if(v==n)return isNE();for(int t=0;t<=L;t++){if(!cnt[t])continue;cnt[t]--;st[v]=t;if(rec(v+1)){cnt[t]++;return 1;}cnt[t]++;}return 0;}
int main(int argc,char**argv){L=atoi(argv[1]);D=atoi(argv[2]);A[0]=D;for(int d=1;d<L;d++)A[d]=atoi(argv[2+d]);int s=atoi(argv[2+L]);
 char l[256];long g=0,bad=0;
 while(fgets(l,256,stdin)){n=l[0]-63;memset(adj,0,sizeof adj);char*p=l+1;int bit=6,val=*p-63;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){if(bit==0){p++;val=*p-63;bit=6;}bit--;if((val>>bit)&1)adj[i][j]=adj[j][i]=1;}
  g++; if(L*s>=n)continue; cnt[0]=n-L*s;for(int t=1;t<=L;t++)cnt[t]=s;
  if(!rec(0)){bad++;printf("NONE %s",l);fflush(stdout);} }
 fprintf(stderr,"graphs %ld bad %ld\n",g,bad);}
