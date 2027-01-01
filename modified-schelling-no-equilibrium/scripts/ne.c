// diversity-seeking jump game: search for (graph, r, b) with no NE. all agents strategic, k=2 (or 3 with -DK3)
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
int n,adj[16][16]; int st[16];
// utility of agent of type t at v given state s (v itself excluded): frac of occupied nbrs of other type
static void util(int v,int t,int*num,int*den){int a=0,o=0;for(int w=0;w<n;w++)if(adj[v][w]&&st[w]){o++;if(st[w]==t)a++;}*num=a;*den=o+1;}
static int better(int n1,int d1,int n2,int d2){ // n2/d2 > n1/d1, with x/0=0
 return n2*d1>n1*d2;}
int isNE(){for(int u=0;u<n;u++)if(st[u]){int t=st[u];int a,b;util(u,t,&a,&b);st[u]=0;
   for(int w=0;w<n;w++)if(!st[w]&&w!=u){int c,d;util(w,t,&c,&d);if(better(a,b,c,d)){st[u]=t;return 0;}}
   st[u]=t;}return 1;}
int K; int cnt[4]; int found;
int rec(int v){ if(v==n){ for(int t=1;t<=K;t++)if(cnt[t])return 0; return isNE(); }
 for(int t=0;t<=K;t++){ if(cnt[t]==0)continue; cnt[t]--; st[v]=t; if(rec(v+1)){cnt[t]++;return 1;} cnt[t]++; }
 return 0;}
int main(int argc,char**argv){K=atoi(argv[1]); char l[256]; long g=0,bad=0;
 while(fgets(l,256,stdin)){n=l[0]-63;memset(adj,0,sizeof adj);char*p=l+1;int bit=6,val=*p-63;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){if(bit==0){p++;val=*p-63;bit=6;}bit--;if((val>>bit)&1)adj[i][j]=adj[j][i]=1;}
  g++;
  // counts: K=2: r>=b>=1, r+b<=n-1 ; K=3: c1>=c2>=c3>=1
  if(K==2){ for(int r=1;r<n;r++)for(int b=1;b<=r&&r+b<n;b++){cnt[0]=n-r-b;cnt[1]=r;cnt[2]=b; if(!rec(0)){bad++;printf("NONE r=%d b=%d %s",r,b,l);fflush(stdout);} } }
  else { for(int a=1;a<n;a++)for(int b=1;b<=a;b++)for(int c=1;c<=b&&a+b+c<n;c++){cnt[0]=n-a-b-c;cnt[1]=a;cnt[2]=b;cnt[3]=c; if(!rec(0)){bad++;printf("NONE %d %d %d %s",a,b,c,l);fflush(stdout);} } }
 } fprintf(stderr,"K=%d graphs %ld bad %ld\n",K,g,bad);}
