#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,m,eu[64],ev[64];
long long count;
int deg[16];
/* check subgraph given by mask: degrees in {0,2,3}, exactly 4 of degree 3, connected, homeomorphic to K4 */
int par[16];int fd(int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;}
int check(unsigned long long mask){
  int d[16]={0};
  for(int i=0;i<m;i++) if(mask>>i&1){d[eu[i]]++;d[ev[i]]++;}
  int c3=0;
  for(int v=0;v<n;v++){ if(d[v]==1||d[v]>3) return 0; if(d[v]==3)c3++;}
  if(c3!=4) return 0;
  /* reduce: follow paths between deg3 vertices; build multigraph on branch vertices */
  int br[16],nb=0,id[16];for(int v=0;v<n;v++){id[v]=-1;if(d[v]==3){id[v]=nb;br[nb++]=v;}}
  int adj[4][4];memset(adj,0,sizeof adj);
  int used[64];memset(used,0,sizeof used);
  int npaths=0;
  for(int b=0;b<4;b++){int s=br[b];
    for(int i=0;i<m;i++) if((mask>>i&1)&&!used[i]&&(eu[i]==s||ev[i]==s)){
      int cur=s, e=i;
      while(1){used[e]=1; int nx=eu[e]==cur?ev[e]:eu[e]; cur=nx; if(d[cur]==3)break;
        int f=-1; for(int j=0;j<m;j++) if((mask>>j&1)&&!used[j]&&(eu[j]==cur||ev[j]==cur)){f=j;break;}
        if(f<0) return 0; e=f;}
      if(cur==s) return 0; adj[b][id[cur]]++; adj[id[cur]][b]++; npaths++;
    }}
  /* any leftover edges (cycles of deg2) -> not connected */
  for(int i=0;i<m;i++) if((mask>>i&1)&&!used[i]) return 0;
  for(int a=0;a<4;a++)for(int b=a+1;b<4;b++) if(adj[a][b]!=1) return 0;
  return 1;
}
void rec(int i,unsigned long long mask,int *d){
  if(i==m){ if(check(mask)) count++; return;}
  /* pruning: degree caps */
  rec(i+1,mask,d);
  if(d[eu[i]]<3&&d[ev[i]]<3){d[eu[i]]++;d[ev[i]]++;rec(i+1,mask|(1ULL<<i),d);d[eu[i]]--;d[ev[i]]--;}
}
int main(){
  char line[256];
  while(fgets(line,256,stdin)){
    /* format: n m u v u v ... */
    char *p=line; n=strtol(p,&p,10); m=strtol(p,&p,10);
    for(int i=0;i<m;i++){eu[i]=strtol(p,&p,10);ev[i]=strtol(p,&p,10);}
    int d[16]={0}; count=0; rec(0,0,d);
    printf("%lld\n",count); fflush(stdout);
  }
}
