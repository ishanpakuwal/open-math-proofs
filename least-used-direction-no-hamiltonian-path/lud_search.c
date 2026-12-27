#include <stdio.h>
#include <stdlib.h>
int d,N; int vis[1<<10]; int path[1<<10]; int out[1<<10]; int cnt[16]; long long sols=0; long long nodes=0;
int printmax=5;
void rec(int len,int used){
  nodes++;
  int v=path[len-1];
  if(len==N){ sols++; if(sols<=printmax){ for(int i=0;i+1<N;i++){int x=path[i]^path[i+1]; printf("%d",__builtin_ctz(x));} printf("\n");} return;}
  int m=1<<30;
  for(int i=0;i<d;i++) if(!vis[v^(1<<i)] && cnt[i]<m) m=cnt[i];
  if(m==1<<30) return;
  for(int i=0;i<d;i++){
    int w=v^(1<<i);
    if(vis[w]||cnt[i]!=m) continue;
    if(i>used && i!=used+1) continue;
    // outmap of w
    int s=0; for(int j=0;j<d;j++) if(!vis[w^(1<<j)] && j!=i) s|=1<<j;
    // check SW against all visited u: exists j in u^w with (out[u]^s) bit j set
    int ok=1;
    for(int k=0;k<len;k++){int u=path[k]; {int D=u^w; if((out[u]&D)==D && (s&D)==D){ok=0;break;}}}
    // note: out[u] for earlier u assumed final: but u's outmap bit toward w is 1 (w later) - consistent.
    if(!ok) continue;
    vis[w]=1; path[len]=w; out[w]=s; cnt[i]++;
    rec(len+1, i>used?i:used);
    vis[w]=0; cnt[i]--;
  }
}
int main(int argc,char**argv){
  d=atoi(argv[1]); N=1<<d; if(argc>2) printmax=atoi(argv[2]);
  vis[0]=1; path[0]=0; out[0]=N-1;
  rec(1,-1);
  printf("d=%d sols=%lld nodes=%lld\n",d,sols,nodes);
}
