// restricted-jump cycle search on regular graphs. usage: geng ... | ./g D c0,c1,...   (empties = n - sum)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int n,D,k,cnt[8],adj[32][32],nb[32][16];
typedef uint64_t u64;
#define HS (1<<24)
u64 *hk; unsigned char *hc;
static inline u64 enc(const signed char*p){u64 e=0;for(int i=0;i<n;i++)e=e*8+(p[i]+1);return e+1;}
static inline void dec(u64 e,signed char*p){e--;for(int i=n-1;i>=0;i--){p[i]=(e&7)-1;e>>=3;}}
long look(u64 e){u64 h=(e*0x9E3779B97F4A7C15ULL)>>40;while(hk[h]&&hk[h]!=e)h=(h+1)&(HS-1);return h;}
int moves(const signed char*p,int*mu,int*mw){int m=0;
 for(int u=0;u<n;u++){int t=p[u];if(t<0)continue;int own=0,emp=0,ty=-2,mono=1;
  for(int j=0;j<D;j++){int q=p[nb[u][j]];if(q<0)emp=1;else if(q==t)own++;else{if(ty==-2)ty=q;else if(ty!=q)mono=0;}}
  if(emp||own!=1||!mono)continue;
  for(int w=0;w<n;w++){if(p[w]>=0||adj[u][w])continue;int o2=0,e2=0,ty2=-2,two=0;
   for(int j=0;j<D;j++){int q=p[nb[w][j]];if(q<0)e2=1;else if(q==t)o2++;else{if(ty2==-2)ty2=q;else if(ty2!=q)two=1;}}
   if(e2||o2!=1||!two)continue; mu[m]=u;mw[m]=w;m++;}}
 return m;}
// iterative DFS
#define MAXS 2000000
u64 stk[MAXS];int sidx[MAXS];
int found;
void dfs(u64 s0){ long h=look(s0); if(hc[h])return; int sp=0; stk[0]=s0; sidx[0]=0; hk[h]=s0; hc[h]=1;
 signed char p[32]; int mu[1024],mw[1024];
 while(sp>=0){ dec(stk[sp],p); int m=moves(p,mu,mw);
  if(sidx[sp]>=m){ hc[look(stk[sp])]=2; sp--; continue;}
  int i=sidx[sp]++; p[mw[i]]=p[mu[i]]; p[mu[i]]=-1; u64 e=enc(p); long h2=look(e);
  if(!hk[h2]){hk[h2]=e;hc[h2]=1;sp++;stk[sp]=e;sidx[sp]=0;}
  else if(hc[h2]==1){found=1;printf("CYCLE depth %d\n",sp);return;} }
}
signed char cur[32];
int rec(int i){ if(found)return 1; if(i==n){ // placement done
   int mu[1024],mw[1024]; if(moves(cur,mu,mw)) dfs(enc(cur)); return found;}
 for(int t=-1;t<k;t++){int need=(t<0)?1:0; if(t>=0&&cnt[t]==0)continue; if(t<0){ // empties counted in cnt[7]
     if(cnt[7]==0)continue; cnt[7]--;cur[i]=-1;rec(i+1);cnt[7]++;}
   else{cnt[t]--;cur[i]=t;rec(i+1);cnt[t]++;} if(found)return 1;}
 return 0;}
int main(int argc,char**argv){D=atoi(argv[1]);char*s=argv[2];k=0;int tot=0;
 while(*s){cnt[k]=atoi(s);tot+=cnt[k++];while(*s&&*s!=',')s++;if(*s)s++;}
 hk=calloc(HS,8);hc=calloc(HS,1);char line[256];long g=0;
 while(fgets(line,256,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj);int bit=0;char*q=line+1;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){int x=(q[bit/6]-63)>>(5-bit%6)&1;bit++;if(x)adj[i][j]=adj[j][i]=1;}
  for(int v=0;v<n;v++){int c=0;for(int w=0;w<n;w++)if(adj[v][w])nb[v][c++]=w;}
  cnt[7]=n-tot; if(cnt[7]<1)continue; memset(hk,0,(size_t)HS*8);memset(hc,0,HS);found=0;
  rec(0); g++; if(found){printf("graph %s",line);fflush(stdout);return 0;}}
 printf("none (%ld graphs)\n",g);}
