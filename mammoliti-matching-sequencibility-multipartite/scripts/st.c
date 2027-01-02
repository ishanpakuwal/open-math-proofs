// K_s(n), n even: vertices Z_d (d=(s-1)n, parts = residues mod s-1) + fixed part {inf_0..inf_{n-1}}.
// F_0 = starter: inf_a - x_a (a<n) + one edge per difference delta in 1..d/2-1, delta%(s-1)!=0. Sequence F_0, F_0+1, ..., F_0+(d-1) (cyclic).
// Need every m=N/2-1 consecutive edges a matching. DFS over ordered F_0.
#include <stdio.h>
#include <stdlib.h>
int s,n,d,N,m,k; int eu[200],ev[200]; int usedv[400],usedd[400],usedinf[100]; int dl[200],nd; long nodes=0,LIM;
static inline int sh(int v,int t){ if(v>=d) return v; int r=(v+t)%d; return r<0?r+d:r;}
int meet(int i,int t,int j){ // edge i shifted by t vs edge j
  int a=sh(eu[i],t),b=sh(ev[i],t); return a==eu[j]||a==ev[j]||b==eu[j]||b==ev[j];}
int okpos(int i){ // check edge at position i of block against earlier positions, across shifts
  for(int j=0;j<=i;j++) for(int t=-(m/k+2);t<=m/k+2;t++){
     int dist=t*k+i-j; if(dist<0)dist=-dist; if(dist==0||dist>=m) continue;
     if(meet(i,t,j)) return 0;}
  return 1;}
int dfs(int i){
  if(i==k) return 1; if(++nodes>LIM) return -1;
  // options: inf edge or difference edge
  for(int a=0;a<n;a++) if(!usedinf[a]){ for(int x=0;x<d;x++) if(!usedv[x]){
      eu[i]=d+a; ev[i]=x; if(okpos(i)){usedinf[a]=1;usedv[x]=1; int r=dfs(i+1); if(r) return r; usedinf[a]=0;usedv[x]=0;}}
      break; } // inf's are symmetric: use lowest unused
  for(int q=0;q<nd;q++) if(!usedd[q]) for(int x=0;x<d;x++){ int y=(x+dl[q])%d; if(usedv[x]||usedv[y]) continue;
      if(i==0&&x!=0) continue;
      eu[i]=x; ev[i]=y; if(okpos(i)){usedd[q]=1;usedv[x]=usedv[y]=1; int r=dfs(i+1); if(r) return r; usedd[q]=0;usedv[x]=usedv[y]=0;}}
  return 0;}
int main(int c,char**a){ s=atoi(a[1]); n=atoi(a[2]); LIM=c>3?atol(a[3]):100000000L; d=(s-1)*n; N=s*n; k=N/2; m=k-1; nd=0;
  for(int t=1;t<d/2;t++) if(t%(s-1)) dl[nd++]=t;
  int r=dfs(0); printf("s=%d n=%d N=%d m=%d -> %d nodes=%ld\n",s,n,N,m,r,nodes);
  if(r==1){ for(int i=0;i<k;i++){ if(eu[i]>=d) printf("(inf%d,%d) ",eu[i]-d,ev[i]); else printf("(%d,%d) ",eu[i],ev[i]);} printf("\n");}}
