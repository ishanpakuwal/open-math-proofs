// swap Schelling, 2 types, threshold tau=P/Q; reads graph6; reports (graph, r) with no swap equilibrium
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n, adj[32]; int deg[32];
int NT; long TP[1024], TQ[1024];
static int g6(char*s){int i,j,k=0,b; n=s[0]-63; memset(adj,0,sizeof adj); int bit=0; char*p=s+1;
 for(j=1;j<n;j++)for(i=0;i<j;i++){ int byte=bit/6, off=5-bit%6; if((p[byte]-63)>>off&1){adj[i]|=1<<j;adj[j]|=1<<i;} bit++;}
 for(i=0;i<n;i++)deg[i]=__builtin_popcount(adj[i]); return 0;}
// capped value compare: value = min(P/Q, s/d). return sign(v1-v2)
static int cmpv(long P,long Q,long s1,long d1,long s2,long d2){
 // v = min(P/Q, s/d) represent as num/den
 long n1,e1,n2,e2; if(s1*Q>=P*d1){n1=P;e1=Q;}else{n1=s1;e1=d1;}
 if(s2*Q>=P*d2){n2=P;e2=Q;}else{n2=s2;e2=d2;}
 long a=n1*e2,b=n2*e1; return (a>b)-(a<b);}
int main(int argc,char**argv){
 // taus as args P/Q
 NT=argc-1; for(int t=0;t<NT;t++) sscanf(argv[t+1],"%ld/%ld",&TP[t],&TQ[t]);
 char line[256];
 while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; g6(line);
  int full=(1<<n)-1;
  for(int r=1;r<=n/2;r++){
   int has[1024]; memset(has,0,sizeof has); int remaining=NT;
   for(int m=0;m<=full && remaining;m++){ if(__builtin_popcount(m)!=r) continue;
    // m = red set
    int same[32]; for(int v=0;v<n;v++){ int red=(m>>v)&1; same[v]=__builtin_popcount(adj[v]&(red?m:(full&~m))); }
    for(int t=0;t<NT;t++){ if(has[t]) continue; long P=TP[t],Q=TQ[t]; int ok=1;
     for(int u=0;u<n&&ok;u++){ if(!((m>>u)&1)) continue; // red at u
      for(int v=0;v<n;v++){ if((m>>v)&1) continue; // blue at v
       int uv=(adj[u]>>v)&1;
       // red moves to v: reds among N(v) minus u
       int sr = __builtin_popcount(adj[v]&m) - uv; // u was red, now blue
       // blue moves to u: blues among N(u) minus v
       int sb = __builtin_popcount(adj[u]&(full&~m)) - uv;
       if(cmpv(P,Q,sr,deg[v],same[u],deg[u])>0 && cmpv(P,Q,sb,deg[u],same[v],deg[v])>0){ok=0;break;}
      }}
     if(ok){has[t]=1;remaining--;}
    }
   }
   if(remaining){ printf("%s r=%d noeq:",line,r); for(int t=0;t<NT;t++) if(!has[t]) printf(" %ld/%ld",TP[t],TQ[t]); printf("\n"); fflush(stdout);}
  }
 }
}
