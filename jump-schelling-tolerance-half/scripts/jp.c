// jump Schelling (Chauhan), 2 types, threshold tau=P/Q, fraction over occupied neighbours; isolated -> 0
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n, adj[32];
long TP[256],TQ[256]; int NT;
static void g6(char*s){n=s[0]-63; memset(adj,0,sizeof adj); int bit=0; char*p=s+1;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=bit/6, off=5-bit%6; if((p[byte]-63)>>off&1){adj[i]|=1<<j;adj[j]|=1<<i;} bit++;}}
static int cmpv(long P,long Q,long s1,long d1,long s2,long d2){
 long n1,e1,n2,e2; if(d1==0){n1=0;e1=1;} else if(s1*Q>=P*d1){n1=P;e1=Q;}else{n1=s1;e1=d1;}
 if(d2==0){n2=0;e2=1;} else if(s2*Q>=P*d2){n2=P;e2=Q;}else{n2=s2;e2=d2;}
 long a=n1*e2,b=n2*e1; return (a>b)-(a<b);}
int main(int argc,char**argv){
 NT=argc-1; for(int t=0;t<NT;t++) sscanf(argv[t+1],"%ld/%ld",&TP[t],&TQ[t]);
 char line[256];
 while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; g6(line); int full=(1<<n)-1;
  for(int R=1;R<n;R++) for(int B=1;B<=R && R+B<n;B++){
   int has[256]; memset(has,0,sizeof has); int rem=NT;
   for(int occ=0;occ<=full&&rem;occ++){ if(__builtin_popcount(occ)!=R+B) continue;
    // enumerate red subsets of occ
    for(int red=occ;;red=(red-1)&occ){
     if(__builtin_popcount(red)==R){ int blue=occ&~red;
      for(int t=0;t<NT;t++){ if(has[t]) continue; int ok=1;
       for(int u=0;u<n&&ok;u++){ if(!((occ>>u)&1)) continue; int me=(red>>u)&1?red:blue;
        int s=__builtin_popcount(adj[u]&me), d=__builtin_popcount(adj[u]&occ);
        for(int w=0;w<n;w++){ if((occ>>w)&1) continue;
         int occ2=occ&~(1<<u); int me2=me&~(1<<u);
         int s2=__builtin_popcount(adj[w]&me2), d2=__builtin_popcount(adj[w]&occ2);
         if(cmpv(TP[t],TQ[t],s2,d2,s,d)>0){ok=0;break;} }}
       if(ok){has[t]=1;rem--;}
      }}
     if(red==0||!rem) break; }
   }
   if(rem){ printf("%s R=%d B=%d noeq:",line,R,B); for(int t=0;t<NT;t++) if(!has[t]) printf(" %ld/%ld",TP[t],TQ[t]); printf("\n"); fflush(stdout);}
  }
 }
}
