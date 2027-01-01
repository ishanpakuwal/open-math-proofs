// distance preservation games on a path: at-least / at-most, jump and swap stability; exhaustive over prefs for k agents
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int L,k,mode,stab; // mode 0 at least, 1 at most; stab 0 jump, 1 swap
int d[6][6]; // 0 = not interested
int pos[6];
int cost(int a,int*p){int c=0;for(int b=0;b<k;b++) if(b!=a&&d[a][b]){int dist=abs(p[a]-p[b]); if(mode==0){if(dist<d[a][b]) c+=d[a][b]-dist;} else {if(dist>d[a][b]) c+=dist-d[a][b];}} return c;}
int stable(int*p){ int occ[16]={0}; for(int a=0;a<k;a++) occ[p[a]]=1;
  if(stab==0){ for(int a=0;a<k;a++){int c=cost(a,p); int o=p[a]; for(int v=0;v<L;v++) if(!occ[v]){p[a]=v; int c2=cost(a,p); p[a]=o; if(c2<c) return 0;}} return 1;}
  for(int a=0;a<k;a++)for(int b=a+1;b<k;b++){int ca=cost(a,p),cb=cost(b,p); int t=p[a];p[a]=p[b];p[b]=t; int ca2=cost(a,p),cb2=cost(b,p); t=p[a];p[a]=p[b];p[b]=t; if(ca2<ca&&cb2<cb) return 0;} return 1;}
int used[16];
int anyStable(int a){ if(a==k) return stable(pos); for(int v=0;v<L;v++) if(!used[v]){used[v]=1;pos[a]=v; if(anyStable(a+1)){used[v]=0;return 1;} used[v]=0;} return 0;}
int main(int argc,char**argv){ L=atoi(argv[1]);k=atoi(argv[2]);mode=atoi(argv[3]);stab=atoi(argv[4]); int D=atoi(argv[5]); // distances 1..D
 int np=k*(k-1); long tot=1; for(int i=0;i<np;i++) tot*=(D+1); long bad=0;
 for(long c=0;c<tot;c++){ long x=c; int idx=0; for(int a=0;a<k;a++)for(int b=0;b<k;b++) if(a!=b){d[a][b]=x%(D+1);x/=(D+1);} 
   if(!anyStable(0)){bad++; if(bad<=3){printf("NOSTABLE:");for(int a=0;a<k;a++)for(int b=0;b<k;b++) if(a!=b&&d[a][b]) printf(" d%d(%d)=%d",a,b,d[a][b]); printf("\n");}}}
 printf("L=%d k=%d mode=%d stab=%d D=%d total %ld bad %ld\n",L,k,mode,stab,D,tot,bad);}
