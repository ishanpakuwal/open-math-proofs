// brute force: set of k-ranks over sequences of exact period l (set partitions)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int l,k; int s[20]; char seen[20][20]; int hits[2000];
int seqs[400][20]; int ns;
int minper(){ for(int p=1;p<=l;p++) if(l%p==0){int ok=1; for(int i=0;i<l&&ok;i++) if(s[i]!=s[(i+p)%l]) ok=0; if(ok) return p;} return l;}
int stc[5000],str_[5000];
int rank_(){
  memset(seen,0,sizeof seen); ns=0; int sp=0; stc[sp]=1%l; str_[sp]=0; sp++;
  while(sp){ sp--; int c=stc[sp], r=str_[sp]; if(seen[c][r]) continue; seen[c][r]=1;
    int t[20]; for(int n=0;n<l;n++) t[n]=s[(c*n+r)%l];
    int f=0; for(int i=0;i<ns&&!f;i++) if(!memcmp(seqs[i],t,sizeof(int)*l)) f=1;
    if(!f){ memcpy(seqs[ns++],t,sizeof(int)*l);}
    for(int d=0;d<k;d++){ stc[sp]=(c*k)%l; str_[sp]=(r+d*c)%l; sp++; } }
  return ns; }
void rec(int i,int m){ if(i==l){ if(minper()==l) hits[rank_()]=1; return;} for(int v=0;v<=m+1;v++){ s[i]=v; rec(i+1, v>m?v:m);} }
int main(int argc,char**argv){ k=atoi(argv[1]); l=atoi(argv[2]); s[0]=0; rec(1,0); printf("%d %d:",k,l); for(int i=0;i<2000;i++) if(hits[i]) printf(" %d",i); printf("\n"); }
