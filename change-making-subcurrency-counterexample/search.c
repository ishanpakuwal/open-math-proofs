#include <stdio.h>
#include <stdlib.h>
int B,K; int inA[5000]; long cnt=0,bad=0,leaves=0;
int t[16];
static int opt[20000];
int orderly(int *a,int m){
  int lim = a[m-1]+a[m-2];
  opt[0]=0;
  for(int c=1;c<lim;c++){
    int best=1<<30; for(int i=0;i<m;i++) if(a[i]<=c && opt[c-a[i]]+1<best) best=opt[c-a[i]]+1;
    opt[c]=best;
    int g=0,r=c; for(int i=m-1;i>=0;i--){ g+=r/a[i]; r%=a[i]; }
    if(g!=best) return 0;
  }
  return 1;
}
int sub4(int a1,int a2,int c){int s[4]={1,a1,a2,c};return orderly(s,4);}
void rec(int lvl,int k){
  if(lvl>k){
    leaves++;
    // quick filter: need some l>=4 with sub not orderly
    int any=0;
    for(int l=4;l<=k;l++) if(!sub4(t[1],t[2],t[l])) {any=l;break;}
    if(!any) return;
    if(orderly(t,k+1)){ bad++; if(bad<30){printf("CEX:");for(int i=0;i<=k;i++)printf(" %d",t[i]);printf(" l=%d\n",any);fflush(stdout);} }
    return;
  }
  for(int v=t[lvl-1]+1; v<=B-(k-lvl); v++){
    int ok=1; for(int i=0;i<lvl;i++) if(!inA[v-t[i]]){ok=0;break;}
    if(!ok) continue;
    if(lvl==2){ int s[3]={1,t[1],v}; if(!orderly(s,3)) continue; }
    t[lvl]=v; rec(lvl+1,k);
  }
}
int main(int argc,char**argv){
  B=atoi(argv[1]); K=atoi(argv[2]); int a1lo=argc>3?atoi(argv[3]):2, a1hi=argc>4?atoi(argv[4]):B;
  t[0]=1;
  for(int a1=a1lo;a1<=a1hi&&a1<B;a1++){
    for(int x=0;x<5000;x++) inA[x]=0;
    inA[0]=1; for(int m=1;m*a1-m<5000;m++) for(int l=0;l<=m;l++) if(m*a1-l<5000) inA[m*a1-l]=1;
    t[1]=a1;
    for(int k=4;k<=K;k++) rec(2,k);
  }
  printf("B=%d K=%d leaves %ld bad %ld\n",B,K,leaves,bad);
}
