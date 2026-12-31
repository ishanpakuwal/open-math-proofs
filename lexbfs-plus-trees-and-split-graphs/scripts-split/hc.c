#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 32
int n,k,m; unsigned adjm[MX];
static void lexplus(const int*sig,int*out){
  int pos[MX]; for(int i=0;i<n;i++)pos[sig[i]]=i;
  unsigned long long lab[MX]={0}; int rem[MX]; for(int i=0;i<n;i++)rem[i]=1;
  for(int s=0;s<n;s++){int b=-1;for(int v=0;v<n;v++)if(rem[v]){ if(b<0||lab[v]>lab[b]||(lab[v]==lab[b]&&pos[v]>pos[b]))b=v;}
    out[s]=b;rem[b]=0;for(int w=0;w<n;w++)if(rem[w]&&(adjm[b]>>w&1))lab[w]|=1ull<<(n-s);}
}
int seqs[400][MX];
static int cyc(const int*s0,int*cl){
  memcpy(seqs[0],s0,sizeof(int)*n);
  for(int i=1;i<400;i++){lexplus(seqs[i-1],seqs[i]);
    for(int j=i-1;j>=0&&j>=i-60;j--)if(!memcmp(seqs[j],seqs[i],sizeof(int)*n)){*cl=i-j;return j;}}
  *cl=-1;return 999;
}
unsigned long long rs=88172645463325252ULL; static unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
unsigned nb[MX]; int s[MX];
static void build(){ for(int i=0;i<n;i++)adjm[i]=0;
  for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j)adjm[i]|=1u<<j;
  for(int t=0;t<m;t++){int v=k+t;for(int j=0;j<k;j++)if(nb[t]>>j&1){adjm[v]|=1u<<j;adjm[j]|=1u<<v;}}}
int main(int argc,char**argv){ k=atoi(argv[1]); m=atoi(argv[2]); n=k+m; int iters=atoi(argv[3]); rs^=atoi(argv[4])*7919;
  for(int t=0;t<m;t++){do nb[t]=rnd()&((1u<<k)-1); while(!nb[t]);}
  for(int i=0;i<n;i++)s[i]=i; for(int i=n-1;i>0;i--){int j=rnd()%(i+1);int q=s[i];s[i]=s[j];s[j]=q;}
  build(); int c; int cur=cyc(s,&c); int best=cur;
  for(int it=0;it<iters;it++){ unsigned onb[MX]; int os[MX]; memcpy(onb,nb,sizeof nb); memcpy(os,s,sizeof s);
    int r=rnd()%3;
    if(r==0){int t=rnd()%m; unsigned x=nb[t]^(1u<<(rnd()%k)); if(!x)continue; nb[t]=x;}
    else {int i=rnd()%n,j=rnd()%n;int q=s[i];s[i]=s[j];s[j]=q;}
    build(); int cc; int p=cyc(s,&cc);
    if(cc!=2){printf("CYCLE %d pre %d\n",cc,p); for(int t=0;t<m;t++)printf("%x ",nb[t]); printf("\n"); for(int i=0;i<n;i++)printf("%d,",s[i]); printf("\n"); return 0;}
    if(p>=cur){cur=p; if(p>best){best=p;}} else {memcpy(nb,onb,sizeof nb);memcpy(s,os,sizeof s);}
  }
  build(); printf("k=%d m=%d best pre=%d nb:",k,m,best); for(int t=0;t<m;t++)printf(" %x",nb[t]); printf(" s:"); for(int i=0;i<n;i++)printf("%d,",s[i]); printf("\n");
}
