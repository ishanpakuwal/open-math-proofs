#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 16
int n,k,m; unsigned adjm[MX];
static void lexplus(const int*sig,int*out){
  int pos[MX]; for(int i=0;i<n;i++)pos[sig[i]]=i;
  unsigned lab[MX]={0}; int rem[MX]; for(int i=0;i<n;i++)rem[i]=1;
  for(int s=0;s<n;s++){int b=-1;for(int v=0;v<n;v++)if(rem[v]){ if(b<0||lab[v]>lab[b]||(lab[v]==lab[b]&&pos[v]>pos[b]))b=v;}
    out[s]=b;rem[b]=0;for(int w=0;w<n;w++)if(rem[w]&&(adjm[b]>>w&1))lab[w]|=1u<<(n-s);}
}
int seqs[200][MX];
static void cyc(const int*s0,int*pre,int*cl){
  memcpy(seqs[0],s0,sizeof(int)*n);
  for(int i=1;i<200;i++){lexplus(seqs[i-1],seqs[i]);
    for(int j=0;j<i;j++)if(!memcmp(seqs[j],seqs[i],sizeof(int)*n)){*pre=j;*cl=i-j;return;}}
  *pre=-1;*cl=-1;
}
unsigned long long rs=88172645463325252ULL; static unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int nb[MX]; int bestpre=0,bestc=0; long long runs=0; int exhaust; int tries;
static void test(){
  for(int i=0;i<n;i++)adjm[i]=0;
  for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j)adjm[i]|=1u<<j;
  for(int t=0;t<m;t++){int v=k+t;for(int j=0;j<k;j++)if(nb[t]>>j&1){adjm[v]|=1u<<j;adjm[j]|=1u<<v;}}
  int s[MX];
  if(exhaust){ for(int i=0;i<n;i++)s[i]=i;
    while(1){int p,c;cyc(s,&p,&c);runs++;
      if(c!=2||p>bestpre){ if(p>bestpre)bestpre=p; printf("n=%d k=%d pre=%d cyc=%d nb:",n,k,p,c);for(int t=0;t<m;t++)printf(" %x",nb[t]);printf(" s:");for(int i=0;i<n;i++)printf("%d",s[i]);printf("\n");fflush(stdout);}
      int i=n-2;while(i>=0&&s[i]>s[i+1])i--; if(i<0)break; int j=n-1;while(s[j]<s[i])j--; int t=s[i];s[i]=s[j];s[j]=t; for(int a=i+1,b=n-1;a<b;a++,b--){t=s[a];s[a]=s[b];s[b]=t;}}
  } else for(int r=0;r<tries;r++){ for(int i=0;i<n;i++)s[i]=i; for(int i=n-1;i>0;i--){int j=rnd()%(i+1);int t=s[i];s[i]=s[j];s[j]=t;}
      int p,c;cyc(s,&p,&c);runs++;
      if(c!=2||p>bestpre){ if(p>bestpre)bestpre=p; printf("n=%d k=%d pre=%d cyc=%d nb:",n,k,p,c);for(int t=0;t<m;t++)printf(" %x",nb[t]);printf(" s:");for(int i=0;i<n;i++)printf("%d,",s[i]);printf("\n");fflush(stdout);}}
}
static void gen(int t,int lo){ if(t==m){test();return;} for(int x=lo;x<(1<<k);x++){nb[t]=x;gen(t+1,x);} }
int main2(int argc,char**argv){ int N=atoi(argv[2]); long long G=atoll(argv[3]); tries=atoi(argv[4]); rs^=atoi(argv[5]);
  int bp[MX][MX]={{0}};
  for(long long g=0;g<G;g++){ n=N; k=1+rnd()%(n-1); m=n-k; int mode=rnd()%3;
    for(int t=0;t<m;t++){ unsigned x; do{ if(mode==0){x=rnd()&((1u<<k)-1);} else if(mode==1){int a=rnd()%k,b=rnd()%k; if(a>b){int q=a;a=b;b=q;} x=((1u<<(b+1))-1)^((1u<<a)-1);} else {int a=1+rnd()%k; x=(1u<<a)-1;} }while(!x); nb[t]=x; }
    int old=bestpre; bestpre=bp[k][m]>100?0:bp[k][m]; exhaust=0; test(); if(bestpre>bp[k][m])bp[k][m]=bestpre; bestpre=old>bestpre?old:bestpre; }
  for(int a=1;a<N;a++)printf("k=%d m=%d maxpre=%d\n",a,N-a,bp[a][N-a]); return 0;}
int main(int argc,char**argv){ if(argv[1][0]=='r')return main2(argc,argv); n=atoi(argv[1]); exhaust=atoi(argv[2]); tries=argc>3?atoi(argv[3]):0;
  for(k=1;k<n;k++){m=n-k; gen(0,1);} printf("done n=%d runs=%lld maxpre=%d\n",n,runs,bestpre);}
