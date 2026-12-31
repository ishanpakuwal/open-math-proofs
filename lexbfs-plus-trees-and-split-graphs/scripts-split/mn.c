#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 32
int n; unsigned adjm[MX];
static void lexplus(const int*sig,int*out){
  int pos[MX]; for(int i=0;i<n;i++)pos[sig[i]]=i;
  unsigned long long lab[MX]={0}; int rem[MX]; for(int i=0;i<n;i++)rem[i]=1;
  for(int s=0;s<n;s++){int b=-1;for(int v=0;v<n;v++)if(rem[v]){ if(b<0||lab[v]>lab[b]||(lab[v]==lab[b]&&pos[v]>pos[b]))b=v;}
    out[s]=b;rem[b]=0;for(int w=0;w<n;w++)if(rem[w]&&(adjm[b]>>w&1))lab[w]|=1ull<<(n-s);}
}
int seqs[400][MX];
static int cyc(const int*s0){
  memcpy(seqs[0],s0,sizeof(int)*n);
  for(int i=1;i<400;i++){lexplus(seqs[i-1],seqs[i]);
    for(int j=i-1;j>=0;j--)if(!memcmp(seqs[j],seqs[i],sizeof(int)*n))return i-j;}
  return -1;
}
unsigned long long rs=88172645463325252ULL; static unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int K,M; unsigned nb[MX]; int alive[MX];
// build graph from alive vertices; return max cycle over tries random starts
int test(int tries,int*bests){
  int map[MX],cnt=0; for(int v=0;v<K+M;v++) if(alive[v]) map[v]=cnt++; n=cnt;
  for(int i=0;i<n;i++)adjm[i]=0;
  for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(i!=j&&alive[i]&&alive[j])adjm[map[i]]|=1u<<map[j];
  for(int t=0;t<M;t++)if(alive[K+t]){int v=map[K+t];for(int j=0;j<K;j++)if(alive[j]&&(nb[t]>>j&1)){adjm[v]|=1u<<map[j];adjm[map[j]]|=1u<<v;}}
  // connected?
  unsigned seen=1,fr=1; while(fr){unsigned nf=0;for(int v=0;v<n;v++)if(fr>>v&1)nf|=adjm[v];nf&=~seen;seen|=nf;fr=nf;} if(seen!=(1u<<n)-1)return 0;
  int best=0,s[MX];
  for(int r=0;r<tries;r++){for(int i=0;i<n;i++)s[i]=i;for(int i=n-1;i>0;i--){int j=rnd()%(i+1);int q=s[i];s[i]=s[j];s[j]=q;}
    int c=cyc(s); if(c>best){best=c; if(bests)memcpy(bests,s,sizeof(int)*n);} if(best>2&&!bests)return best;}
  return best;
}
int main(int argc,char**argv){ K=atoi(argv[1]); M=argc-3; int tries=atoi(argv[2]); for(int t=0;t<M;t++)nb[t]=strtoul(argv[3+t],0,16);
  for(int v=0;v<K+M;v++)alive[v]=1;
  printf("initial max cycle %d\n",test(tries,0));
  int changed=1; while(changed){changed=0;
    for(int v=0;v<K+M;v++)if(alive[v]){alive[v]=0; if(test(tries,0)>2){printf("removed vertex %d\n",v);changed=1;} else alive[v]=1;}
    for(int t=0;t<M;t++)if(alive[K+t])for(int j=0;j<K;j++)if(alive[j]&&(nb[t]>>j&1)){nb[t]^=1u<<j; if(test(tries,0)>2){printf("removed edge %d-%d\n",K+t,j);changed=1;} else nb[t]^=1u<<j;}
  }
  int s[MX]; int c=test(tries*5,s); printf("final n=%d cycle %d\nalive:",n,c); for(int v=0;v<K+M;v++)if(alive[v])printf(" %d",v); printf("\nnb:"); for(int t=0;t<M;t++)if(alive[K+t])printf(" %x",nb[t]); printf("\nstart:"); for(int i=0;i<n;i++)printf(" %d",s[i]); printf("\n");
}
