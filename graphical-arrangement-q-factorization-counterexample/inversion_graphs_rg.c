#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n; int adj[16];
long long F[1<<10][40];
int main(int argc,char**argv){n=atoi(argv[1]);int p[10];for(int i=0;i<n;i++)p[i]=i;
 // iterate permutations lexicographically
 while(1){
  for(int i=0;i<n;i++)adj[i]=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(p[i]>p[j]){adj[i]|=1<<j;adj[j]|=1<<i;}
  int N=1<<n; memset(F,0,sizeof(F)); F[0][0]=1;
  for(int V=1;V<N;V++){
    for(int S=V;S;S=(S-1)&V){
      int indep=1,cnt=0,w=0;
      for(int s=0;s<n;s++)if(S>>s&1){cnt++; if(adj[s]&S){indep=0;break;}
        int R=adj[s]&V&~S; for(int t=0;t<s;t++)if(R>>t&1)w++;}
      if(!indep)continue;
      int sg=(cnt&1)?1:-1; int W=V&~S;
      for(int k=0;k+w<40;k++)if(F[W][k])F[V][k+w]+=sg*F[W][k];
    }
  }
  for(int i=0;i<n;i++)printf("%d",p[i]+1);printf(":");
  int last=39;while(last>0&&F[N-1][last]==0)last--;
  for(int k=0;k<=last;k++)printf("%lld ",F[N-1][k]);printf("\n");
  int i=n-2;while(i>=0&&p[i]>p[i+1])i--; if(i<0)break;
  int j=n-1;while(p[j]<p[i])j--; int t=p[i];p[i]=p[j];p[j]=t;
  for(int a=i+1,b=n-1;a<b;a++,b--){t=p[a];p[a]=p[b];p[b]=t;}
 }}
