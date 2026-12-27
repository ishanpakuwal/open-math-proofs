#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int n; int perms[400000][10]; int np=0;
void gen(int *a,int k,int used){ if(k==n){memcpy(perms[np++],a,sizeof(int)*10);return;}
 for(int x=0;x<n;x++) if(!(used>>x&1)){a[k]=x;gen(a,k+1,used|1<<x);} }
long cat[20];
int avoid123(int*v){ for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(v[j]>v[i])for(int k=j+1;k<n;k++)if(v[k]>v[j])return 0;return 1;}
long g(int*v){ long r=1;int run=0; for(int i=0;i<n;i++){ if(v[i]==n-1-i) run++; else {r*=cat[run+1];run=0;} } r*=cat[run+1]; return r;}
int geq(int*v,int*w){ for(int i=0;i<n;i++)for(int j=0;j<n;j++){int a=0,b=0;for(int k=0;k<=i;k++){a+=v[k]>=j;b+=w[k]>=j;} if(a<b)return 0;} return 1;}
// bitset families of column subsets, size 2^n bits
typedef struct{uint64_t b[8];} BS; // up to 512 bits
BS F[512];
long dmcount(int*w){
  int adj[10]; // adj[i] = columns j with (i,j) not in D(w)
  for(int i=0;i<n;i++){adj[i]=(1<<n)-1;}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(w[i]>w[j]) adj[i]&=~(1<<w[j]);
  int N=1<<n; long tot=0;
  memset(&F[0],0,sizeof(BS)); F[0].b[0]=1;
  for(int R=1;R<N;R++){ int r=31-__builtin_clz(R); BS*P=&F[R^(1<<r)]; BS Q; memset(&Q,0,sizeof Q);
    for(int U=0;U<N;U++) if(P->b[U>>6]>>(U&63)&1){ int av=adj[r]&~U; while(av){int c=__builtin_ctz(av);av&=av-1;int V=U|1<<c;Q.b[V>>6]|=1ULL<<(V&63);} }
    F[R]=Q; }
  for(int R=0;R<N;R++){ for(int t=0;t<8;t++) tot+=__builtin_popcountll(F[R].b[t]); }
  return tot;
}
int main(int argc,char**argv){ n=atoi(argv[1]); cat[0]=1; for(int i=1;i<20;i++) cat[i]=cat[i-1]*2*(2*i-1)/(i+1);
 int a[10]; gen(a,0,0); int av[50000],na=0; for(int i=0;i<np;i++) if(avoid123(perms[i])) av[na++]=i;
 long bad=0;
 for(int i=0;i<np;i++){ long s=0; for(int t=0;t<na;t++) if(geq(perms[av[t]],perms[i])) s+=g(perms[av[t]]);
   long d=dmcount(perms[i]); if(d!=s){bad++; if(bad<=10){printf("w=");for(int k=0;k<n;k++)printf("%d",perms[i][k]+1);printf(" DM=%ld formula=%ld\n",d,s);}} }
 printf("n=%d perms=%d mismatches=%ld\n",n,np,bad);}
