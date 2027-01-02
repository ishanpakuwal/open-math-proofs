#include <stdio.h>
#include <stdlib.h>
int N,K; char w[64]; long cnt=0; int minv[64];
int sqf(int len){for(int L=1;2*L<=len;L++){int ok=1;for(int i=0;i<L;i++) if(w[len-1-i]!=w[len-1-L-i]){ok=0;break;} if(ok) return 0;} return 1;}
int lp(int n,int p){for(int q=1;q<=n;q++){int ok=1; for(int i=p-q;i<p;i++){ if(i<0||i+q>n-1) continue; if(w[i]!=w[i+q]){ok=0;break;} } if(ok) return q;} return n;}
void check(int n){int P=n; for(int q=1;q<n;q++){int ok=1;for(int i=0;i+q<n;i++) if(w[i]!=w[i+q]){ok=0;break;} if(ok){P=q;break;}}
 int eta=0; for(int p=1;p<n;p++) if(lp(n,p)==P) eta++; cnt++; if(4*eta-n<minv[n]) minv[n]=4*eta-n;}
void rec(int len,int used){ if(len>=2) check(len); if(len==N) return;
  for(int a=0;a<K && a<=used;a++){ w[len]=a; if(sqf(len+1)) rec(len+1, a==used?used+1:used);} }
int main(int c,char**v){N=atoi(v[1]);K=atoi(v[2]); for(int i=0;i<64;i++)minv[i]=999; rec(0,0); for(int n=2;n<=N;n++) printf("%d:%d ",n,minv[n]); printf("\nwords %ld\n",cnt);}
