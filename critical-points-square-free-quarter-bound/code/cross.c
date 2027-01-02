#include <stdio.h>
#include <stdlib.h>
int N; char w[200]; long tot=0, cross=0, caseII=0, caseIII=0, both=0;
int sqf(int len){for(int L=1;2*L<=len;L++){int ok=1;for(int i=0;i<L;i++) if(w[len-1-i]!=w[len-1-L-i]){ok=0;break;} if(ok) return 0;} return 1;}
int lp(int len,int p){for(int q=1;q<=len;q++){int ok=1; for(int i=p-q;i<p;i++){ if(i<0||i+q>len-1) continue; if(w[i]!=w[i+q]){ok=0;break;} } if(ok) return q;} return len;}
void check(int n){
  int P=n; for(int q=1;q<n;q++){int ok=1;for(int i=0;i+q<n;i++) if(w[i]!=w[i+q]){ok=0;break;} if(ok){P=q;break;}}
  int c0=-1,c1=-1; int lps[200];
  for(int p=1;p<n;p++){lps[p]=lp(n,p); if(lps[p]==P){ if(c0<0)c0=p; c1=p;}}
  int eta=c1-c0+1; int cnt=0; for(int p=1;p<n;p++) if(lps[p]==P) cnt++;
  if(cnt!=eta){printf("not interval\n");}
  if(4*eta<n+2){printf("BOUND FAIL n=%d\n",n);}
  if(c0<=1||c1>=n-1) return;
  int p=c0-1,q=c1+1,L=lps[p],R=lps[q],s=n-q;
  tot++;
  // check left overflow only at p, right only at q
  if(!(L>p && p+L<=n-1)) printf("p-shape fail n=%d\n",n);
  if(!(R>s && q-R>=1)) printf("q-shape fail n=%d\n",n);
  int c=(p+L>=q)&&(q-R<=p);
  if(c){cross++; w[n]=0; printf("CROSS n=%d ",n); for(int i=0;i<n;i++) putchar('0'+w[i]); puts("");}
}
void rec(int len){ if(len>=4) check(len); if(len==N) return;
  for(int a=0;a<3;a++){ if(len==0&&a) continue; if(len==1&&a!=1) continue; w[len]=a; if(sqf(len+1)) rec(len+1);} }
int main(int c,char**v){N=atoi(v[1]); rec(0); printf("tot %ld cross %ld\n",tot,cross);}
