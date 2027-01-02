#include <stdio.h>
#include <stdlib.h>
int n,N; char w[200]; long cnt[200]; int best[200];
int sqfree_suffix(int len){ // check squares ending at len-1
  for(int L=1;2*L<=len;L++){int ok=1;for(int i=0;i<L;i++) if(w[len-1-i]!=w[len-1-L-i]){ok=0;break;} if(ok) return 0;} return 1;}
int eta(int len){
  int per=len; for(int q=1;q<len;q++){int ok=1;for(int i=0;i+q<len;i++) if(w[i]!=w[i+q]){ok=0;break;} if(ok){per=q;break;}}
  int c=0;
  for(int p=1;p<len;p++){
    int lp=0;
    for(int q=1;q<=len;q++){int ok=1; for(int i=p-q;i<p;i++){ if(i<0||i+q>len-1) continue; if(w[i]!=w[i+q]){ok=0;break;} } if(ok){lp=q;break;}}
    if(lp==per) c++;
  }
  return c;}
void rec(int len){
  if(len>=2){ int e=eta(len); int d=4*e-len; if(d<best[len]){best[len]=d;}
    if(4*e==len){ w[len]=0; printf("HIT len %d eta %d: ",len,e); for(int i=0;i<len;i++) putchar('0'+w[i]); puts(""); fflush(stdout);} }
  if(len==N) return;
  for(int a=0;a<3;a++){ if(len==0 && a) continue; if(len==1 && a!=1) continue; w[len]=a; if(sqfree_suffix(len+1)) rec(len+1);}
}
int main(int c,char**v){N=atoi(v[1]); for(int i=0;i<200;i++) best[i]=1<<30; rec(0); for(int i=2;i<=N;i++) printf("%d:%d ",i,best[i]); puts(""); }
