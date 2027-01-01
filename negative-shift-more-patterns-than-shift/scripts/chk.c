#include <stdio.h>
#include <stdlib.h>
#include <string.h>
/* enumerate words of length n-1+L over k letters; patterns of first n shifts under lex (sgn=+1) or alternating (sgn=-1) order */
int n,k,L,sgn; int w[64]; char seen[1<<24];
int cmp(int a,int b){ int len=n-1+L; for(int t=0;a+t<len&&b+t<len;t++){ if(w[a+t]!=w[b+t]){ int r=(w[a+t]<w[b+t])?-1:1; if(sgn<0 && (t&1)) r=-r; return r;} } return 0;}
long cnt;
void rec(int pos){
  if(pos==n-1+L){ int pat[16]; for(int i=0;i<n;i++){pat[i]=0;} 
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){int c=cmp(i,j); if(c==0) return; if(c>0) pat[i]++; else pat[j]++;}
    int code=0; for(int i=0;i<n;i++) code=code*n+pat[i];
    if(!seen[code]){seen[code]=1;cnt++;} return;}
  for(int a=0;a<k;a++){w[pos]=a;rec(pos+1);}
}
int main(int argc,char**argv){n=atoi(argv[1]);k=atoi(argv[2]);L=atoi(argv[3]);sgn=atoi(argv[4]);memset(seen,0,sizeof seen);rec(0);printf("%ld\n",cnt);}
