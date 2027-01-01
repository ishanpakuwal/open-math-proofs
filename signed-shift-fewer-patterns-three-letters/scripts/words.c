#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,k,L; int w[64]; int neg[8]; char *seen;
int cmp(int a,int b){ int len=n-1+L; int par=0; for(int t=0;a+t<len&&b+t<len;t++){ if(w[a+t]!=w[b+t]){ int r=(w[a+t]<w[b+t])?-1:1; if(par) r=-r; return r;} par^=neg[w[a+t]]; } return 0;}
long cnt;
void rec(int pos){
  if(pos==n-1+L){ int pat[16]; for(int i=0;i<n;i++){pat[i]=0;}
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){int c=cmp(i,j); if(c==0) return; if(c>0) pat[i]++; else pat[j]++;}
    int code=0; for(int i=0;i<n;i++) code=code*n+pat[i];
    if(!seen[code]){seen[code]=1;cnt++;} return;}
  for(int a=0;a<k;a++){w[pos]=a;rec(pos+1);}
}
int main(int argc,char**argv){n=atoi(argv[1]);L=atoi(argv[2]);char*s=argv[3];k=strlen(s);for(int i=0;i<k;i++)neg[i]=(s[i]=='-');
 long sz=1; for(int i=0;i<n;i++) sz*=n; seen=calloc(sz,1); rec(0);printf("%ld\n",cnt);}
