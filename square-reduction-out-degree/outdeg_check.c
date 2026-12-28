#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,k; char w[64]; 
// results: strings of length n-l for each square; store as hashed set via sorting
int best=0; char bw[64];
char res[2000][64]; int nr;
int cmp(const void*a,const void*b){return strcmp(a,b);}
void eval(){
  nr=0;
  for(int l=1;2*l<=n;l++) for(int i=0;i+2*l<=n;i++){
    if(memcmp(w+i,w+i+l,l)) continue;
    char*r=res[nr++]; memcpy(r,w,i); memcpy(r+i,w+i+l,n-i-l); r[n-l]=0;
  }
  if(nr<=best) return;
  qsort(res,nr,64,cmp); int d=0; for(int j=0;j<nr;j++) if(j==0||strcmp(res[j],res[j-1])) d++;
  if(d>best){best=d; memcpy(bw,w,n); bw[n]=0;}
}
void rec(int p,int mx){ if(p==n){eval();return;} for(int c=0;c<k&&c<=mx;c++){w[p]='a'+c; rec(p+1, c==mx?mx+1:mx);} }
int main(int argc,char**argv){k=atoi(argv[1]); int N=atoi(argv[2]); for(n=1;n<=N;n++){best=0;rec(0,0);printf("k=%d n=%d max=%d %s\n",k,n,best,bw);fflush(stdout);} }
