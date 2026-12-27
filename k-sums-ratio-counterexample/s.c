#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,k,N,A[20]; double best=-1;
static char mark[4000];
int cnt(int r){ // number of distinct r-sums
  memset(mark,0,sizeof mark); int c=0;
  int idx[20]; for(int i=0;i<r;i++)idx[i]=i;
  while(1){int s=0;for(int i=0;i<r;i++)s+=A[idx[i]]; if(!mark[s]){mark[s]=1;c++;}
    int i=r-1; while(i>=0&&idx[i]==n-r+i)i--; if(i<0)break; idx[i]++; for(int j=i+1;j<r;j++)idx[j]=idx[j-1]+1;}
  return c;}
void rec(int i,int lo){
  if(i==n){ int a=cnt(k+1), b=cnt(k); double r=(double)a*(k+1)/((double)b*(n-k));
    if(r>best+1e-12){best=r; printf("ratio %.4f |k+1|=%d |k|=%d A=",r,a,b); for(int j=0;j<n;j++)printf("%d ",A[j]); printf("\n"); fflush(stdout);} return;}
  for(int x=lo;x<=N-(n-1-i);x++){A[i]=x;rec(i+1,x+1);}
}
int main(int c,char**v){k=atoi(v[1]);n=atoi(v[2]);N=atoi(v[3]);A[0]=0;rec(1,1);}
