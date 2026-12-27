#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// Phi_t(x) by brute force: patterns E subset {1..n-1} (index j: y_j = x_{j-1}), no two consecutive, |E|<=t
int n,t;
int cnt[1<<20]; char mark[1<<20];
int apply(int x,int E){int y=x;for(int j=1;j<n;j++) if(E>>j&1){int b=(x>>(j-1))&1; y=(y&~(1<<j))|(b<<j);} return y;}
int *pats;int np;
int main(int c,char**v){n=atoi(v[1]);t=atoi(v[2]);pats=malloc(sizeof(int)*(1<<n));np=0;
 for(int E=0;E<(1<<n);E++){ if(E&1) continue; if(E&(E<<1)) continue; if(__builtin_popcount(E)>t) continue; pats[np++]=E;}
 int N=1<<n; int *ys=malloc(sizeof(int)*np);
 for(int x=0;x<N;x++){int k=0; for(int i=0;i<np;i++){int y=apply(x,pats[i]); if(!mark[y]){mark[y]=1;ys[k++]=y;}} cnt[x]=k; for(int i=0;i<k;i++)mark[ys[i]]=0;}
 long bad=0, avgbad=0; double worst=9; long badsum=0;
 for(int x=0;x<N;x++){int k=0; double s=0; for(int i=0;i<np;i++){int y=apply(x,pats[i]); if(!mark[y]){mark[y]=1;ys[k++]=y; if(cnt[y]>cnt[x]) bad++; s+=1.0/cnt[y];}} for(int i=0;i<k;i++)mark[ys[i]]=0; if(s<worst)worst=s; if(s<1-1e-12) badsum++; {long A=0; for(int i=0;i<k;i++) A+=cnt[ys[i]]-cnt[x]; if(A>0) avgbad++;}}
 printf("n=%d t=%d: pairs with |Phi(y)|>|Phi(x)|: %ld ; min sum %.6f ; conj fails %ld avgineq fails %ld\n",n,t,bad,worst,badsum,avgbad);}
