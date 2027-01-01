#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
int n; int R[8];
ll det(ll a[8][8]){ // Bareiss
  ll m[8][8]; for(int i=0;i<n;i++)for(int j=0;j<n;j++)m[i][j]=a[i][j];
  ll prev=1; int sign=1;
  for(int k=0;k<n-1;k++){
    if(m[k][k]==0){int p=-1;for(int i=k+1;i<n;i++)if(m[i][k]){p=i;break;} if(p<0)return 0;
      for(int j=0;j<n;j++){ll t=m[k][j];m[k][j]=m[p][j];m[p][j]=t;} sign=-sign;}
    for(int i=k+1;i<n;i++)for(int j=k+1;j<n;j++) m[i][j]=(m[i][j]*m[k][k]-m[i][k]*m[k][j])/prev;
    prev=m[k][k];
  }
  return sign*m[n-1][n-1];
}
ll gcdl(ll a,ll b){if(a<0)a=-a;if(b<0)b=-b;while(b){ll t=a%b;a=b;b=t;}return a;}
ll best=0; int bestR[8];
void test(){
  ll a[8][8],c[8][8];
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)a[i][j]=(R[i]>>j)&1;
  ll D=det(a); if(!D)return;
  ll S=0;
  for(int j=0;j<n;j++){ // u_j*D = det with column j replaced by 1
    for(int i=0;i<n;i++)for(int k=0;k<n;k++)c[i][k]=(k==j)?1:a[i][k];
    ll uj=det(c); if(uj*D<=0 && !(uj*D>0)) return; S+=uj;}
  for(int j=0;j<n;j++){ // transpose side
    for(int i=0;i<n;i++)for(int k=0;k<n;k++)c[i][k]=(i==j)?1:a[i][k];
    ll vj=det(c); if(!(vj*D>0)) return;}
  // x = D/S ; need x<=1
  if ((D>0 && S<D) || (D<0 && S>D)) return;
  ll g=gcdl(D,S); ll q=S/g; if(q<0)q=-q;
  if(q>best){best=q;for(int i=0;i<n;i++)bestR[i]=R[i];
    printf("n=%d q=%lld x=%lld/%lld rows:",n,q,D/g*(S/g<0?-1:1),q);for(int i=0;i<n;i++)printf(" %d",R[i]);printf("\n");fflush(stdout);}
}
void rec(int i,int lo){ if(i==n){test();return;} for(int r=lo;r<(1<<n);r++){R[i]=r;rec(i+1,r+1);} }
int main(int c,char**v){n=atoi(v[1]);rec(0,1);printf("n=%d max q=%lld\n",n,best);}
