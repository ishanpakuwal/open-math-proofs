#include <stdio.h>
#include <stdlib.h>
int q;
int md(long x){x%=q; if(x<0)x+=q; return (int)x;}
int inv(int a){for(int x=1;x<q;x++) if(a*x%q==1) return x; return 0;}
// omega(x,y) = x^T J y, J=[[0,I],[-I,0]] : = x0*y2 + x1*y3 - x2*y0 - x3*y1
int om(int*x,int*y){return md((long)x[0]*y[2]+x[1]*y[3]-x[2]*y[0]-x[3]*y[1]);}
// solve omega(a1,x)=r1, omega(a2,x)=r2 : rows w_i with w_i.x = omega(a_i,x): w = (-a2,-a3,a0,a1)
int solve(int*a1,int*a2,int r1,int r2,int*x){ int m[2][5]; int *as[2]={a1,a2}; int r[2]={r1,r2};
 for(int i=0;i<2;i++){int*a=as[i]; m[i][0]=md(-a[2]); m[i][1]=md(-a[3]); m[i][2]=a[0]; m[i][3]=a[1]; m[i][4]=r[i];}
 int piv[2]; int row=0; for(int c=0;c<4&&row<2;c++){int pr=-1; for(int i=row;i<2;i++) if(m[i][c]){pr=i;break;} if(pr<0)continue;
  for(int k=0;k<5;k++){int t=m[row][k];m[row][k]=m[pr][k];m[pr][k]=t;} int iv=inv(m[row][c]); for(int k=0;k<5;k++) m[row][k]=m[row][k]*iv%q;
  for(int i=0;i<2;i++) if(i!=row&&m[i][c]){int f=m[i][c]; for(int k=0;k<5;k++) m[i][k]=md(m[i][k]-(long)f*m[row][k]);}
  piv[row]=c; row++; }
 if(row<2) return 0; for(int k=0;k<4;k++)x[k]=0; for(int i=0;i<2;i++) x[piv[i]]=m[i][4]; return 1; }
int main(int argc,char**argv){ q=atoi(argv[1]); long long N0=0, G=0;
 int a1[4],a2[4];
 for(long code=0; code<(long)q*q*q*q*q*q*q*q; code++){ long c=code; int v[8]; for(int i=0;i<8;i++){v[i]=c%q;c/=q;}
  // a1=(A11,A21,C11,C21), a2=(A12,A22,C12,C22)
  a1[0]=v[0];a1[1]=v[1];a1[2]=v[2];a1[3]=v[3]; a2[0]=v[4];a2[1]=v[5];a2[2]=v[6];a2[3]=v[7];
  if(om(a1,a2)) continue; // Lagrangian
  int b1[4],b2[4]; if(!solve(a1,a2,1,0,b1)) continue; if(!solve(a1,a2,0,1,b2)) continue; // rank 2 check via solvability
  int w=om(b1,b2); for(int k=0;k<4;k++) b1[k]=md(b1[k]-(long)w*a2[k]); // now om(b1,b2)=0 ? om(b1 - w a2, b2) = w - w*om(a2,b2)= w - w = 0
  G+= (long long)q*q*q*(q-1);
  int trA=md(a1[0]+a2[1]); int trD0=md(b1[2]+b2[3]);
  // D = D0 + C S, C=[[a1[2],a2[2]],[a1[3],a2[3]]]; L(S)= C11 s11 + (C12+C21) s12 + C22 s22
  int L0=a1[2], L1=md(a2[2]+a1[3]), L2=a2[3];
  for(int mu=1;mu<q;mu++){ if(L0||L1||L2) N0+= (long long)q*q; else if(md(trA+(long)mu*trD0)==0) N0+=(long long)q*q*q; }
 }
 long long Q=q; long long pred= G/Q + (Q-1)*Q*Q*Q*(Q*Q*Q*Q-Q*Q*Q-1);
 printf("q=%d |GSp4|=%lld N0=%lld guess=%lld\n",q,G,N0,pred); return 0;}
