// P( tr(M0 * C(l*Y)) == 0 mod l^n ), Y = -J S, S symmetric with entries mod l^(n-2) (exact) or random (sampled)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef long long ll; ll L, MOD; int n;
void mm(ll*a,ll*b,ll*c){ll t[16];for(int i=0;i<4;i++)for(int j=0;j<4;j++){__int128 s=0;for(int k=0;k<4;k++)s+=(__int128)a[i*4+k]*b[k*4+j];t[i*4+j]=(ll)(s%MOD);}for(int i=0;i<16;i++)c[i]=t[i];}
ll M0[16];
int test(ll*S){ // Y = -J S ; J=[[0,I],[-I,0]] => -J = [[0,-I],[I,0]] ; (-J S) rows: top = -S_bottom, bottom = S_top
 ll Y[16]; for(int j=0;j<4;j++){ for(int i=0;i<2;i++){ Y[i*4+j]=(MOD-S[(i+2)*4+j])%MOD; Y[(i+2)*4+j]=S[i*4+j]%MOD; } }
 ll X[16]; for(int i=0;i<16;i++) X[i]=(Y[i]*L)%MOD; // lY
 // C = 1 + 2 sum_{k>=1} X^k
 ll P[16], Cs[16]; for(int i=0;i<16;i++){P[i]=X[i]; Cs[i]=0;}
 for(int k=1;k<=n+1;k++){ for(int i=0;i<16;i++) Cs[i]=(Cs[i]+2*P[i])%MOD; mm(P,X,P);} 
 for(int i=0;i<4;i++) Cs[i*5]=(Cs[i*5]+1)%MOD;
 ll T[16]; mm(M0,Cs,T); ll tr=(T[0]+T[5]+T[10]+T[15])%MOD; return tr==0; }
int main(int argc,char**argv){ L=atoll(argv[1]); n=atoi(argv[2]); int split=atoi(argv[3]); long samples=atol(argv[4]); ll mu=atoll(argv[5]);
 MOD=1; for(int i=0;i<n;i++) MOD*=L;
 for(int i=0;i<16;i++)M0[i]=0;
 if(split){ M0[0]=1; M0[5]=MOD-1; M0[10]=1; M0[15]=MOD-1; }
 else { // diag(N, mu N^{-T}), N=[[0,mu],[1,0]], mu N^{-T}=[[0,1],[mu,0]]
   M0[0*4+1]=mu; M0[1*4+0]=1; M0[2*4+3]=1; M0[3*4+2]=mu; }
 ll R=1; for(int i=0;i<n-2;i++) R*=L; // entries of S mod l^(n-2) suffice
 ll S[16]; ll cnt=0, tot=0;
 if(samples==0){ ll total=1; for(int i=0;i<10;i++) total*=R;
  for(ll c=0;c<total;c++){ ll x=c; ll e[10]; for(int i=0;i<10;i++){e[i]=x%R;x/=R;} int t=0; for(int i=0;i<4;i++)for(int j=i;j<4;j++){S[i*4+j]=S[j*4+i]=e[t++];}
   cnt+=test(S); tot++; } }
 else { srand48(12345); for(long s=0;s<samples;s++){ ll e[10]; for(int i=0;i<10;i++) e[i]=(ll)(drand48()*MOD)%MOD; int t=0; for(int i=0;i<4;i++)for(int j=i;j<4;j++){S[i*4+j]=S[j*4+i]=e[t++];} cnt+=test(S); tot++; } }
 printf("l=%lld n=%d split=%d: %lld/%lld = %.6f\n",L,n,split,cnt,tot,(double)cnt/tot); return 0; }
