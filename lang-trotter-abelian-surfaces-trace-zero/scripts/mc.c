// Monte Carlo: random (near-Haar) elements of GSp4(Z/l^n), estimate l^n * P(tr == 0 mod l^n)
#include <stdio.h>
#include <stdlib.h>
typedef long long ll; ll MOD,L; int n;
static unsigned long long s[2]={0x9E3779B97F4A7C15ULL,0xD1B54A32D192ED03ULL};
static unsigned long long nx(void){unsigned long long s1=s[0],s0=s[1];s[0]=s0;s1^=s1<<23;s[1]=s1^s0^(s1>>17)^(s0>>26);return s[1]+s0;}
ll rnd(){return nx()%MOD;}
void mm(ll*a,ll*b,ll*c){ll t[16];for(int i=0;i<4;i++)for(int j=0;j<4;j++){ll x=0;for(int k=0;k<4;k++)x=(x+a[i*4+k]*b[k*4+j])%MOD;t[i*4+j]=x;}for(int i=0;i<16;i++)c[i]=t[i];}
ll inv(ll a){ll r=1,e=MOD/L*(L-1)-1,b=a%MOD; while(e){if(e&1)r=r*b%MOD;b=b*b%MOD;e>>=1;} return r;}
void U(ll*M,int low){for(int i=0;i<16;i++)M[i]=(i%5==0); ll a=rnd(),b=rnd(),c=rnd(); int o=low?8:2; // block at (2,0) or (0,2)
 if(low){M[8]=a;M[9]=b;M[12]=b;M[13]=c;} else {M[2]=a;M[3]=b;M[6]=b;M[7]=c;}}
void Lv(ll*M){ ll p,q,r,t,d; do{p=rnd();q=rnd();r=rnd();t=rnd();d=((p*t-q*r)%MOD+MOD)%MOD;}while(d%L==0);
 ll id=inv(d); for(int i=0;i<16;i++)M[i]=0; M[0]=p;M[1]=q;M[4]=r;M[5]=t; // A^{-T} = (1/d)[[t,-r],[-q,p]]
 M[10]=t*id%MOD; M[11]=(MOD-r)%MOD*id%MOD; M[14]=(MOD-q)%MOD*id%MOD; M[15]=p*id%MOD; }
int main(int argc,char**argv){L=atoll(argv[1]);n=atoi(argv[2]);long N=atol(argv[3]); s[0]^=atoll(argv[4])*0x12345; for(int i=0;i<20;i++)nx();
 MOD=1;for(int i=0;i<n;i++)MOD*=L; long hit=0;
 for(long it=0;it<N;it++){ ll M[16],T[16]; Lv(M); U(T,0);mm(M,T,M); U(T,1);mm(M,T,M); Lv(T);mm(M,T,M); U(T,0);mm(M,T,M); U(T,1);mm(M,T,M); U(T,0);mm(M,T,M); Lv(T);mm(M,T,M);U(T,1);mm(M,T,M);
  ll mu; do{mu=rnd();}while(mu%L==0); ll tr=(M[0]+M[5]+mu*((M[10]+M[15])%MOD))%MOD; if(tr==0)hit++; }
 printf("%ld %ld\n",hit,N); return 0;}
