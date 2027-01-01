// billiards with bombs, single-wall bomb. usage: sim p q a b D N
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef long long ll;
static uint64_t *tab; static size_t cap, cnt;
static uint64_t key(int type,ll i,ll j){return ((uint64_t)(type&1)<<63)|(((uint64_t)(i+(1LL<<30))&0x7fffffffULL)<<31)|((uint64_t)(j+(1LL<<30))&0x7fffffffULL);}
static uint64_t h(uint64_t k){k^=k>>33;k*=0xff51afd7ed558ccdULL;k^=k>>33;k*=0xc4ceb9fe1a85ec53ULL;k^=k>>33;return k;}
static int has(uint64_t k){k+=1;size_t i=h(k)&(cap-1);while(tab[i]){if(tab[i]==k)return 1;i=(i+1)&(cap-1);}return 0;}
static void ins(uint64_t k){k+=1;size_t i=h(k)&(cap-1);while(tab[i]){if(tab[i]==k)return;i=(i+1)&(cap-1);}tab[i]=k;cnt++;}
int main(int c,char**v){
 ll p=atoll(v[1]),q=atoll(v[2]),a=atoll(v[3]),b=atoll(v[4]),D=atoll(v[5]); ll N=atoll(v[6]);
 cap=1ULL<<26; tab=calloc(cap,8);
 // cutting sequence one period
 int L=p+q; char*seq=malloc(L); ll k=1,m=1; int n=0;
 while(n<L){ __int128 tv=(__int128)(k*D-a)*p, th=(__int128)(m*D-b)*q; if(tv==th){fprintf(stderr,"corner\n");return 1;}
   if(tv<th){seq[n++]='V';k++;} else {seq[n++]='H';m++;} }
 ll i=0,j=0; int dx=1,dy=1; ll col=0; int pos=0;
 // output collisions: index, cell i j, type, dx dy
 ll *ci=malloc(N*8),*cj=malloc(N*8); char*ct=malloc(N);
 ll nc=0; ll enc=0;
 while(nc<N){ char t=seq[pos]; pos++; if(pos==L)pos=0; enc++;
   if(t=='H'){ ll wj = dy>0? j+1: j; uint64_t kk=key(0,i,wj); if(has(kk)){ j+=dy; } else { ins(kk); ci[nc]=i;cj[nc]=j;ct[nc]=(dy>0?0:1); nc++; dy=-dy; } }
   else { ll wi = dx>0? i+1: i; uint64_t kk=key(1,wi,j); if(has(kk)){ i+=dx; } else { ins(kk); ci[nc]=i;cj[nc]=j;ct[nc]=(dx>0?2:3); nc++; dx=-dx; } }
   if(cnt>cap/2){fprintf(stderr,"full\n");break;}
 }
 // detect periodicity on last part: find smallest period K <= 100000 with last W collisions displaced consistently
 ll W=nc/4; if(W>200000)W=200000; ll K;
 for(K=1;K<=100000 && K<nc-W;K++){ ll s=nc-W; ll Dx=ci[s]-ci[s-K], Dy=cj[s]-cj[s-K]; if(Dx==0&&Dy==0) continue; int ok=1;
   for(ll t=s;t<nc;t++){ if(ct[t]!=ct[t-K]||ci[t]-ci[t-K]!=Dx||cj[t]-cj[t-K]!=Dy){ok=0;break;} }
   if(ok){ // depth: along dominant axis
     int ax = Dx!=0?0:1; int sg = ax==0?(Dx>0?1:-1):(Dy>0?1:-1);
     ll best=-(1LL<<60), depth=0, maxd=0; for(ll t=0;t<nc;t++){ ll x=(ax==0?ci[t]:cj[t])*sg; if(x>best)best=x; if(t>=nc-W){ if(best-x>depth)depth=best-x; } }
     // also start of periodicity
     ll st=s; while(st-K>=0 && ct[st-1]==ct[st-1-K] && ci[st-1]-ci[st-1-K]==Dx && cj[st-1]-cj[st-1-K]==Dy) st--;
     for(ll t=st;t<st+40*K && t<nc;t++) fprintf(stderr,"%lld %lld %d\n",ci[t]-ci[st+5*K],cj[t]-cj[st+5*K],ct[t]);
     printf("TUNNEL p=%lld q=%lld a=%lld b=%lld period=%lld D=(%lld,%lld) depth=%lld start=%lld\n",p,q,a,b,K,Dx,Dy,depth,st); return 0; }
 }
 printf("NONE p=%lld q=%lld a=%lld b=%lld nc=%lld\n",p,q,a,b,nc); return 0;
}
