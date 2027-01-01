// exact certificate for an eventually periodic tunnel. usage: cert p q a b D T K Dx Dy
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef long long ll;
typedef struct{uint64_t*t;size_t cap,cnt;}Set;
static uint64_t key(int type,ll i,ll j){return ((uint64_t)(type&1)<<63)|(((uint64_t)(i+(1LL<<30))&0x7fffffffULL)<<31)|((uint64_t)(j+(1LL<<30))&0x7fffffffULL);}
static uint64_t h(uint64_t k){k^=k>>33;k*=0xff51afd7ed558ccdULL;k^=k>>33;k*=0xc4ceb9fe1a85ec53ULL;k^=k>>33;return k;}
static void init(Set*s,size_t c){s->cap=c;s->cnt=0;s->t=calloc(c,8);}
static int has(Set*s,uint64_t k){k+=1;size_t i=h(k)&(s->cap-1);while(s->t[i]){if(s->t[i]==k)return 1;i=(i+1)&(s->cap-1);}return 0;}
static void ins(Set*s,uint64_t k){k+=1;size_t i=h(k)&(s->cap-1);while(s->t[i]){if(s->t[i]==k)return;i=(i+1)&(s->cap-1);}s->t[i]=k;s->cnt++;}
Set E0,E1,E; ll p,q,a,b,Dd; int L; char*seq;
ll i=0,j=0; int dx=1,dy=1,pos=0; ll nc=0, ne=0; ll minx=0,maxx=0,miny=0,maxy=0;
// U: encountered walls in one period
ll *Ut,*Ui,*Uj; ll nU=0;
void step(int rec){ ne++; char t=seq[pos]; pos=(pos+1)%L;
  if(t=='H'){ ll wj=dy>0?j+1:j; uint64_t k=key(0,i,wj); if(rec){Ut[nU]=0;Ui[nU]=i;Uj[nU]=wj;nU++;}
    if(has(&E,k)) j+=dy; else {ins(&E,k); nc++; dy=-dy;} }
  else { ll wi=dx>0?i+1:i; uint64_t k=key(1,wi,j); if(rec){Ut[nU]=1;Ui[nU]=wi;Uj[nU]=j;nU++;}
    if(has(&E,k)) i+=dx; else {ins(&E,k); nc++; dx=-dx;} }
  if(i<minx)minx=i; if(i>maxx)maxx=i; if(j<miny)miny=j; if(j>maxy)maxy=j; }
int main(int c,char**v){ p=atoll(v[1]);q=atoll(v[2]);a=atoll(v[3]);b=atoll(v[4]);Dd=atoll(v[5]); ll T=atoll(v[6]),K=atoll(v[7]),Dx=atoll(v[8]),Dy=atoll(v[9]);
 init(&E,1<<25); L=p+q; seq=malloc(L); ll k=1,m=1; int n=0;
 while(n<L){ __int128 tv=(__int128)(k*Dd-a)*p, th=(__int128)(m*Dd-b)*q; if(tv==th)return 1; if(tv<th){seq[n++]='V';k++;} else {seq[n++]='H';m++;} }
 while(nc<T) step(0);
 printf("phase_at_T %d enc_T %lld start_pos0 seq0 %c\n",pos,ne,seq[0]); ll i0=i,j0=j; int dx0=dx,dy0=dy,pos0=pos;
 // snapshot E0 = copy
 init(&E0,E.cap); for(size_t z=0;z<E.cap;z++) if(E.t[z]) ins(&E0,E.t[z]-1);
 Ut=malloc(8*100000000LL/8);Ui=malloc(8*20000000);Uj=malloc(8*20000000);
 Ut=malloc(8*20000000);
 while(nc<T+K) step(1);
 printf("state translate ok: %d (cell %lld,%lld vs %lld,%lld; dir %d%d/%d%d; phase %d/%d); encounters in period %lld\n",
   i==i0+Dx&&j==j0+Dy&&dx==dx0&&dy==dy0&&pos==pos0, i,j,i0+Dx,j0+Dy,dx,dy,dx0,dy0,pos,pos0,nU);
 // check (*) for v in U+rD, r=0..R, until U+rD lies outside the touched box (both sides fresh)
 ll bad=0,r;
 for(r=0;r<100000;r++){ int outside=1;
   for(ll u=0;u<nU;u++){ ll x=Ui[u]+r*Dx, y=Uj[u]+r*Dy;
     int s0=has(&E0,key(Ut[u],x,y)), s1=has(&E,key(Ut[u],x+Dx,y+Dy)); if(s0!=s1)bad++;
     if(x>=minx-2&&x<=maxx+2&&y>=miny-2&&y<=maxy+2) outside=0; }
   if(outside) break; }
 printf("checked r=0..%lld, mismatches %lld, touched box x[%lld,%lld] y[%lld,%lld], erased %zu\n",r,bad,minx,maxx,miny,maxy,E.cnt);
 return 0; }
