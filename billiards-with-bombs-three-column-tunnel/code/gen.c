#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef long long ll;
static uint64_t *tab; static size_t cap=1ULL<<27;
static uint64_t key(int t,ll i,ll j){return ((uint64_t)(t&1)<<63)|(((uint64_t)(i+(1LL<<30))&0x7fffffffULL)<<31)|((uint64_t)(j+(1LL<<30))&0x7fffffffULL);}
static uint64_t h(uint64_t k){k^=k>>33;k*=0xff51afd7ed558ccdULL;k^=k>>33;k*=0xc4ceb9fe1a85ec53ULL;k^=k>>33;return k;}
static int has(uint64_t k){k+=1;size_t i=h(k)&(cap-1);while(tab[i]){if(tab[i]==k)return 1;i=(i+1)&(cap-1);}return 0;}
static void ins(uint64_t k){k+=1;size_t i=h(k)&(cap-1);while(tab[i]){if(tab[i]==k)return;i=(i+1)&(cap-1);}tab[i]=k;}
ll x=0,y=0; int dx=1,dy=1,ph; ll minx=0,maxx=0,miny=0,maxy=0;
int step(ll *cx){ int col; *cx=x;
  if(ph==11){ ll wx=dx>0?x+1:x; uint64_t k=key(1,wx,y); if(has(k)){x+=dx;col=0;} else {ins(k);dx=-dx;col=1;} }
  else { ll wy=dy>0?y+1:y; uint64_t k=key(0,x,wy); if(has(k)){y+=dy;col=0;} else {ins(k);dy=-dy;col=1;} }
  ph=(ph+1)%12; if(x<minx)minx=x; if(x>maxx)maxx=x; if(y<miny)miny=y; if(y>maxy)maxy=y; return col; }
int main(int c,char**v){ ph=atoi(v[1]); ll T=atoll(v[2]); tab=calloc(cap,8);
  ll cx; for(ll t=0;t<T;t++) step(&cx);
  ll x0=x,y0=y; int col[336]; ll cxs[336]; ll uminx=1LL<<60,umaxx=-(1LL<<60);
  for(int t=0;t<336;t++){ col[t]=step(&cxs[t]); if(cxs[t]-1<uminx)uminx=cxs[t]-1; if(cxs[t]+2>umaxx)umaxx=cxs[t]+2; }
  ll a=x-x0,b=y-y0; 
  ll bx0=minx-1, bw=maxx-minx+4, by0=miny-1, bh=maxy-miny+4;
  // r0
  ll r0; if(a<0){ r0=0; while(umaxx + r0*a >= bx0) r0++; } else { r0=0; while(uminx + r0*a < bx0+bw) r0++; }
  r0+=1;
  // pattern
  ll lead; int sg; if(a<0){lead=1LL<<60; for(int t=0;t<336;t++) if(col[t]&&cxs[t]<lead)lead=cxs[t]; sg=1;} else {lead=-(1LL<<60); for(int t=0;t<336;t++) if(col[t]&&cxs[t]>lead)lead=cxs[t]; sg=-1;}
  int o[4]; int found=0;
  for(int s0=0;s0<336&&!found;s0++){ if(!col[s0]) continue; lead=cxs[s0]; ll want[4]={lead,lead+2*sg,lead+sg,lead}; int k=1; o[0]=s0; for(int t=s0+1;t<336&&k<4;t++) if(col[t]&&cxs[t]==want[k]){o[k]=t;k++;} if(k==4)found=1; }
  if(!found){printf("NOPATTERN p=%d\n",ph);return 0;}
  printf("%d %lld %lld %lld %lld %lld %lld %lld %lld %d %d %d %d %lld %d\n",atoi(v[1]),T,a,b,bx0,by0,bw,bh,r0,o[0],o[1],o[2],o[3],lead,sg);
}
