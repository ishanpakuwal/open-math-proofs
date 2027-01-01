#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef long long ll;
static uint64_t *tab; static size_t cap=1ULL<<24;
static uint64_t key(int t,ll i,ll j){return ((uint64_t)(t&1)<<63)|(((uint64_t)(i+(1LL<<30))&0x7fffffffULL)<<31)|((uint64_t)(j+(1LL<<30))&0x7fffffffULL);}
static uint64_t h(uint64_t k){k^=k>>33;k*=0xff51afd7ed558ccdULL;k^=k>>33;k*=0xc4ceb9fe1a85ec53ULL;k^=k>>33;return k;}
static int has(uint64_t k){k+=1;size_t i=h(k)&(cap-1);while(tab[i]){if(tab[i]==k)return 1;i=(i+1)&(cap-1);}return 0;}
static void ins(uint64_t k){k+=1;size_t i=h(k)&(cap-1);while(tab[i]){if(tab[i]==k)return;i=(i+1)&(cap-1);}tab[i]=k;}
int main(){ tab=calloc(cap,8); ll x=0,y=0; int dx=1,dy=1,ph=2; int n=0;
 for(ll t=0;t<14510+336;t++){ ll cx=x,cy=y; const char*w=0;
  if(ph==11){ ll wx=dx>0?x+1:x; uint64_t k=key(1,wx,y); if(has(k)) x+=dx; else {ins(k); w=dx>0?"V right":"V left"; dx=-dx;} }
  else { ll wy=dy>0?y+1:y; uint64_t k=key(0,x,wy); if(has(k)) y+=dy; else {ins(k); w=dy>0?"H top":"H bottom"; dy=-dy;} }
  ph=(ph+1)%12;
  if(t>=14510 && w){ n++; printf("| %d | %lld | %lld | %lld | %s |\n", n, t-14510, cx, cy, w);} }
}
