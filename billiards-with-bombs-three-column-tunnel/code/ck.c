// ck p T x0 y0 w h N  -> prints checkpoints: t x y dx dy ph hex
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef long long ll;
ll X0,Y0,W,Hh; uint8_t *bits; ll nb;
ll idx(int v,ll x,ll y){ return 2*((x-X0)*Hh+(y-Y0))+v; }
int inb(ll x,ll y){ return x>=X0 && x<X0+W && y>=Y0 && y<Y0+Hh; }
int get(int v,ll x,ll y){ if(!inb(x,y)){fprintf(stderr,"out of box\n");exit(1);} ll k=idx(v,x,y); return (bits[k>>3]>>(k&7))&1; }
void set(int v,ll x,ll y){ ll k=idx(v,x,y); bits[k>>3]|=1<<(k&7); }
int main(int c,char**v){ int ph=atoi(v[1]); ll T=atoll(v[2]); X0=atoll(v[3]);Y0=atoll(v[4]);W=atoll(v[5]);Hh=atoll(v[6]); ll N=atoll(v[7]);
 nb=2*W*Hh; bits=calloc(nb/8+2,1); ll x=0,y=0; int dx=1,dy=1;
 for(ll t=0;t<=T;t++){
   if(t%N==0 || t==T){ printf("%lld %lld %lld %d %d %d 0x",t,x,y,dx>0,dy>0,ph); ll top=nb-1; while(top>0 && !((bits[top>>3]>>(top&7))&1)) top--;
     ll nd=top/4+1; for(ll d=nd-1;d>=0;d--){ int val=0; for(int q=3;q>=0;q--){ ll k=4*d+q; if(k<nb && ((bits[k>>3]>>(k&7))&1)) val|=1<<q; } putchar("0123456789abcdef"[val]); } putchar('\n'); }
   if(t==T) break;
   if(ph==11){ ll wx=dx>0?x+1:x; if(get(1,wx,y)) x+=dx; else { set(1,wx,y); dx=-dx; } }
   else { ll wy=dy>0?y+1:y; if(get(0,x,wy)) y+=dy; else { set(0,x,wy); dy=-dy; } }
   ph=(ph+1)%12;
 }
}
