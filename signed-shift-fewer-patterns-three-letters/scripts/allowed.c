/* count |Allow_n(Sigma_sigma)| via Elizalde-Moore Thm 3.6 (valid segmentations), all sigma of length k */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,k; int p[16], h[17], pos[17]; char sg[8]; int E[9]; int found;
int z[16];
static int mono(int a,int b,int t){ /* positions a+1..b of h, skipping star (h==0) */
  int last=-1; for(int i=a+1;i<=b;i++){ if(h[i]==0) continue; if(last>=0){ if(sg[t]=='+'? !(last<h[i]) : !(last>h[i])) return 0;} last=h[i];} return 1;}
static int valid(void){
  int pn=p[n-1]; if(pn==1||pn==n) return 1;
  for(int i=0;i<n-1;i++){ int v=p[i]; for(int j=0;j<k;j++) if(E[j]<v && v<=E[j+1]){z[i]=j;break;} }
  int x=pos[pn+1], y=pos[pn-1]; /* 1-based indices; p = z[x..n-1], q = z[y..n-1] */
  int lp=n-x, lq=n-y;
  if(lp==2*lq){ int ok=1; for(int i=0;i<lp;i++) if(z[x-1+i]!=z[y-1+(i%lq)]) {ok=0;break;} if(ok) return 0; }
  if(lq==2*lp){ int ok=1; for(int i=0;i<lq;i++) if(z[y-1+i]!=z[x-1+(i%lp)]) {ok=0;break;} if(ok) return 0; }
  return 1;}
static int conds(void){
  int pn=p[n-1]; int a2=p[n-2], a3=(n>=3)?p[n-3]:0;
  if(sg[0]=='+' && a2==2 && pn==1 && E[1]!=0) return 0;
  if(sg[k-1]=='+' && a2==n-1 && pn==n && E[k-1]!=n-1) return 0;
  if(sg[0]=='-' && sg[k-1]=='-' && a3==n-1 && a2==1 && pn==n && !(E[1]==0||E[k-1]==n-1)) return 0;
  if(sg[0]=='-' && sg[k-1]=='-' && a3==2 && a2==n && pn==1 && !(E[1]==0||E[k-1]==n)) return 0;
  return 1;}
static void rec(int t,int prev){
  if(found) return;
  if(t==k-1){ E[k]=n; if(mono(prev,n,t) && conds() && valid()) found=1; return; }
  for(int e=prev;e<=n;e++){
    if(e>prev && !mono(prev,e,t)) break;
    if(e==p[n-1]) continue;
    E[t+1]=e; rec(t+1,e); if(found) return;
  }}
long cnt;
static void perm(int d, int used){
  if(d==n){ memset(h,0,sizeof h); for(int i=0;i<n-1;i++) h[p[i]]=p[i+1]; h[p[n-1]]=0;
    for(int i=0;i<n;i++) pos[p[i]]=i+1; found=0; E[0]=0; rec(0,0); cnt+=found; return; }
  for(int v=1;v<=n;v++) if(!(used>>v&1)){ p[d]=v; perm(d+1,used|1<<v); } }
int main(int c,char**v){ n=atoi(v[1]); strcpy(sg,v[2]); k=strlen(sg); cnt=0; perm(0,0); printf("%d %s %ld\n",n,sg,cnt); }
