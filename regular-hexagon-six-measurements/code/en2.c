/* Independent re-enumeration: own measurement list, own analytic gradients, Gram-Schmidt rank
   against the trivial motions in R^12, own symmetry canonicalisation (minimal 128-bit mask). */
#include <stdio.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
typedef struct {int t,a,b,c,d;} Meas;  /* t: 0 dist(a,b); 1 angle apex a between b,c; 2 lines ab, cd */
Meas ms[200]; int nm=0; double gr[200][12]; double px[6],py[6];
int same(Meas x, Meas y){return memcmp(&x,&y,sizeof x)==0;}
Meas normm(Meas m){int t;
 if(m.t==0){if(m.a>m.b){t=m.a;m.a=m.b;m.b=t;}}
 else if(m.t==1){if(m.b>m.c){t=m.b;m.b=m.c;m.c=t;}}
 else{ if(m.a>m.b){t=m.a;m.a=m.b;m.b=t;} if(m.c>m.d){t=m.c;m.c=m.d;m.d=t;}
   if(m.a>m.c||(m.a==m.c&&m.b>m.d)){t=m.a;m.a=m.c;m.c=t;t=m.b;m.b=m.d;m.d=t;} }
 return m;}
int findm(Meas m){m=normm(m);for(int i=0;i<nm;i++)if(same(ms[i],m))return i;return -1;}
void argg(int from,int to,double s,double*g){ /* gradient of s*arg(p_to - p_from) */
 double ux=px[to]-px[from],uy=py[to]-py[from],q=ux*ux+uy*uy;
 g[2*to]+=s*(-uy/q); g[2*to+1]+=s*(ux/q); g[2*from]-=s*(-uy/q); g[2*from+1]-=s*(ux/q);}
int main(){
 for(int k=0;k<6;k++){px[k]=cos(M_PI*k/3);py[k]=sin(M_PI*k/3);}
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++){Meas m={0,a,b,0,0};ms[nm++]=m;}
 for(int a=0;a<6;a++)for(int b=0;b<6;b++)for(int c=b+1;c<6;c++)if(b!=a&&c!=a){Meas m={1,a,b,c,0};ms[nm++]=m;}
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)for(int c=0;c<6;c++)for(int d=c+1;d<6;d++){
   if(a==c||a==d||b==c||b==d)continue; if(a>c||(a==c&&b>d))continue; Meas m={2,a,b,c,d};ms[nm++]=m;}
 printf("measurements %d\n",nm);
 for(int i=0;i<nm;i++){Meas m=ms[i];double*g=gr[i];memset(g,0,sizeof gr[i]);
  if(m.t==0){double ux=px[m.a]-px[m.b],uy=py[m.a]-py[m.b],l=sqrt(ux*ux+uy*uy);
    g[2*m.a]=ux/l;g[2*m.a+1]=uy/l;g[2*m.b]=-ux/l;g[2*m.b+1]=-uy/l;}
  else if(m.t==1){argg(m.a,m.c,1,g);argg(m.a,m.b,-1,g);}   /* sign irrelevant for rank */
  else {argg(m.a,m.b,1,g);argg(m.c,m.d,-1,g);} }
 /* symmetry permutations */
 int perm[12][200];
 for(int r=0;r<2;r++)for(int k=0;k<6;k++){int gi=r*6+k;
  for(int i=0;i<nm;i++){Meas m=ms[i];int*v[4]={&m.a,&m.b,&m.c,&m.d};int cnt=m.t==0?2:(m.t==1?3:4);
   for(int j=0;j<cnt;j++){int x=*v[j];*v[j]=(((r?-x:x)+k)%6+6)%6;}
   perm[gi][i]=findm(m); if(perm[gi][i]<0){printf("perm fail\n");return 1;}}}
 /* trivial motions, orthonormalised */
 double T[3][12];for(int k=0;k<6;k++){T[0][2*k]=1;T[0][2*k+1]=0;T[1][2*k]=0;T[1][2*k+1]=1;T[2][2*k]=-py[k];T[2][2*k+1]=px[k];}
 for(int a=0;a<3;a++){for(int b=0;b<a;b++){double s=0;for(int k=0;k<12;k++)s+=T[a][k]*T[b][k];for(int k=0;k<12;k++)T[a][k]-=s*T[b][k];}
   double n=0;for(int k=0;k<12;k++)n+=T[a][k]*T[a][k];n=sqrt(n);for(int k=0;k<12;k++)T[a][k]/=n;}
 /* project gradients off trivial motions once */
 for(int i=0;i<nm;i++)for(int a=0;a<3;a++){double s=0;for(int k=0;k<12;k++)s+=gr[i][k]*T[a][k];for(int k=0;k<12;k++)gr[i][k]-=s*T[a][k];}
 int dist[200],pts[200];for(int i=0;i<nm;i++){dist[i]=ms[i].t==0;Meas m=ms[i];pts[i]=(1<<m.a)|(1<<m.b)|(m.t>=1?1<<m.c:0)|(m.t==2?1<<m.d:0);}
 long tot=0,triv=0,full=0,dep=0,depcl=0; double minnorm=1e9,maxsmall=0;
 int id[6];
 for(id[0]=0;id[0]<nm;id[0]++)for(id[1]=id[0]+1;id[1]<nm;id[1]++)for(id[2]=id[1]+1;id[2]<nm;id[2]++)
 for(id[3]=id[2]+1;id[3]<nm;id[3]++)for(id[4]=id[3]+1;id[4]<nm;id[4]++)for(id[5]=id[4]+1;id[5]<nm;id[5]++){
  tot++; int hasd=0,cnt[6]={0};
  for(int r=0;r<6;r++){hasd|=dist[id[r]];for(int p=0;p<6;p++)if(pts[id[r]]>>p&1)cnt[p]++;}
  int ok=hasd;for(int p=0;p<6;p++)if(cnt[p]<2)ok=0; if(!ok){triv++;continue;}
  /* modified Gram-Schmidt, keeping residual norms */
  double Q[6][12];int rk=0;
  for(int r=0;r<6;r++){double v[12];memcpy(v,gr[id[r]],sizeof v);
    for(int pass=0;pass<2;pass++)for(int q=0;q<rk;q++){double s=0;for(int k=0;k<12;k++)s+=v[k]*Q[q][k];for(int k=0;k<12;k++)v[k]-=s*Q[q][k];}
    double n=0;for(int k=0;k<12;k++)n+=v[k]*v[k];n=sqrt(n);
    if(n>1e-8){ if(n<minnorm)minnorm=n; for(int k=0;k<12;k++)Q[rk][k]=v[k]/n; rk++;} else if(n>maxsmall)maxsmall=n;}
  if(rk==6){full++;continue;}
  dep++;
  uint64_t lo=0,hi=0;for(int r=0;r<6;r++){if(id[r]<64)lo|=1ULL<<id[r];else hi|=1ULL<<(id[r]-64);}
  int canon=1;
  for(int g=1;g<12&&canon;g++){uint64_t l2=0,h2=0;for(int r=0;r<6;r++){int j=perm[g][id[r]];if(j<64)l2|=1ULL<<j;else h2|=1ULL<<(j-64);}
    if(h2<hi||(h2==hi&&l2<lo))canon=0;}
  depcl+=canon;
 }
 printf("total %ld trivial %ld fullrank %ld dependent %ld classes %ld (min kept residual %.3g, max dropped %.3g)\n",tot,triv,full,dep,depcl,minnorm,maxsmall);}
