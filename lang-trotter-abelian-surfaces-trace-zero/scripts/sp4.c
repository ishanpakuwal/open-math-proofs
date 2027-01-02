// Enumerate Sp4(F_p) by BFS; count GSp4 elements with trace 0, singular ones (M^2 = mu I, tr 0),
// and check the singular criterion: tr(M X)=0 for all X in gsp4 <=> M^2 = mu I (given tr M = 0).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int p;
typedef struct {unsigned char a[16];} Mat;
static uint64_t key(const Mat*m){uint64_t k=0;for(int i=0;i<16;i++)k=k*p+m->a[i];return k;}
static void mul(const Mat*x,const Mat*y,Mat*z){for(int i=0;i<4;i++)for(int j=0;j<4;j++){int s=0;for(int k=0;k<4;k++)s+=x->a[i*4+k]*y->a[k*4+j];z->a[i*4+j]=s%p;}}
uint64_t *tab; size_t cap; Mat *list; size_t n=0;
static int insert(uint64_t k){size_t h=(k*0x9E3779B97F4A7C15ULL)>>20; h%=cap; while(tab[h]){if(tab[h]==k+1)return 0;h=(h+1)%cap;} tab[h]=k+1; return 1;}
int main(int argc,char**argv){p=atoi(argv[1]); size_t order=1; {long q=p; order=q*q*q*q*(q*q-1)*(q*q*q*q-1);} 
 cap=order*2+7; tab=calloc(cap,8); list=malloc(order*sizeof(Mat));
 // J = [[0,I],[-I,0]], basis e1,e2,f1,f2
 Mat gens[4]; memset(gens,0,sizeof gens);
 // transvection-type generators: [[I,S],[0,I]] S sym; [[I,0],[S,I]]; [[A,0],[0,A^-T]]
 for(int g=0;g<4;g++) for(int i=0;i<4;i++) gens[g].a[i*4+i]=1;
 gens[0].a[0*4+2]=1; // S=E11
 gens[1].a[2*4+0]=1; // lower E11
 gens[2].a[0*4+3]=1; gens[2].a[1*4+2]=1; // S = E12+E21
 // A = [[1,1],[0,1]] : A^-T = [[1,0],[-1,1]]
 gens[3].a[0*4+1]=1; gens[3].a[3*4+2]=p-1;
 Mat I; memset(&I,0,sizeof I); for(int i=0;i<4;i++)I.a[i*4+i]=1;
 insert(key(&I)); list[n++]=I;
 for(size_t i=0;i<n;i++) for(int g=0;g<4;g++){Mat z; mul(&list[i],&gens[g],&z); if(insert(key(&z))) list[n++]=z;}
 printf("p=%d |Sp4|=%zu expected %zu\n",p,n,order);
 // GSp4 = union over mu of Sp4 * diag(1,1,mu,mu)
 long long N0=0, S=0, Ssq=0, Snsq=0, bad=0, sing=0;
 int issq[64]={0}; for(int x=1;x<p;x++) issq[x*x%p]=1;
 for(int mu=1;mu<p;mu++){ for(size_t i=0;i<n;i++){ Mat M=list[i]; // multiply columns 3,4 by mu
   for(int r=0;r<4;r++){M.a[r*4+2]=M.a[r*4+2]*mu%p; M.a[r*4+3]=M.a[r*4+3]*mu%p;}
   int tr=(M.a[0]+M.a[5]+M.a[10]+M.a[15])%p; if(tr) continue; N0++;
   Mat M2; mul(&M,&M,&M2); int scal=1; for(int r=0;r<16;r++){int want=(r%5==0)?mu:0; if(M2.a[r]!=want){scal=0;break;}}
   // singular test: MJ antisymmetric
   int A[16]; for(int r=0;r<4;r++){ // (MJ)_{r,c}: J col c: J = [[0,I],[-I,0]] => (MJ)_{r,c} = c<2 ? -M[r][c+2] : M[r][c-2]
     for(int c=0;c<4;c++) A[r*4+c]= c<2 ? (p-M.a[r*4+c+2])%p : M.a[r*4+c-2]; }
   int anti=1; for(int r=0;r<4;r++)for(int c=0;c<4;c++) if((A[r*4+c]+A[c*4+r])%p){anti=0;}
   if(anti) sing++; if(anti!=scal) bad++;
   if(scal){S++; if(issq[mu])Ssq++; else Snsq++;}
 }}
 long long G=(long long)n*(p-1);
 printf("|GSp4|=%lld N0=%lld S=%lld (sq %lld, nonsq %lld) sing=%lld mismatch=%lld  pred S=(p-1)p^4=%lld\n",G,N0,S,Ssq,Snsq,sing,bad,(long long)(p-1)*p*p*p*p);
 return 0;}
