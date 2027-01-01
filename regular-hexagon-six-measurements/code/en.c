#include <stdio.h>
#include <math.h>
#include <string.h>
#define N 120
double G[N][9]; int isd[N],msk[N],perm[12][N];
double minacc=1e9, maxrej=0;
int rank6(int*id){double A[6][9];for(int r=0;r<6;r++)memcpy(A[r],G[id[r]],sizeof(A[r]));
 int rk=0; int used[9]={0};
 for(int step=0;step<6;step++){ // full pivoting among remaining rows rk..5 and unused cols
  int pr=-1,pc=-1;double best=0;
  for(int r=rk;r<6;r++)for(int c=0;c<9;c++)if(!used[c]&&fabs(A[r][c])>best){best=fabs(A[r][c]);pr=r;pc=c;}
  if(best<1e-7){ if(best>maxrej)maxrej=best; break;}
  if(best<minacc)minacc=best;
  double t[9];memcpy(t,A[pr],sizeof t);memcpy(A[pr],A[rk],sizeof t);memcpy(A[rk],t,sizeof t);used[pc]=1;
  for(int r=rk+1;r<6;r++){double f=A[r][pc]/A[rk][pc];for(int k=0;k<9;k++)A[r][k]-=f*A[rk][k];}
  rk++;}
 return rk;}
int canon(int*id){ // is id lexicographically minimal among images
 for(int g=1;g<12;g++){int im[6];for(int r=0;r<6;r++)im[r]=perm[g][id[r]];
  for(int a=1;a<6;a++){int v=im[a],b=a-1;while(b>=0&&im[b]>v){im[b+1]=im[b];b--;}im[b+1]=v;}
  for(int r=0;r<6;r++){if(im[r]<id[r])return 0; if(im[r]>id[r])break;}}
 return 1;}
int main(){FILE*f=fopen("g.txt","r");for(int i=0;i<N;i++){if(fscanf(f,"%d %d",&isd[i],&msk[i])!=2)return 1;for(int k=0;k<9;k++)if(fscanf(f,"%lf",&G[i][k])!=1)return 1;}
 for(int g=0;g<12;g++)for(int i=0;i<N;i++)if(fscanf(f,"%d",&perm[g][i])!=1)return 1;
 long tot=0,triv=0,r6=0,dep=0,depc=0; int id[6];
 FILE*o=fopen("dep_canon.txt","w");
 for(id[0]=0;id[0]<N;id[0]++)for(id[1]=id[0]+1;id[1]<N;id[1]++)for(id[2]=id[1]+1;id[2]<N;id[2]++)
 for(id[3]=id[2]+1;id[3]<N;id[3]++)for(id[4]=id[3]+1;id[4]<N;id[4]++)for(id[5]=id[4]+1;id[5]<N;id[5]++){
  tot++;
  int anyd=isd[id[0]]|isd[id[1]]|isd[id[2]]|isd[id[3]]|isd[id[4]]|isd[id[5]];
  int c[6]={0};for(int r=0;r<6;r++)for(int p=0;p<6;p++)if(msk[id[r]]>>p&1)c[p]++;
  int ok=anyd;for(int p=0;p<6;p++)if(c[p]<2)ok=0;
  if(!ok){triv++;continue;}
  if(rank6(id)==6){r6++;continue;}
  dep++; if(canon(id)){depc++;fprintf(o,"%d %d %d %d %d %d\n",id[0],id[1],id[2],id[3],id[4],id[5]);}
 }
 fclose(o);
 printf("total %ld trivial %ld rank6 %ld dependent %ld dependent_classes %ld minaccepted %.3g maxrejected %.3g\n",tot,triv,r6,dep,depc,minacc,maxrej);}
