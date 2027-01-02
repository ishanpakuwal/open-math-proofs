// cyclic token systems: N=2m+1 tokens, positions Z_E, E=dN/2, each position 2 tokens,
// x-token steps m, r-token steps m+1. Meeting graph simple. Classify non-meeting graph.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int m,N,d,E;
int xs[200], rs[200]; // token in x-slot / r-slot of position j
int met[32][32], app[32];
long long sols=0; long long hist[64];
int entryx[200], entryr[200]; // token entering at j from wrap (x-type / r-type), -1 if none
void finish(){
  // check wrap consistency
  for(int j=0;j<E;j++){
    if(j+m>=E){ int t=j+m-E; if(entryx[t]!=xs[j]) return; }
    if(j+m+1>=E){ int t=j+m+1-E; if(entryr[t]!=rs[j]) return; }
  }
  for(int v=0;v<N;v++) if(app[v]!=d) return;
  sols++;
  // non-meeting graph: count triangles
  int tri=0;
  for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)
    if(!met[a][b]&&!met[a][c]&&!met[b][c]) tri++;
  hist[tri]++;
  if(sols<=3){ printf("sol tri=%d:",tri); for(int j=0;j<E;j++) printf(" %d%d",xs[j],rs[j]); printf("\n");}
}
void rec(int j){
  if(j==E){ finish(); return; }
  int A = (j-m>=0)? xs[j-m] : entryx[j];
  int B = (j-m-1>=0)? rs[j-m-1] : entryr[j];
  if(A==B || met[A][B]) return;
  if(app[A]>=d || app[B]>=d) return;
  met[A][B]=met[B][A]=1; app[A]++; app[B]++;
  xs[j]=A; rs[j]=B; rec(j+1);
  xs[j]=B; rs[j]=A; rec(j+1);
  met[A][B]=met[B][A]=0; app[A]--; app[B]--;
}
int main(int argc,char**argv){
  m=atoi(argv[1]); d=atoi(argv[2]); N=2*m+1; E=d*N/2;
  for(int j=0;j<E;j++){entryx[j]=entryr[j]=-1;}
  int lab=0;
  // entry slots: r-type for j<=m, x-type for j<=m-1; label in position order
  for(int j=0;j<=m;j++){ if(j<=m-1) entryx[j]=lab++; entryr[j]=lab++; }
  rec(0);
  printf("m=%d d=%d E=%d sols=%lld\n",m,d,E,sols);
  for(int i=0;i<64;i++) if(hist[i]) printf(" triangles %d: %lld\n",i,hist[i]);
}
