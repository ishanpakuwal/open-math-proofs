#include <stdio.h>
#include <string.h>
#define N 400
static int G[N][N];
int main(){
  static char seen[2*N+5];
  for(int a=0;a<N;a++) for(int b=0;b<N;b++){
    if(b<a){G[a][b]=G[b][a];continue;}
    memset(seen,0,sizeof seen);
    // a<=b: moves to (a-k,b),(a,b-k),(a-i,b-j) 1<=j<=i<=a ; if a==b symmetric anyway
    for(int k=1;k<=a;k++) seen[G[a-k][b]]=1;
    for(int k=1;k<=b;k++){int y=b-k; seen[ y>=a? G[a][y]:G[y][a] ]=1;}
    for(int i=1;i<=a;i++) for(int j=1;j<=i;j++){int x=a-i,y=b-j; seen[x<=y?G[x][y]:G[y][x]]=1;}
    int g=0; while(seen[g]) g++; G[a][b]=g;
  }
  int bad23=0;
  for(int a=0;a<N;a++) for(int r=0;2*r<=a && a+r<N;r++){int e=(a==2&&r==0)?3:2*a+r; if(G[a][a+r]!=e) bad23++;}
  printf("conj23 failures up to %d: %d\n",N,bad23);
  int first=1;
  for(int a=4;3*a+2<N;a++) for(int r=2;r<=a+1&&3*a+r<N;r++) if(G[a][3*a+r]!=4*a+r-1){ if(first){printf("conj24 first failure a=%d r=%d G=%d expected %d\n",a,r,G[a][3*a+r],4*a+r-1);first=0;} }
  int ok=1; for(int a=4;a<35;a++) for(int r=2;r<=a+1;r++) if(G[a][3*a+r]!=4*a+r-1) ok=0;
  printf("conj24 holds for all 4<=a<=34: %d\n",ok);
  int cnt=0,tot=0; for(int a=4;3*a+a+1<N;a++) for(int r=2;r<=a+1;r++){tot++; if(G[a][3*a+r]!=4*a+r-1) cnt++;}
  printf("conj24 failures among a with 4a+1<N: %d of %d\n",cnt,tot);
  for(int a=0;a<6;a++){for(int b=0;b<10;b++) printf("%d ",G[a][b]); printf("\n");}
  return 0;}
