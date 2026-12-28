#include <stdio.h>
#include <stdlib.h>
int A,B; int u1[10][10],u2[10][10];
int rounds(int print){
  int s1=(1<<A)-1,s2=(1<<B)-1,r=0;
  while(1){
    int best=1<<30,n1=0,reg1[10];
    for(int i=0;i<A;i++) if(s1>>i&1){ int R=-1<<30;
      for(int j=0;j<B;j++) if(s2>>j&1){ int m=-1<<30; for(int k=0;k<A;k++) if(s1>>k&1 && u1[k][j]>m) m=u1[k][j]; if(m-u1[i][j]>R) R=m-u1[i][j]; }
      reg1[i]=R; if(R<best) best=R; }
    for(int i=0;i<A;i++) if((s1>>i&1) && reg1[i]==best) n1|=1<<i;
    int best2=1<<30,n2=0,reg2[10];
    for(int j=0;j<B;j++) if(s2>>j&1){ int R=-1<<30;
      for(int i=0;i<A;i++) if(s1>>i&1){ int m=-1<<30; for(int k=0;k<B;k++) if(s2>>k&1 && u2[i][k]>m) m=u2[i][k]; if(m-u2[i][j]>R) R=m-u2[i][j]; }
      reg2[j]=R; if(R<best2) best2=R; }
    for(int j=0;j<B;j++) if((s2>>j&1) && reg2[j]==best2) n2|=1<<j;
    if(n1==s1&&n2==s2) return r;
    if(print) printf("round %d: %x %x -> %x %x\n",r+1,s1,s2,n1,n2);
    s1=n1;s2=n2;r++;
  }
}
int main(int argc,char**argv){
  A=atoi(argv[1]);B=atoi(argv[2]); int V=atoi(argv[3]); long T=atol(argv[4]); srand(atoi(argv[5]));
  int target=A+B-2, best=0;
  for(int i=0;i<A;i++)for(int j=0;j<B;j++){u1[i][j]=rand()%V;u2[i][j]=rand()%V;}
  int cur=rounds(0);
  for(long t=0;t<T;t++){
    int i=rand()%A,j=rand()%B,w=rand()%2,old=w?u1[i][j]:u2[i][j];
    if(w)u1[i][j]=rand()%V; else u2[i][j]=rand()%V;
    int r=rounds(0);
    if(r>=cur || rand()%20==0){cur=r;} else { if(w)u1[i][j]=old; else u2[i][j]=old; }
    if(cur>best){best=cur; printf("best %d (A+B-2=%d)\n",best,target); fflush(stdout);
      if(best>=atoi(argv[6])){ for(int a=0;a<A;a++){for(int b=0;b<B;b++)printf("(%d,%d) ",u1[a][b],u2[a][b]);printf("\n");} rounds(1); return 0;} }
  }
}
