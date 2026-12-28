#include <stdio.h>
#include <stdlib.h>
int m,N,V[64]; unsigned long long badm[64][64]; int miss[64][64][64]; // miss pattern index or -1 (ordered a,b,c)
long long cnt=0,surv=0; int P[5]={0,6,5,3,7};
int R[64],nr;
int has(int a,int b,int c){int h=0;for(int j=0;j<m;j++)h|=1<<(((V[a]>>j&1)<<2)|((V[b]>>j&1)<<1)|(V[c]>>j&1));return h;}
// test column given as function values t[i] for i in R index
int creates(int *t){ // does t (values on rows R[0..nr-1]) avoid being a column and avoid F? return 1 if "ok for saturation" (is column or creates F)
  for(int j=0;j<m;j++){int eq=1;for(int i=0;i<nr;i++) if(t[i]!=(V[R[i]]>>j&1)){eq=0;break;} if(eq) return 1;}
  for(int x=0;x<nr;x++)for(int y=x+1;y<nr;y++)for(int z=y+1;z<nr;z++){int p=miss[R[x]][R[y]][R[z]]; if(p<0) continue;
     int tp=(t[x]<<2)|(t[y]<<1)|t[z]; if(tp==p) return 1;}
  return 0;
}
int check(){ // returns 1 if R passes distinct columns + empty + flips
  for(int j=0;j<m;j++)for(int k=j+1;k<m;k++){int d=0;for(int i=0;i<nr;i++) if((V[R[i]]>>j&1)!=(V[R[i]]>>k&1)){d=1;break;} if(!d) return 0;}
  int t[64]; for(int i=0;i<nr;i++)t[i]=0; if(!creates(t)) return 0;
  for(int v=0;v<nr;v++)for(int j=0;j<m;j++){for(int i=0;i<nr;i++)t[i]=V[R[i]]>>j&1; t[v]^=1; if(!creates(t)) return 0;}
  return 1;
}
void dfs(int start, unsigned long long allowed){
  cnt++;
  if(nr>=3 && check()){surv++; if(surv<5){printf("SURV");for(int i=0;i<nr;i++)printf(" %d",V[R[i]]);printf("\n");}}
  for(int i=start;i<N;i++) if(allowed>>i&1){
    unsigned long long al=allowed; for(int q=0;q<nr;q++) al&=~badm[i][R[q]];
    R[nr++]=i; dfs(i+1,al); nr--;
  }
}
int main(int c,char**v){m=atoi(v[1]);N=0;for(int x=1;x<(1<<m)-1;x++)V[N++]=x;
 for(int a=0;a<N;a++)for(int b=0;b<N;b++){badm[a][b]=0;for(int cc=0;cc<N;cc++){int h=has(a,b,cc);int nm=0,mp=-1;for(int t=0;t<5;t++) if(!(h>>P[t]&1)){nm++;mp=P[t];}
   if(nm==0 && a!=b && b!=cc && a!=cc) badm[a][b]|=1ULL<<cc; miss[a][b][cc]=(nm==1)?mp:-1;}}
 nr=0; dfs(0,(1ULL<<N)-1); printf("m=%d sets=%lld survivors=%lld\n",m,cnt,surv);}
