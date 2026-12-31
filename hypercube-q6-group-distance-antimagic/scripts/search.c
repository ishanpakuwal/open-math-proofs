#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define D 6
#define N 64
int l[N];
int score(){int w,cnt[N]={0},s=0;for(int x=0;x<N;x++){w=0;for(int i=0;i<D;i++)w^=l[x^(1<<i)];if(cnt[w]++==0)s++;}return s;}
int main(int c,char**v){srand(atoi(v[1]));for(long run=0;run<100000;run++){for(int i=0;i<N;i++)l[i]=i;for(int i=N-1;i>0;i--){int j=rand()%(i+1);int t=l[i];l[i]=l[j];l[j]=t;}
 int s=score();double T=2.0;for(long it=0;it<200000;it++){int a=rand()%N,b=rand()%N;int t=l[a];l[a]=l[b];l[b]=t;int s2=score();if(s2>=s||exp((s2-s)/T)>rand()/(double)RAND_MAX)s=s2;else{t=l[a];l[a]=l[b];l[b]=t;}T*=0.99997;if(s==N){printf("FOUND run %ld:",run);for(int i=0;i<N;i++)printf(" %d",l[i]);printf("\n");return 0;}}
 fprintf(stderr,"run %ld best end %d\n",run,s);}}
