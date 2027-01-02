#include <stdio.h>
#include <stdlib.h>
// m[t][u] = #{A in M2(Z/2^k): tr=t, det=u}
int main(int argc,char**argv){
  int k=atoi(argv[1]); int M=1<<k; long *m=calloc((long)M*M,sizeof(long));
  for(int x=0;x<M;x++)for(int w=0;w<M;w++)for(int y=0;y<M;y++)for(int z=0;z<M;z++){
    int t=(x+w)&(M-1); int u=((long)x*w-(long)y*z)&(M-1); m[(long)t*M+u]++;}
  int pairs[][2]={{2,4},{2,8},{6,4},{2,0},{2,6},{2,10},{2,14},{6,10},{2,30},{2,62},{2,-6},{10,22},{2,12}};
  for(int p=0;p<13;p++){
    int t1=((pairs[p][0]%M)+M)%M, t2=((pairs[p][1]%M)+M)%M;
    long double S=0; for(int u=1;u<M;u+=2) S+=(long double)m[(long)t1*M+u]*m[(long)t2*M+u];
    long double norm=1; for(int i=0;i<5*k-5;i++) norm*=2;
    printf("k=%d t=(%d,%d) S/2^(5k-5)=%.10Lf\n",k,pairs[p][0],pairs[p][1],S/norm);
  }
}
