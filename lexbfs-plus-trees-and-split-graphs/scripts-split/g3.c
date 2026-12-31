#include <stdio.h>
#include <string.h>
// vertices: x=0 a=1 b=2 c=3 e=4 f=5 d=6 z=7 y=8
int n=9; unsigned adjm[9];
int s1[9]={0,2,1,3,4,5,6,7,8}, s2[9]={8,5,4,1,3,6,2,0,7}, s3[9]={7,6,3,4,1,2,5,8,0};
static int check(const int*sig,const int*want){
  int pos[9]; for(int i=0;i<n;i++)pos[sig[i]]=i;
  unsigned lab[9]={0}; int rem=(1<<9)-1;
  for(int s=0;s<n;s++){int b=-1;for(int v=0;v<n;v++)if(rem>>v&1){ if(b<0||lab[v]>lab[b]||(lab[v]==lab[b]&&pos[v]>pos[b]))b=v;}
    if(b!=want[s])return 0; rem&=~(1<<b); for(int w=0;w<n;w++)if((rem>>w&1)&&(adjm[b]>>w&1))lab[w]|=1u<<(n-s);}
  return 1;}
int main(){ long long found=0, tested=0;
  for(unsigned Kset=1;Kset<(1u<<9);Kset++){ int K[9],I[9],nk=0,ni=0; for(int v=0;v<9;v++){if(Kset>>v&1)K[nk++]=v; else I[ni++]=v;}
    int nb=nk*ni; for(unsigned long long e=0;e<(1ull<<nb);e++){
      for(int v=0;v<9;v++)adjm[v]=0;
      for(int i=0;i<nk;i++)for(int j=0;j<nk;j++)if(i!=j)adjm[K[i]]|=1u<<K[j];
      for(int t=0;t<nb;t++)if(e>>t&1){int a=K[t/ni],b=I[t%ni];adjm[a]|=1u<<b;adjm[b]|=1u<<a;}
      tested++;
      if(check(s1,s2)&&check(s2,s3)&&check(s3,s1)){found++; if(found<5){printf("K=%x:",Kset); for(int v=0;v<9;v++)printf(" %x",adjm[v]); printf("\n");}}
    }}
  printf("tested %lld found %lld\n",tested,found);}
