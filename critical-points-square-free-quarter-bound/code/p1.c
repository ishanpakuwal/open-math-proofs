#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N; char x[200]; char w[800]; long nodes;
int sqf_end(char*s,int len){for(int L=1;2*L<=len;L++){if(!memcmp(s+len-L,s+len-2*L,L)) return 0;} return 1;}
int sqf_all(char*s,int len){for(int e=2;e<=len;e++) if(!sqf_end(s,e)) return 0; return 1;}
int build(){int k=0; w[k++]=0; memcpy(w+k,x,N);k+=N; w[k++]=0;w[k++]=2; memcpy(w+k,x,N);k+=N; w[k++]=1;w[k++]=0; memcpy(w+k,x,N);k+=N; w[k++]=0;w[k++]=2; memcpy(w+k,x,N);k+=N; w[k++]=0; return k;}
char y[200];
int rec(int len){ nodes++;
  if(len==N){int k=build(); return sqf_all(w,k);}
  for(int a=0;a<3;a++){ x[len]=a; y[0]=0; memcpy(y+1,x,len+1); // 0x prefix square-free, also 1 0 x (from "10x") and "2x" 
    char z[210]; z[0]=1;z[1]=0; memcpy(z+2,x,len+1);
    if(sqf_end(z,len+3)) { if(rec(len+1)) return 1; } }
  return 0; }
int main(int c,char**v){ for(N=atoi(v[1]);N<=atoi(v[2]);N++){ nodes=0; int r=rec(0); printf("n=%d %s ",N,r?"YES":"NO"); if(r){for(int i=0;i<N;i++)putchar('0'+x[i]);} printf(" nodes=%ld\n",nodes); fflush(stdout);} }
