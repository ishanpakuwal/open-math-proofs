// existence of edge ordering of K_s(n) with every m consecutive edges a matching (cyclic if cyc)
#include <stdio.h>
#include <stdlib.h>
int s,n,m,cyc,V,E; int eu[400],ev[400],used[400],seq[400]; long nodes=0;
int ok(int k,int e){ // placing e at position k
  for(int j=k-1;j>=0&&j>k-m;j--){int f=seq[j]; if(eu[f]==eu[e]||eu[f]==ev[e]||ev[f]==eu[e]||ev[f]==ev[e])return 0;}
  if(cyc&&k>=E-m+1){ for(int j=0;j<=k+m-1-E;j++){int f=seq[j]; if(eu[f]==eu[e]||eu[f]==ev[e]||ev[f]==eu[e]||ev[f]==ev[e])return 0;}}
  return 1;}
int dfs(int k){ if(k==E)return 1; if(++nodes>200000000L)return -1;
  for(int e=0;e<E;e++) if(!used[e]&&ok(k,e)){used[e]=1;seq[k]=e;int r=dfs(k+1); if(r)return r; used[e]=0;}
  return 0;}
int main(int c,char**a){s=atoi(a[1]);n=atoi(a[2]);m=atoi(a[3]);cyc=atoi(a[4]);V=s*n;E=0;
 for(int u=0;u<V;u++)for(int v=u+1;v<V;v++) if(u/n!=v/n){eu[E]=u;ev[E]=v;E++;}
 // symmetry: first edge fixed
 used[0]=1;seq[0]=0; int r=dfs(1); printf("s=%d n=%d m=%d cyc=%d E=%d -> %d nodes=%ld\n",s,n,m,cyc,E,r,nodes);}
