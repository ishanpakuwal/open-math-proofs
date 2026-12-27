#include <stdio.h>
int main(){int p[8]={5,4,8,7,6,1,3,2},E[40][2],m=0;long long co[30]={0};
for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)if(p[i]>p[j]){E[m][0]=i;E[m][1]=j;m++;}
for(long mask=0;mask<(1L<<m);mask++){int succ[8]={0},ind[8]={0};
 for(int k=0;k<m;k++){int a=E[k][0],b=E[k][1]; if(mask>>k&1){succ[b]|=1<<a;ind[a]++;}else{succ[a]|=1<<b;ind[b]++;}}
 int done=0,c=0,prog=1; while(prog){prog=0;for(int u=0;u<8;u++)if(!(done>>u&1)&&ind[u]==0){done|=1<<u;c++;prog=1;for(int v=0;v<8;v++)if(succ[u]>>v&1)ind[v]--;}}
 if(c==8)co[__builtin_popcountl(mask)]++;}
for(int k=0;k<=m;k++)printf("%lld ",co[k]);printf("\n");}
