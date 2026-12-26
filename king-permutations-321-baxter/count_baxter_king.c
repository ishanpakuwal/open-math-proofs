#include <stdio.h>
#include <stdlib.h>
int n,p[20],used[20]; long cnt;
int baxter(){
  for(int j=0;j<n-1;j++){int a=p[j],b=p[j+1];
    if(a>b){int mn=99,mx=-1; for(int i=0;i<j;i++) if(p[i]>b&&p[i]<a&&p[i]<mn) mn=p[i]; for(int k=j+2;k<n;k++) if(p[k]>b&&p[k]<a&&p[k]>mx) mx=p[k]; if(mn<99&&mx>=0&&mn<mx) return 0;}
    else {int mx=-1,mn=99; for(int i=0;i<j;i++) if(p[i]>a&&p[i]<b&&p[i]>mx) mx=p[i]; for(int k=j+2;k<n;k++) if(p[k]>a&&p[k]<b&&p[k]<mn) mn=p[k]; if(mx>=0&&mn<99&&mx>mn) return 0;}
  }
  return 1;
}
void rec(int d){ if(d==n){ if(baxter()) cnt++; return;}
  for(int v=0;v<n;v++) if(!used[v] && (d==0 || abs(v-p[d-1])>1)){used[v]=1;p[d]=v;rec(d+1);used[v]=0;} }
int main(int c,char**v){ for(n=1;n<=atoi(v[1]);n++){cnt=0;rec(0);printf("%d %ld\n",n,cnt);fflush(stdout);} }
