#include <stdio.h>
#include <stdlib.h>
// count perms of n avoiding T_m and 12..k (type 0) or 213..k (type 1), by generating left-to-right with pruning
int n,m,k; long long cnt[2];
int p[20], used[20];
// check T_m: exists a<b with p[a]>p[b] and >= m-2 entries before a with value < p[b]
// check 12..k / 213..k
int lis_end[20]; // not used
int containsT(int len){ // only check occurrences ending at position len-1 (b = len-1)
  int b=len-1;
  for(int a=0;a<b;a++) if(p[a]>p[b]){int c=0; for(int i=0;i<a;i++) if(p[i]<p[b]) c++; if(c>=m-2) return 1;}
  return 0;
}
// longest increasing subsequence ending at each pos
int L[20];
int contains12k(int len){ int b=len-1; L[b]=1; for(int i=0;i<b;i++) if(p[i]<p[b]&&L[i]+1>L[b]) L[b]=L[i]+1; return L[b]>=k; }
// 213..k ending at b: exists pattern 2 1 3 4..k: positions i<j<... with p_j<p_i, then increasing chain of length k-2 all > p_i starting after j, ending at b.
// M[b] = longest chain ending at b of form "21 then increasing" : M[b] = max( 2 + ... ) compute: D[b]= max over c<b, p[c]<p[b] of D[c]+1, and base: if exists i<j<b with p[j]<p[i]<p[b] -> 3 (pattern 213 ending at b)
int D[20];
int contains213k(int len){ int b=len-1; D[b]=0;
  for(int i=0;i<b;i++) for(int j=i+1;j<b;j++) if(p[j]<p[i]&&p[i]<p[b]) {D[b]=3; break;}
  for(int c=0;c<b;c++) if(p[c]<p[b]&&D[c]>0&&D[c]+1>D[b]) D[b]=D[c]+1;
  if(k==2) {for(int i=0;i<b;i++) if(p[i]>p[b]) return 1; return 0;}
  return D[b]>=k; }
// generation by values in relative order: insert positions? Simpler: generate permutations position by position choosing values from 1..n.
void gen(int len,int type){
  if(len==n){cnt[type]++;return;}
  for(int v=0;v<n;v++) if(!used[v]){p[len]=v;used[v]=1;
     if(!containsT(len+1) && !(type==0?contains12k(len+1):contains213k(len+1))) gen(len+1,type);
     used[v]=0;}
}
int main(int argc,char**argv){m=atoi(argv[1]);k=atoi(argv[2]);int N=atoi(argv[3]);
 for(n=1;n<=N;n++){cnt[0]=cnt[1]=0;gen(0,0);gen(0,1);printf("%lld/%lld%s ",cnt[0],cnt[1],cnt[0]==cnt[1]?"":"!!");fflush(stdout);}printf("\n");}
