// read graph6; keep Ore (nonadjacent sum>=n+1); for each S (even, nonempty, containing an adjacent pair with sum<=n)
// decide existence of spanning tree with deg 1/3 on S, 2 off S.  Memoised search over (reached set, open stubs).
#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int n; U A[16]; U S; 
unordered_set<unsigned long long> dead; 
// grow tree: active queue. state: used vertices, set of vertices awaiting expansion. Expand lowest awaiting vertex v: choose its children set.
bool rec(U used,U act){ U full=(1u<<n)-1; if(!act) return used==full;
 unsigned long long key=((unsigned long long)used<<32)|act; if(dead.count(key))return false;
 int v=__builtin_ctz(act); U ra=act&(act-1); U fr=A[v]&~used;
 auto go=[&](U c){return rec(used|c,ra|c);};
 if(S>>v&1){ // children 0 or 2
  for(U x=fr;x;x&=x-1)for(U y=x&(x-1);y;y&=y-1){ if(go((x&-x)|(y&-y)))return true;}
  if(go(0))return true;
 } else for(U x=fr;x;x&=x-1) if(go(x&-x))return true;
 dead.insert(key); return false;}
bool solve(){ dead.clear(); // root at a leaf in S: try each s in S as leaf root with one child
 for(U s=S;s;s&=s-1){int r=__builtin_ctz(s); dead.clear();
  for(U x=A[r];x;x&=x-1){U c=x&-x; if(rec((1u<<r)|c,c))return true;}}
 return false;}
int main(){string g; long ng=0,ns=0,bad=0; while(cin>>g){n=g[0]-63; memset(A,0,sizeof A);int k=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++) if((g[1+k/6]-63)>>(5-k%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}
 bool ok=true;vector<U>bp; for(int i=0;i<n&&ok;i++)for(int j=i+1;j<n;j++){int s=__builtin_popcount(A[i])+__builtin_popcount(A[j]); bool e=A[i]>>j&1; if(!e&&s<n+1){ok=false;break;} if(e&&s<=n)bp.push_back((1u<<i)|(1u<<j));}
 if(!ok||bp.empty())continue; ng++;
 for(S=1;S<(1u<<n);S++){ if(__builtin_popcount(S)&1)continue; bool h=false; for(U b:bp)if((S&b)==b){h=true;break;} if(!h)continue; ns++; if(!solve()){bad++; if(bad<40)cout<<"FAIL "<<g<<" S="<<S<<"\n";}}}
 cout<<"graphs "<<ng<<" pairs "<<ns<<" fail "<<bad<<"\n";}
