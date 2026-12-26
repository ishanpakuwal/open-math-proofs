// Tests the theorem and the intermediate claims of the proof on all graphs read (graph6) with
// d(x)+d(y)>=n+1 for nonadjacent x,y. Claims are tested for EVERY z in S and x in N_S(z) (stronger than needed).
#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int n; U A[16]; unordered_set<unsigned long long> dead;
U Od,Req,Al; int leafz; // Od: degree 1/3; other vertices degree 2; Req must be covered; Al allowed; leafz: vertex forced to be a leaf (-1 none)
bool rec(U used,U act){ if(!act) return (Req&~used)==0;
 unsigned long long key=((unsigned long long)used<<32)|act; if(dead.count(key))return false;
 int v=__builtin_ctz(act); U ra=act&(act-1), fr=A[v]&Al&~used;
 auto go=[&](U c){return rec(used|c,ra|c);};
 if(Od>>v&1){ if(go(0))return true;
  if(v!=leafz) for(U x=fr;x;x&=x-1)for(U y=x&(x-1);y;y&=y-1) if(go((x&-x)|(y&-y)))return true;
 } else for(U x=fr;x;x&=x-1) if(go(x&-x))return true;
 dead.insert(key); return false;}
bool adm(U od,U req,U al,int lz){Od=od;Req=req;Al=al;leafz=lz;
 for(U s=od&al;s;s&=s-1){int r=__builtin_ctz(s);dead.clear(); for(U x=A[r]&al;x;x&=x-1){U c=x&-x; if(rec((1u<<r)|c,c))return true;}} return false;}
vector<U> endz; vector<char> pc; // endz[m]: endz of Hamilton paths of G[m]; pc: path cover number
void prep(){int N=1<<n; endz.assign(N,0); pc.assign(N,99); pc[0]=0;
 for(int m=1;m<N;m++){ if(!(m&(m-1)))endz[m]=m; else for(U x=m;x;x&=x-1){int v=__builtin_ctz(x); if(endz[m&~(1<<v)]&A[v])endz[m]|=1u<<v;}}
 for(int m=1;m<N;m++){U lo=m&-m, rest=m^lo; for(U s=rest;;s=(s-1)&rest){ if(endz[s|lo]) pc[m]=min<int>(pc[m],1+pc[rest^s]); if(!s)break;}}}
int main(int c,char**v){int stride=c>1?atoi(v[1]):1; string g; long ng=0,idx=0,cE1=0,c1=0,c2=0,cT=0,tight=0,bad=0; while(cin>>g){n=g[0]-63;memset(A,0,sizeof A);int k=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++) if((g[1+k/6]-63)>>(5-k%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}
 bool ok=true;for(int i=0;i<n&&ok;i++)for(int j=i+1;j<n;j++) if(!(A[i]>>j&1)&&__builtin_popcount(A[i])+__builtin_popcount(A[j])<n+1){ok=false;break;}
 if(!ok)continue; if(idx++%stride)continue; ng++; prep(); U F=(1u<<n)-1;
 for(U S=3;S<=F;S++){int s=__builtin_popcount(S); if(s&1||s<4)continue; U W=F&~S; int sg=s-2; bool lab=false;
  for(int z=0;z<n;z++)if(S>>z&1){ U W1=W|1u<<z; int t=pc[W1];
   if(pc[W]<=1){ c2++; if(!adm(S,W|1u<<z,F,z)){bad++;cout<<"C2 "<<g<<" "<<S<<" "<<z<<"\n";} continue;}
   if(t>=2&&sg==t){tight++; if(!lab){lab=true;cT++; if(!adm(S,F,F,-1)){bad++;cout<<"TH "<<g<<" "<<S<<"\n";}} continue;}
   for(U x=A[z]&S;x;x&=x-1){U xb=x&-x; (t==1?c1:cE1)++; if(!adm(S&~xb&~(1u<<z),W1,F&~xb,-1)){bad++;cout<<"C"<<(t==1?"1 ":"E ")<<g<<" "<<S<<" "<<z<<" "<<__builtin_ctz(xb)<<"\n";}}
  }}}
 cout<<"graphs "<<ng<<" claimE "<<cE1<<" claim_t1 "<<c1<<" claim_leaf "<<c2<<" tight(S,z) "<<tight<<" tightS "<<cT<<" FAIL "<<bad<<"\n";}
