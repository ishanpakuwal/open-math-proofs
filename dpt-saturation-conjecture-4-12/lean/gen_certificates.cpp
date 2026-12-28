// prototype of the Lean checker: canonical starts, certificate generation
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
int m,K; const int PPm=(1<<0)|(1<<3)|(1<<5)|(1<<6)|(1<<7);
long long work=0,nodes=0;
int pres(int a,int b,int c){int s=0;for(int j=0;j<m;j++)s|=1<<((a>>j&1)|(b>>j&1)<<1|(c>>j&1)<<2);return s;}
bool fullF(int a,int b,int c){return (pres(a,b,c)&PPm)==PPm;}
bool wit(int v,int x,int y,int j){int t=((v>>j&1)^1)|(x>>j&1)<<1|(y>>j&1)<<2; int s=pres(v,x,y)&PPm;
  return (PPm>>t&1) && !(s>>t&1) && ((s|(1<<t))==PPm);}
bool ffree(U R){vector<int> r;for(int i=0;i<K;i++)if(R>>i&1)r.push_back(i);
  for(size_t a=0;a<r.size();a++)for(size_t b=a+1;b<r.size();b++)for(size_t c=b+1;c<r.size();c++)if(fullF(r[a],r[b],r[c]))return false;return true;}
U prune(U R,U C){U out=0;for(int c=0;c<K;c++)if(C>>c&1){bool keep=true; if(!(R>>c&1)){for(int x=0;x<K&&keep;x++)if(R>>x&1)for(int y=x+1;y<K;y++)if((R>>y&1)&&fullF(c,x,y)){keep=false;break;}} if(keep)out|=1ULL<<c;}return out;}
vector<pair<U,U>> children(U R,U C,int v,int j){vector<pair<U,U>> o;
  for(int k=0;k<m;k++)if(k!=j && ((v>>j^v>>k)&1)){U nc=0;for(int w=0;w<K;w++)if((C>>w&1)&&(w==v||!((w>>j^w>>k)&1)))nc|=1ULL<<w; if((R&nc)==R)o.push_back({R,nc});}
  for(int x=0;x<K;x++)if((C>>x&1)&&x!=v)for(int y=x+1;y<K;y++)if((C>>y&1)&&y!=v){work++; if(wit(v,x,y,j)){U R2=R|1ULL<<x|1ULL<<y; if(!ffree(R2))continue; U C2=prune(R2,C); if((R2&C2)!=R2)continue; o.push_back({R2,C2});}}
  return o;}
string cert; struct Pc{int u,v,w; string c;}; vector<Pc> pieces;
bool rec(U R,U C,int depth){nodes++; if(depth>40)return false;
  int bv=-1,bj=-1; vector<pair<U,U>> best; bool have=false;
  for(int v=0;v<K;v++)if(R>>v&1)for(int j=0;j<m;j++){auto o=children(R,C,v,j); bool self=false; for(auto&c:o) if(c.first==R&&c.second==C) self=true; if(self) continue; if(!have||o.size()<best.size()){have=true;best=o;bv=v;bj=j;} if(best.empty())break;}
  // note: must pick a condition whose children are all strictly 'smaller'; avoid self-loop
  if(!have) return false;
  cert+="("+to_string(bv)+","+to_string(bj)+"),";
  for(auto&c:best) if(!rec(c.first,c.second,depth+1)) return false;
  return true;}
int main(int argc,char**argv){m=atoi(argv[1]);K=1<<m;U all=0;for(int i=1;i<K-1;i++)all|=1ULL<<i;
 int cnt=0; bool okall=true;
 for(int u=0;u<K;u++) if((u&15)==11) for(int v=0;v<K;v++) if((v&15)==13) for(int w=0;w<K;w++) if((w&15)==14){
   bool ok=true; for(int j=0;j<m;j++) if(!((u>>j&1)|(v>>j&1)|(w>>j&1))) ok=false; if(!ok) continue;
   cnt++; U R=(1ULL<<u)|(1ULL<<v)|(1ULL<<w);
   U C=prune(R,all); if((R&C)!=R){printf("start not inside C\n");continue;}
   size_t c0=cert.size(); bool r=rec(R,C,0); string piece=cert.substr(c0); cert.resize(c0); if(!piece.empty()) piece.pop_back(); pieces.push_back({u,v,w,piece}); if(!r){okall=false;printf("FAIL start %d %d %d\n",u,v,w);} }
 printf("m=%d starts=%d ok=%d nodes=%lld pairwork=%lld\n",m,cnt,okall,nodes,work);
 FILE*f=fopen(("certs"+to_string(m)+".txt").c_str(),"w"); for(auto&p:pieces) fprintf(f,"%d %d %d %s\n",p.u,p.v,p.w,p.c.c_str()); fclose(f);}
