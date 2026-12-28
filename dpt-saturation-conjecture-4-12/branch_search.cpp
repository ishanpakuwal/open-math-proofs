// independent check of the finite step by a branching search: rows are m-bit vectors
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
int m,K; // K=2^m
int pat(int a,int b,int c){ // set of traces present as 8-bit mask
  int s=0;for(int j=0;j<m;j++)s|=1<<((a>>j&1)|(b>>j&1)<<1|(c>>j&1)<<2);return s;}
const int P=(1<<0)|(1<<3)|(1<<5)|(1<<6)|(1<<7);
static unsigned char pt[64][64][64];
unordered_set<string> seen; long nodes=0,found=0; size_t maxd=0;
struct St{U R,C;};
void add(St&s,int r,bool&ok){ if(s.R>>r&1)return; if(!(s.C>>r&1)){ok=false;return;}
  vector<int> v;for(int i=0;i<K;i++)if(s.R>>i&1)v.push_back(i);
  for(size_t i=0;i<v.size();i++)for(size_t j=0;j<i;j++)if((pt[r][v[i]][v[j]]&P)==P){ok=false;return;}
  s.R|=1ull<<r;
  U C=s.C;for(int c=0;c<K;c++)if((C>>c&1)&&!(s.R>>c&1))for(int x:v)if((pt[r][x][c]&P)==P){C&=~(1ull<<c);break;}
  s.C=C;}
bool wit(int v,int a,int b,int j){int s=pt[v][a][b]&P;int t=((v>>j&1)^1)|(a>>j&1)<<1|(b>>j&1)<<2;return __builtin_popcount(s)==4&&(P>>t&1)&&!(s>>t&1);}
void rec(St s){ string k((char*)&s,16); if(!seen.insert(k).second)return; nodes++;
  vector<int> R,C;for(int i=0;i<K;i++){if(s.R>>i&1)R.push_back(i);if(s.C>>i&1)C.push_back(i);}
  maxd=max(maxd,R.size());
  vector<St> best;bool have=false;
  for(int v:R)for(int j=0;j<m;j++){
    bool ok=false;for(size_t x=0;x<R.size()&&!ok;x++)for(size_t y=0;y<x&&!ok;y++)if(R[x]!=v&&R[y]!=v&&wit(v,R[x],R[y],j))ok=true;
    // twin already forced: every candidate row other than v agrees on j,k, and v differs
    for(int k2=0;k2<m&&!ok;k2++)if(k2!=j&&((v>>j^v>>k2)&1)){bool all=true;for(int c:C)if(c!=v&&((c>>j^c>>k2)&1)){all=false;break;}if(all)ok=true;}
    if(ok)continue;
    vector<St> o;
    for(int k2=0;k2<m;k2++)if(k2!=j&&((v>>j^v>>k2)&1)){U nc=0;bool g=true;for(int r:R)if(r!=v&&((r>>j^r>>k2)&1))g=false;if(!g)continue;
      for(int c:C)if(c==v||!((c>>j^c>>k2)&1))nc|=1ull<<c;o.push_back({s.R,nc});}
    for(size_t x=0;x<C.size();x++)for(size_t y=0;y<x;y++)if(C[x]!=v&&C[y]!=v&&wit(v,C[x],C[y],j)){St t=s;bool g=true;add(t,C[x],g);if(g)add(t,C[y],g);if(g)o.push_back(t);}
    if(!have||o.size()<best.size()){have=true;best=o;}
    if(best.empty())return;
  }
  if(!have){found++;if(found<4){printf("  passes:");for(int r:R)printf(" %d",r);puts("");}return;}
  for(auto&t:best)rec(t);
}
int main(int c,char**v){m=atoi(v[1]);K=1<<m;for(int a=0;a<K;a++)for(int b=0;b<K;b++)for(int d=0;d<K;d++)pt[a][b][d]=pat(a,b,d);
  U all=0;for(int i=1;i<K-1;i++)all|=1ull<<i;
  // case A: no empty column; empty test => triple with 110,101,011,111 and no 000. (empty column case is the hand proof)
  set<vector<int>> st;
  int need=P&~1;
  for(int a=1;a<K-1;a++)for(int b=1;b<a;b++)for(int d=1;d<b;d++)if((pt[a][b][d]&P)==need){
    // up to column permutation
    vector<int> best;vector<int> p(m);iota(p.begin(),p.end(),0);
    do{vector<int> w;for(int r:{a,b,d}){int x=0;for(int j=0;j<m;j++)x|=(r>>p[j]&1)<<j;w.push_back(x);}sort(w.begin(),w.end());if(best.empty()||w<best)best=w;}while(next_permutation(p.begin(),p.end()));
    st.insert(best);}
  printf("m=%d start triples up to symmetry %zu\n",m,st.size());
  for(auto&w:st){St s{0,all};bool g=true;for(int r:w)if(g)add(s,r,g);if(!g)continue;
    // simple and no empty column are not imposed further (weaker hypotheses)
    long n0=nodes;seen.clear();rec(s);printf(" start %d %d %d nodes %ld\n",w[0],w[1],w[2],nodes-n0);fflush(stdout);}
  printf("m=%d passing=%ld nodes=%ld max rows %zu\n",m,found,nodes,maxd);}
