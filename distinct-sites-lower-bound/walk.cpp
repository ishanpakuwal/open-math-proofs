// Random walk on the infinite tree covering the 3/7 network. Counts distinct sites directly;
// does not use the cavity equations.
// Node of type A: links A A B. Node of type B: links A B B B B B B.
#include <cstdio>
#include <vector>
#include <random>
#include <cmath>
using namespace std;
struct Node{ int nb[7]; char t; };
int main(){ const long n=5000000; const int runs=30; double s=0,s2=0;
  for(int r=0;r<runs;r++){ mt19937_64 g(1000+r); vector<Node> T; T.reserve(n+2);
    auto mk=[&](char t){Node x; x.t=t; for(int&i:x.nb)i=-1; T.push_back(x); return (int)T.size()-1;};
    int c=mk(r&1);
    for(long k=0;k<n;k++){ int d=T[c].t?7:3; int j=g()%d;
      if(T[c].nb[j]<0){ char t=T[c].t; char u; int back;
        if(!t){ if(j<2){u=0;back=g()%2;} else {u=1;back=0;} }
        else { if(j==0){u=0;back=2;} else {u=1;back=1+g()%6;} }
        int w=mk(u); T[c].nb[j]=w; T[w].nb[back]=c; }
      c=T[c].nb[j]; }
    double b=(double)T.size()/n; s+=b; s2+=b*b; }
  double m=s/runs, e=sqrt((s2/runs-m*m)/(runs-1));
  printf("distinct sites per step: %.6f +- %.6f (regular value 0.75)\n",m,e); }
