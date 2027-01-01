// hill-climb for empty core in 2-category hedonic diversity games
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int tot[4], n, R; int cat_[4]={0,0,1,1}, red_[4]={1,0,1,0};
int nth; int thr[200], ths[200]; // theta = thr/ths reduced
int thidx[40][40]; // [r][s]
int ncoal; int cv[20000][4]; int cth[20000];
int rank_[2][200];
int part[64][4]; int depth;
long found; int stopat;
int worse[4][201]; // worse[k][x] = #agents of class k with rank > x
int checkP(){
  int cnt[4][201]; memset(cnt,0,sizeof cnt);
  for(int i=0;i<depth;i++){ int c=part[i][4-4]; (void)c; }
  for(int i=0;i<depth;i++){ int s=part[i][0]+part[i][1]+part[i][2]+part[i][3]; int r=part[i][0]+part[i][2]; int t=thidx[r][s];
    for(int k=0;k<4;k++) cnt[k][rank_[cat_[k]][t]]+=part[i][k]; }
  for(int k=0;k<4;k++){ int acc=0; for(int x=nth;x>=0;x--){ worse[k][x]=acc; acc+=cnt[k][x]; } }
  for(int c=0;c<ncoal;c++){ int ok=1; for(int k=0;k<4&&ok;k++){ if(cv[c][k]==0) continue; if(cv[c][k]>worse[k][rank_[cat_[k]][cth[c]]]) ok=0; } if(ok) return 0; }
  return 1;
}
void rec(int rem[4], int maxc){
  if(found>=stopat) return;
  if(rem[0]+rem[1]+rem[2]+rem[3]==0){ if(checkP()) found++; return; }
  for(int c=maxc;c<ncoal;c++){ int ok=1; for(int k=0;k<4;k++) if(cv[c][k]>rem[k]) {ok=0;break;} if(!ok) continue;
    for(int k=0;k<4;k++){ rem[k]-=cv[c][k]; part[depth][k]=cv[c][k]; } depth++;
    rec(rem,c); depth--; for(int k=0;k<4;k++) rem[k]+=cv[c][k];
    if(found>=stopat) return; }
}
long countcore(int lim){ int rem[4]; memcpy(rem,tot,sizeof rem); found=0; stopat=lim; depth=0; rec(rem,0); return found; }
int gcd(int a,int b){ while(b){int t=a%b;a=b;b=t;} return a; }
void setup(){
  n=tot[0]+tot[1]+tot[2]+tot[3]; R=tot[0]+tot[2]; nth=0;
  // collect thetas sorted
  double vals[400]; int rr[400], ss[400]; int m=0;
  for(int s=1;s<=n;s++) for(int r=0;r<=s&&r<=R;r++){ if(s-r>n-R) continue; int g=gcd(r,s); if(g!=1 && !(r==0&&s==1)) { if(r==0 && s!=1) continue; if(r!=0) continue; } rr[m]=r; ss[m]=s; vals[m]=(double)r/s; m++; }
  // sort
  for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) if(vals[j]<vals[i]){ double t=vals[i];vals[i]=vals[j];vals[j]=t; int a=rr[i];rr[i]=rr[j];rr[j]=a; a=ss[i];ss[i]=ss[j];ss[j]=a; }
  nth=m; for(int i=0;i<m;i++){thr[i]=rr[i];ths[i]=ss[i];}
  for(int s=1;s<=n;s++) for(int r=0;r<=s;r++){ int g=gcd(r,s); int a=r/g,b=s/g; thidx[r][s]=-1; for(int i=0;i<m;i++) if(thr[i]==a&&ths[i]==b) thidx[r][s]=i; }
  ncoal=0;
  for(int a=tot[0];a>=0;a--) for(int b=tot[1];b>=0;b--) for(int c=tot[2];c>=0;c--) for(int d=tot[3];d>=0;d--){ if(a+b+c+d==0) continue; cv[ncoal][0]=a;cv[ncoal][1]=b;cv[ncoal][2]=c;cv[ncoal][3]=d; cth[ncoal]=thidx[a+c][a+b+c+d]; ncoal++; }
}
// SP order from peak and bits
int peak[2]; int bits[2][200];
void build(){
  for(int c=0;c<2;c++){ int p=peak[c]; int i=p-1,j=p+1,r=0,b=0; rank_[c][p]=r++;
    while(i>=0||j<nth){ if(j>=nth || (i>=0 && bits[c][b])) rank_[c][i--]=r++; else rank_[c][j++]=r++; b++; } }
}
int main(int argc,char**argv){
  srand(atoi(argv[1]));
  if(argc>5){ int N=atoi(argv[2]); for(int t=0;t<30;t++){ do{ for(int k=0;k<4;k++) tot[k]=rand()%(N+1); n=tot[0]+tot[1]+tot[2]+tot[3]; } while(n<4||n>N||tot[0]+tot[2]==0||tot[1]+tot[3]==0); setup(); for(int c=0;c<2;c++){ peak[c]=1+rand()%(nth-2); for(int i=0;i<nth;i++) bits[c][i]=rand()%2; } build(); long k=countcore(1000000); printf("%d %d %d %d|%ld|",tot[0],tot[1],tot[2],tot[3],k); for(int c=0;c<2;c++){ for(int r=0;r<nth;r++) for(int i=0;i<nth;i++) if(rank_[c][i]==r) printf(" %d/%d",thr[i],ths[i]); printf("|"); } printf("\n"); } return 0; } int N=atoi(argv[2]); int ITER=atoi(argv[3]); int NMIN=atoi(argv[4]);
  for(int round=0;;round++){
    do{ for(int k=0;k<4;k++) tot[k]=rand()%(N+1); n=tot[0]+tot[1]+tot[2]+tot[3]; }
    while(n<NMIN||n>N||tot[0]+tot[2]==0||tot[1]+tot[3]==0||tot[0]+tot[1]==0||tot[2]+tot[3]==0);
    setup();
    for(int c=0;c<2;c++){ peak[c]=1+rand()%(nth-2); for(int i=0;i<nth;i++) bits[c][i]=rand()%2; }
    build(); int LIM=50; long cur=countcore(LIM);
    for(int it=0;it<ITER && cur>0;it++){
      int sp[2]; int sb[2][200]; memcpy(sp,peak,sizeof sp); memcpy(sb,bits,sizeof sb);
      int c=rand()%2; if(rand()%3==0){ peak[c]+= (rand()%2)?1:-1; if(peak[c]<1)peak[c]=1; if(peak[c]>nth-2)peak[c]=nth-2; }
      else { int i=rand()%nth; bits[c][i]^=1; if(rand()%2){ i=rand()%nth; bits[c][i]^=1; } }
      build(); long nw=countcore(LIM);
      if(nw<=cur) cur=nw; else { memcpy(peak,sp,sizeof sp); memcpy(bits,sb,sizeof sb); build(); }
    }
    printf("%d [%d %d %d %d] n=%d best=%ld\n",round,tot[0],tot[1],tot[2],tot[3],n,cur); 
    if(cur==0){ printf("EMPTY\n"); for(int c=0;c<2;c++){ printf("cat%d:",c); for(int r=0;r<nth;r++) for(int i=0;i<nth;i++) if(rank_[c][i]==r) printf(" %d/%d",thr[i],ths[i]); printf("\n"); } }
    fflush(stdout);
  }
}
