#include <stdio.h>
#include <string.h>
#include <stdlib.h>
char fac[13][64][16]; int nf[13];
int par[64];
int fd(int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;}
void un(int a,int b){a=fd(a);b=fd(b);if(a!=b)par[a]=b;}
int lens[3], off[3];
int sqfree(const int*s,int n){for(int p=1;2*p<=n;p++)for(int i=0;i+2*p<=n;i++){int ok=1;for(int k=0;k<p;k++)if(s[i+k]!=s[i+p+k]){ok=0;break;} if(ok)return 0;}return 1;}
int img[3][32];
int apply(const char*w,int L,int*out){int n=0;for(int i=0;i<L;i++){int c=w[i]-'0';memcpy(out+n,img[c],lens[c]*sizeof(int));n+=lens[c];}return n;}
int ML; long hits[13];
int main(int argc,char**argv){ML=atoi(argv[1]); int TL=atoi(argv[2]);
  static char v[70000]; FILE*f=fopen("vtm.txt","r"); if(fscanf(f,"%s",v)!=1)return 1; int n=strlen(v);
  for(int L=1;L<=12;L++){nf[L]=0; for(int i=0;i+L<=n;i++){int dup=0; for(int j=0;j<nf[L];j++) if(!memcmp(fac[L][j],v+i,L)){dup=1;break;} if(!dup){memcpy(fac[L][nf[L]],v+i,L);fac[L][nf[L]][L]=0;nf[L]++;}}}
  int L=TL;
  for(lens[0]=1;lens[0]<=ML;lens[0]++)for(lens[1]=1;lens[1]<=ML;lens[1]++)for(lens[2]=1;lens[2]<=ML;lens[2]++){
    off[0]=0;off[1]=lens[0];off[2]=lens[0]+lens[1]; int tot=off[2]+lens[2];
    for(int xi=0;xi<nf[L];xi++){ const char*x=fac[L][xi];
      // positions in f(x): build map pos->(letter,index)
      int map[512],N=0; for(int i=0;i<L;i++){int c=x[i]-'0';for(int k=0;k<lens[c];k++)map[N++]=off[c]+k;}
      int l1=lens[x[0]-'0'], lL=lens[x[L-1]-'0'];
      // square at [st, st+2u) with st in (0,l1) ... must start inside first image (st<l1) and end inside last (end > N-lL)
      for(int st=0;st<l1;st++) for(int en=N-lL+1;en<=N;en++){ int len=en-st; if(len%2) continue; int u=len/2;
        for(int i=0;i<tot;i++)par[i]=i;
        for(int k=0;k<u;k++) un(map[st+k],map[st+u+k]);
        // assign letters
        int lab[64]; for(int i=0;i<tot;i++) lab[i]=fd(i);
        for(int c=0;c<3;c++) for(int k=0;k<lens[c];k++) img[c][k]=lab[off[c]+k];
        // check squarefree on all factors of length < L
        int ok=1, buf[1024];
        for(int M=1;M<L && ok;M++) for(int j=0;j<nf[M];j++){int m=apply(fac[M][j],M,buf); if(!sqfree(buf,m)){ok=0;break;}}
        if(ok){ hits[L]++; if(hits[L]<=10){printf("L=%d x=%s lens %d %d %d st=%d en=%d:",L,x,lens[0],lens[1],lens[2],st,en);
           for(int c=0;c<3;c++){printf(" ");for(int k=0;k<lens[c];k++)printf("%c",'A'+img[c][k]%26+ (img[c][k]>=26?0:0));} printf("\n");} }
      }
    }
  }
  printf("hits %ld\n",hits[L]);
}
