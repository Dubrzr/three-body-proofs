// Algebre : polynomes a deux variables (|u|,|v|<=1), degre total <= D, + boule. Reproduit les formules d'erreur que Coq utilisera (virgule fixe 2^-56).
#pragma once
#include "prog8.h"
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <array>
#include <algorithm>
#include <functional>
#include <chrono>
using namespace std;
#ifndef NV
#define NV 2
#endif
#if NV==2
static const int DM=11;
#elif NV==3
static const int DM=9;
#else
static const int DM=7;
#endif
static constexpr int binom_(int n,int k){return k==0?1:binom_(n-1,k-1)*n/k;}
static const int NC=binom_(DM+NV,NV);static double ULP=ldexp(1.,-56);
static int NCO[DM+2];static inline int nco(int d){return d<0?0:NCO[d+1];}
static signed char EX[NC][NV];static int DEG[NC];static short TAB[NC][NC];
struct InitM{InitM(){int q=0;NCO[0]=0;for(int d=0;d<=DM;d++){int e[NV]={0};function<void(int,int)> rec=[&](int v,int r){if(v==NV-1){e[v]=r;for(int i=0;i<NV;i++)EX[q][i]=e[i];DEG[q]=d;q++;return;}for(int a=r;a>=0;a--){e[v]=a;rec(v+1,r-a);}};rec(0,d);NCO[d+1]=q;}
 for(int i=0;i<NC;i++)for(int j=0;j<NC;j++){TAB[i][j]=-1;if(DEG[i]+DEG[j]<=DM){for(int k=NCO[DEG[i]+DEG[j]];k<NCO[DEG[i]+DEG[j]+1];k++){bool ok=true;for(int v=0;v<NV;v++)ok&=EX[k][v]==EX[i][v]+EX[j][v];if(ok){TAB[i][j]=k;break;}}}}}};static InitM initM_;
struct TM{int d=-1;double e=0,s=0;double n[DM+1];double c[NC];void fin(){s=0;for(int k=0;k<=d;k++){n[k]=0;for(int j=NCO[k];j<NCO[k+1];j++)n[k]+=fabs(c[j]);s+=n[k];}}double maj()const{return d<0?e:s+e;}double c0()const{return d<0?0:c[0];}};
static TM cst(double x){TM t;t.d=0;t.c[0]=x;t.fin();return t;}
static TM linv(double m,const vector<double>&h){TM t;t.d=1;t.c[0]=m;for(int i=0;i<NV;i++)t.c[1+i]=i<(int)h.size()?h[i]:0;t.fin();return t;}
static TM lin(double m,double hx,double hy){return linv(m,{hx,hy});}
static double ELA=0;static double MUL1=0;static double*MULC=&MUL1;
struct Acc{int D,d=-1;double e=0;double c[NC];Acc(int D):D(D){}void et(int k){for(int i=nco(d);i<nco(k);i++)c[i]=0;d=max(d,k);}
 void prod(const TM&x,const TM&y){if(x.d<0||y.d<0){e+=x.maj()*y.maj();return;}int dd=min(D,x.d+y.d);if(dd>d)et(dd);for(int i=0;i<nco(x.d);i++){int m=nco(min(y.d,dd-DEG[i]));if(m<=0)break;*MULC+=m;double z=x.c[i];const short*T=TAB[i];for(int j=0;j<m;j++)c[T[j]]+=z*y.c[j];}
  double t=0;if(x.d+y.d>D)for(int a=0;a<=x.d;a++)for(int b=max(0,D-a+1);b<=y.d;b++)t+=x.n[a]*y.n[b];e+=t+(x.s+x.e)*y.e+y.s*x.e;}
 TM out(){TM r;r.d=d;for(int i=0;i<nco(d);i++)r.c[i]=c[i];r.e=e+(d<0?0:(nco(d)+1)*ULP);r.fin();if(ELA>0){double q=0;while(r.d>0&&q+r.n[r.d]<=ELA){q+=r.n[r.d];r.d--;}if(q>0){r.e+=q;r.fin();}}return r;}};
static TM mul(const TM&x,const TM&y,int D){Acc A(D);A.prod(x,y);return A.out();}
static TM add(const TM&x,const TM&y,double f=1){TM r;r.d=max(x.d,y.d);int a=nco(x.d),b=nco(y.d);if(x.d<0)a=0;if(y.d<0)b=0;for(int i=0;i<(r.d<0?0:nco(r.d));i++)r.c[i]=(i<a?x.c[i]:0)+f*(i<b?y.c[i]:0);r.e=x.e+fabs(f)*y.e;r.fin();return r;}
static TM sca(const TM&x,double f){TM r=x;for(int i=0;i<(r.d<0?0:nco(r.d));i++)r.c[i]*=f;r.e*=fabs(f);r.fin();return r;}
static TM tnx(const TM&x,double hn){TM r=sca(x,hn);if(r.d>=0)r.e+=(nco(r.d)+1)*ULP;return r;}
static TM tronq(const TM&x,int d){if(x.d<=d)return x;TM r=x;r.d=d;for(int k=d+1;k<=x.d;k++)r.e+=x.n[k];r.fin();return r;}
static const int NVB=9,NVP=45;
typedef vector<vector<TM>> Seq;
// moteur : rend suites et queue w (sur |sigma|<=1), ou faux
static long MULT=0;
static bool moteur(int nv,int np,const int(*op)[3],const int*ou,int N,double h,const vector<TM>&X,const vector<int>&Ds,Seq&S,vector<double>&w,vector<int>*Bes=nullptr,double seuil=0){S.assign(nv+np,vector<TM>(N+1));for(int i=0;i<nv;i++)S[nv-1-i][0]=X[i];
 for(int n=0;n<=N;n++){for(int k=0;k<np;k++){int L=nv+k;const int*o=op[k];if(o[0]==3)S[L][n]=sca(S[L-1-o[2]][n],o[1]);else if(o[0]<2)S[L][n]=add(S[L-1-o[1]][n],S[L-1-o[2]][n],o[0]?-1:1);else{Acc A(Ds[n]);const auto&x=S[L-1-o[1]],&y=S[L-1-o[2]];for(int i=0;i<=n;i++)A.prod(x[i],y[n-i]);S[L][n]=A.out();}}
  if(Bes){int m=0;for(int k=0;k<np;k++)if(op[k][0]==2){const TM&t=S[nv+k][n];double q=0;int d=t.d;while(d>0&&q+t.n[d]<=seuil){q+=t.n[d];d--;}m=max(m,d);}(*Bes)[n]=m;}
  if(n<N)for(int i=0;i<nv;i++)S[nv-1-i][n+1]=tnx(S[nv+np-1-ou[i]][n],h/(n+1));}
 int M=nv+np;vector<vector<double>> a(M,vector<double>(N+1));vector<double> H(M,0),Q(M,0),la(nv);for(int l=0;l<M;l++)for(int n=0;n<=N;n++){a[l][n]=S[l][n].maj();H[l]+=a[l][n];}
 for(int k=0;k<np;k++)if(op[k][0]==2){int L=nv+k;const auto&x=a[L-1-op[k][1]],&y=a[L-1-op[k][2]];double s=0,t=0;for(int i=1;i<=N;i++){s+=y[N+1-i];t+=x[i]*s;}Q[L]=t;}
 for(int i=0;i<nv;i++)la[i]=a[nv+np-1-ou[i]][N];
 auto G=[&](const vector<double>&w){vector<double> W(M);for(int i=0;i<nv;i++)W[nv-1-i]=w[i];for(int k=0;k<np;k++){int L=nv+k;const int*o=op[k];if(o[0]==3)W[L]=abs(o[1])*W[L-1-o[2]];else{int x=L-1-o[1],y=L-1-o[2];if(o[0]<2)W[L]=W[x]+W[y];else W[L]=Q[L]+W[x]*(H[y]+W[y])+H[x]*W[y];}}vector<double> g(nv);for(int i=0;i<nv;i++)g[i]=h*(la[i]+W[nv+np-1-ou[i]])/(N+1);return g;};
 w=G(vector<double>(nv,0));for(auto&x:w)x*=2;for(int it=0;it<=8;it++){auto g=G(w);bool ok=true;for(int i=0;i<nv;i++)if(!(g[i]<=w[i]*(1+1e-13)))ok=false;if(ok)return true;for(int i=0;i<nv;i++)w[i]=2*g[i];if(!(w[0]<1e3))return false;}return false;}
static TM horS(const vector<TM>&c,double w,int N,const TM&S,int D){TM r=c[N];for(int n=N-1;n>=0;n--){r=add(mul(r,S,D),c[n]);}if(r.d<0)r=cst(0);r.e+=w;return r;}
