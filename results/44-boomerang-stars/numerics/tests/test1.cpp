// Test: along a path whose points all survive n+1 returns, the length of the n-th trip, if it is long, varies by less than 2 periods.
#include "sit.h"
#include <random>
static int orb(D u,D v,int n,D*t,D*vv){t[0]=u;vv[0]=v;for(int k=0;k<n;k++){int r=suiv(t[k],vv[k],t[k+1],vv[k+1],2*M_PI*3000);if(r!=1)return k;}return n;}
static D tm(D u){return u-e_*sin(u);}
int main(int c,char**a){e_=atof(a[1]);int N=atoi(a[2]);D Amin=atof(a[3]);mt19937_64 g(atoi(a[4]));uniform_real_distribution<D>U(0,1);int cas=0,faux=0;D maxi=0;
 for(int it=0;it<N;it++){D u=2*M_PI*U(g),v=1.2+1.3*U(g);D t[12],w[12];int m=orb(u,v,8,t,w);int n=-1;for(int k=1;k+1<m;k++)if(tm(t[k+1])-tm(t[k])>2*M_PI*Amin){n=k;break;}if(n<0)continue;
  D A=(tm(t[n+1])-tm(t[n]))/(2*M_PI);// along a half line, adaptive step
  for(int d=0;d<4;d++){D al=2*M_PI*U(g),x=0,pasx=1e-9,prev=A;bool ok=true;D ecart=0;int iter=0;
   while(x<3&&iter<4000){iter++;D t2[12],w2[12];int m2=orb(u+(x+pasx)*cos(al),v+(x+pasx)*sin(al),n+2,t2,w2);if(m2<n+2){ok=true;break;}D B=(tm(t2[n+1])-tm(t2[n]))/(2*M_PI);if(fabs(B-prev)>0.05){pasx/=2;if(pasx<1e-16){break;}continue;}x+=pasx;prev=B;ecart=max(ecart,fabs(B-A));if(ecart>2){ok=false;break;}pasx*=1.5;}
   cas++;maxi=max(maxi,ecart);if(!ok){faux++;printf("counterexample? u=%.15g v=%.15g n=%d A=%g\n",u,v,n,A);}}}
 printf("e=%g  paths=%d  counterexamples=%d  largest change of length (periods) before an escape=%.3f\n",e_,cas,faux,maxi);}
