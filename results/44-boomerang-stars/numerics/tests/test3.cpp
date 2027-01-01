// Test on the planar circular restricted problem, exterior region. Section: passages at the minimal distance from the centre of mass.
// Arguments: mu J number_of_starts first_trip smallest_length(periods) smallest_energy seed later_returns. Example: ./test3 0.1 1.8 900 1 40 -0.12 3 1
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <algorithm>
using namespace std; typedef double D; static D mu,J;
static inline void F(D t,const D*y,D*f){D c=cos(t),s=sin(t),x1=y[0]+mu*c,y1=y[1]+mu*s,x2=y[0]-(1-mu)*c,y2=y[1]-(1-mu)*s,d1=x1*x1+y1*y1,d2=x2*x2+y2*y2,a=(1-mu)/(d1*sqrt(d1)),b=mu/(d2*sqrt(d2));f[0]=y[2];f[1]=y[3];f[2]=-a*x1-b*x2;f[3]=-a*y1-b*y2;}
static D pas(D t,const D*y,D h,D*o){static const D c[7]={0,.2,.3,.8,8./9,1,1};static const D a[7][6]={{0},{1./5},{3./40,9./40},{44./45,-56./15,32./9},{19372./6561,-25360./2187,64448./6561,-212./729},{9017./3168,-355./33,46732./5247,49./176,-5103./18656},{35./384,0,500./1113,125./192,-2187./6784,11./84}};static const D e[7]={71./57600,0,-71./16695,71./1920,-17253./339200,22./525,-1./40};
 D k[7][4],w[4];F(t,y,k[0]);for(int i=1;i<7;i++){for(int j=0;j<4;j++){w[j]=y[j];for(int l=0;l<i;l++)w[j]+=h*a[i][l]*k[l][j];}F(t+c[i]*h,w,k[i]);}D er=0;for(int j=0;j<4;j++){o[j]=w[j];D q=0;for(int i=0;i<7;i++)q+=e[i]*k[i][j];er=max(er,fabs(h*q)/(1+fabs(y[j])));}return er;}
static D V(D r,D th){D x=r*cos(th),y=r*sin(th);return (1-mu)/hypot(x+mu,y)+mu/hypot(x-1+mu,y);}
static bool dep(D th,D E,D*y){D G=E+J;if(G<=0)return false;D w=1+2*E*G*G;if(w<0.04)return false;D r=G*G/(1+sqrt(w));for(int i=0;i<40;i++){D f=.5*G*G/(r*r)-V(r,th)-E,h=1e-6,g=(.5*G*G/((r+h)*(r+h))-V(r+h,th)-E-f)/h;D dr=-f/g;r+=dr;if(fabs(dr)<1e-14*r)break;}if(!(r>1.05))return false;y[0]=r*cos(th);y[1]=r*sin(th);y[2]=-G/r*sin(th);y[3]=G/r*cos(th);return true;}
// 1 comes back, 0 escapes, 2 undecided
static int ret(D&t,D*y,D tmax){D o[4],h=.01,t0=t;bool mont=false;while(t-t0<tmax){D er=pas(t,y,h,o);if(er>1e-11){h*=max(.2,.9*pow(1e-11/er,.2));continue;}D a=y[0]*y[2]+y[1]*y[3],b=o[0]*o[2]+o[1]*o[3];
  if(mont&&a<0&&b>=0){D s=h*a/(a-b),lo=0,hi=h,w[4];for(int i=0;i<60;i++){pas(t,y,s,w);D q=w[0]*w[2]+w[1]*w[3];if(q<0)lo=s;else hi=s;s=(lo+hi)/2;}pas(t,y,s,w);t+=s;for(int j=0;j<4;j++)y[j]=w[j];return 1;}
  if(b>1e-9)mont=true;
  t+=h;for(int j=0;j<4;j++)y[j]=o[j];D r=hypot(y[0],y[1]);if(r>60&&b>0){D E=.5*(y[2]*y[2]+y[3]*y[3])-1/r;if(E>2e-5*(60/r)*(60/r))return 0;}h*=min(4.,max(.3,er>0?.9*pow(1e-11/er,.2):4.));if(h>20)h=20;}return 2;}
static int orb(D th,D E,int n,D*T){D y[4],t=0;if(!dep(th,E,y))return 0;for(int k=0;k<n;k++){D t0=t;int s=ret(t,y,2*M_PI*1500);if(s!=1)return k;T[k]=(t-t0)/(2*M_PI);}return n;}
int main(int c,char**a){mu=atof(a[1]);J=atof(a[2]);int N=atoi(a[3]),n0=atoi(a[4]);D Am=atof(a[5]),Emin=atof(a[6]);mt19937_64 g(atoi(a[7]));int S=atoi(a[8]);uniform_real_distribution<D>U(0,1);int cas=0,coupe=0,faux=0,esc=0;D Af=0,mx=0,smax=0;int loin=0;
 for(int it=0;it<N;it++){D th=2*M_PI*U(g),E=Emin*U(g),T[40];int m=orb(th,E,n0+10,T),n=-1;if(m<n0+10)esc++;for(int q=n0;q+S<m;q++)if(T[q]>Am){n=q;break;}if(n<0)continue;D A=T[n];
  for(int d=0;d<3;d++){D al=2*M_PI*U(g),s=0,h=1e-11,pr=A,ec=0;bool cut=false,ok=true;int iter=0;while(s<1&&iter<3000){iter++;D T2[40];int m2=orb(th+(s+h)*cos(al),E+.05*(s+h)*sin(al),n+1+S,T2);if(m2<n+1+S){if(h>1e-15){h/=2;continue;}cut=true;break;}if(fabs(T2[n]-pr)>.1){h/=2;if(h<1e-16)break;continue;}s+=h;pr=T2[n];ec=max(ec,fabs(pr-A));if(ec>6){ok=false;break;}h*=1.6;}cas++;coupe+=cut;smax=max(smax,s);loin+=(s>=1);faux+=!ok;if(!ok)Af=max(Af,A);mx=max(mx,ec);}}
 printf("mu=%g J=%g S=%d : %d/%d starts escape; %d paths, %d stopped by an escape, largest change of length %.2f periods, above 6: %d; paths without escape: %d, longest path %.2g; longest trip among those above 6: %.1f\n",mu,J,S,esc,N,cas,coupe,mx,faux,loin,smax,Af);}
