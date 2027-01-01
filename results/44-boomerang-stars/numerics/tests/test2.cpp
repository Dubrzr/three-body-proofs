// Isosceles problem in space: two masses 1,1 at distance x from the axis, third mass nu on the axis. a_x=1, h=-1/4, J^2=1-e^2.
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <random>
using namespace std; typedef double D;
static D nu,ee,J2;
static inline void F(const D*y,D*f){D x=y[0],z=y[2],d=x*x+z*z,c=1/(d*sqrt(d));f[0]=y[1];f[1]=J2/(4*x*x*x)-1/(4*x*x)-nu*x*c;f[2]=y[3];f[3]=-(2+nu)*z*c;}
// integrator: DOPRI5
static D pas(const D*y,D h,D*o){static const D a[7][6]={{0},{1./5},{3./40,9./40},{44./45,-56./15,32./9},{19372./6561,-25360./2187,64448./6561,-212./729},{9017./3168,-355./33,46732./5247,49./176,-5103./18656},{35./384,0,500./1113,125./192,-2187./6784,11./84}};static const D e[7]={71./57600,0,-71./16695,71./1920,-17253./339200,22./525,-1./40};
 D k[7][4],w[4];F(y,k[0]);for(int i=1;i<7;i++){for(int j=0;j<4;j++){w[j]=y[j];for(int l=0;l<i;l++)w[j]+=h*a[i][l]*k[l][j];}F(w,k[i]);}
 D er=0;for(int j=0;j<4;j++){o[j]=w[j];D q=0;for(int i=0;i<7;i++)q+=e[i]*k[i][j];er=max(er,fabs(h*q)/(1+fabs(y[j])));}return er;}
// 1 comes back, 0 escapes, -1 outside of the domain, 2 undecided
int sort_(D x,D xd,D*fin){D Mz=2*nu/(2+nu);D Kz=-0.25-xd*xd-J2/(4*x*x)+(1+4*nu)/(2*x);if(Kz<=0)return -1;D y[4]={x,xd,0,sqrt(2*Kz/Mz)},o[4],h=1e-3,t=0;
 while(t<4*M_PI*400){D er=pas(y,h,o);if(er>1e-11){h*=max(.2,.9*pow(1e-11/er,.2));continue;}t+=h;if(o[2]<0){D s=h*y[2]/(y[2]-o[2]);D w[4];for(int i=0;i<6;i++){pas(y,s,w);s-=w[2]/w[3];}pas(y,s,w);fin[0]=w[0];fin[1]=w[1];fin[2]=t;return 1;}for(int j=0;j<4;j++)y[j]=o[j];
  if(y[2]>30){D Ez=0.5*y[3]*y[3]-(2+nu)/y[2];if(Ez>1e-3*(30/y[2])*(30/y[2]))return 0;}
  h*=min(4.,max(.3,er>0?.9*pow(1e-11/er,.2):4.));}return 2;}

static int S=1;
static int orb(D x,D xd,int n,D*T){D f[3];for(int k=0;k<n;k++){int s=sort_(x,xd,f);if(s!=1)return k;T[k]=f[2]/(4*M_PI);x=f[0];xd=f[1];}return n;}
int main(int c,char**a){nu=atof(a[1]);ee=atof(a[2]);J2=1-ee*ee;S=atoi(a[7]);int N=atoi(a[3]),n0=atoi(a[4]);D Amin=atof(a[5]);mt19937_64 g(atoi(a[6]));uniform_real_distribution<D>U(0,1);
 D k=(1+4*nu)/2,dq=sqrt(k*k-J2/4),x1=2*(k-dq),x2=2*(k+dq),vm=0;for(int i=1;i<400;i++){D x=x1*pow(x2/x1,i/400.);vm=max(vm,sqrt(max(0.,-0.25-J2/(4*x*x)+k/x)));}
 int cas=0,faux=0,coupe=0;D mx=0;for(int it=0;it<N;it++){D x=x1*pow(x2/x1,U(g)),v=vm*(2*U(g)-1),T[40];int m=orb(x,v,22,T),n=-1;for(int q=n0;q+S<m;q++)if(T[q]>Amin){n=q;break;}if(n<0)continue;D A=T[n];
  for(int d=0;d<3;d++){D al=2*M_PI*U(g),s=0,h=1e-10,prev=A,ec=0;int iter=0;bool ok=true,cut=false;while(s<2&&iter<3000){iter++;D T2[40];int m2=orb(x+(s+h)*cos(al),v+(s+h)*sin(al),n+1+S,T2);if(m2<n+1+S){if(h>1e-15){h/=2;continue;}cut=true;break;}if(fabs(T2[n]-prev)>.1){h/=2;if(h<1e-16)break;continue;}s+=h;prev=T2[n];ec=max(ec,fabs(prev-A));if(ec>12){ok=false;break;}h*=1.6;}
   cas++;coupe+=cut;mx=max(mx,ec);faux+=!ok;}}
 printf("S=%d nu=%g e=%g : %d paths, %d stopped by an escape, largest change of length %.2f periods, above 12: %d\n",S,nu,ee,cas,coupe,mx,faux);}