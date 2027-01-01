// Lemma 2, with intervals: for EVERY e in [0,1], start at z=0 when r=1/2 with speed 2 (energy zero):
//  (i) the pair is opening -> the third body escapes;  (ii) the pair is closing -> it comes back.
// Variable u (dt=(1-e cos u)du): z'=q v, v'=-q z/(z^2+q^2/4)^{3/2}, J'=sin u q/(z^2+q^2/4)^{3/2}, E=(e/4)J.
// Interval arithmetic (directed rounding), Taylor method of order 2 with an a priori box.
#include <cstdio>
#include <cmath>
#include <cfenv>
#include <algorithm>
#pragma STDC FENV_ACCESS ON
using namespace std; typedef double D;
struct I{D a,b;}; // -a and b are rounded upwards: a = -inf
static inline I mk(D x,D y){return {-x,y};} static inline D lo(I x){return -x.a;} static inline D hi(I x){return x.b;}
static inline I operator+(I x,I y){return {x.a+y.a,x.b+y.b};} static inline I operator-(I x){return {x.b,x.a};} static inline I operator-(I x,I y){return x+(-y);}
static inline I operator*(I x,I y){D xl=lo(x),xh=hi(x),yl=lo(y),yh=hi(y);D h=max(max(xl*yl,xl*yh),max(xh*yl,xh*yh));D l=max(max((-xl)*yl,(-xl)*yh),max((-xh)*yl,(-xh)*yh));return {l,h};}
static inline I inv(I x){if(!(lo(x)>0)){printf("inv\n");exit(1);}D m1=-1.0;return {m1/hi(x)*1.0==0?0:( -1.0)/hi(x),1.0/lo(x)};}
static inline I sq(I x){D l=lo(x),h=hi(x);if(l>=0)return {(-l)*l,h*h};if(h<=0)return {(-h)*h,l*l};D m=max(-l,h);return {0,m*m};}
static inline I sqt(I x){D s=sqrt(hi(x));D t=sqrt(lo(x));t=nextafter(nextafter(t,-1),-1);return {-t,s};}
// sin, cos: bounds from libm +- 4 ulp (error of libm < 1 ulp), piecewise monotone
static I cosI(I u){D l=lo(u),h=hi(u);D cl=cos(l),ch=cos(h);D e=4e-16;D mn=min(cl,ch)-e,mx=max(cl,ch)+e;for(int k=-4;k<=8;k++){D p=k*M_PI;if(l-1e-12<=p&&p<=h+1e-12){if(k&1)mn=-1;else mx=1;}}return mk(max(mn,-1.0),min(mx,1.0));}
static const D HP=1.5707963267948966; static I sinI(I u){return cosI(u-mk(HP,HP+2e-16));}
struct S{I z,v,J;};
static I E;
static inline void champ(I u,S y,S&f,I&q){u=u+mk(-1e-12,1e-12);q=mk(1,1)-E*cosI(u);if(lo(q)<0)q.a=0;I d=sq(y.z)+sq(q)*mk(.25,.25);I c=inv(d*sqt(d));f.z=q*y.v;f.v=-(q*y.z*c);f.J=sinI(u)*q*c;}
static inline S hull(S a,S b){auto h=[](I x,I y){return I{max(x.a,y.a),max(x.b,y.b)};};return {h(a.z,b.z),h(a.v,b.v),h(a.J,b.J)};}
static inline bool dans(I x,I y){return x.a<=y.a&&x.b<=y.b;}
// one step: a priori box B (Picard), then y1 = y + h f(u,y) + h^2/2 * f'(B), with f' = f_u + f_y f evaluated on B
static bool pas(D u,D h,S&y){I H=mk(0,h),U=mk(u,u)+H;S f;I q;S B=y;for(int it=0;it<30;it++){champ(U,B,f,q);S N={y.z+H*f.z,y.v+H*f.v,y.J+H*f.J};if(dans(N.z,B.z)&&dans(N.v,B.v)&&dans(N.J,B.J)){
   // second derivatives on B
   I UU=U+mk(-1e-12,1e-12);I z=B.z,v=B.v,s=sinI(UU),co=cosI(UU);I d=sq(z)+sq(q)*mk(.25,.25);I r=sqt(d);I c=inv(d*r),c5=c*inv(d);I qp=E*s;I zp=f.z,vp=f.v;I dp=mk(2,2)*z*zp+mk(.5,.5)*q*qp;I cp=-(mk(1.5,1.5)*c5*dp);
   I z2=qp*v+q*vp;I v2=-(qp*z*c+q*zp*c+q*z*cp);I J2=co*q*c+s*qp*c+s*q*cp;S g;I q0;champ(mk(u,u),y,g,q0);I h1=mk(h,h),h2=mk(0.5,0.5)*sq(h1);
   y={y.z+h1*g.z+h2*z2,y.v+h1*g.v+h2*v2,y.J+h1*g.J+h2*J2};return true;}
   S G=hull(B,N);auto w=[](I x){D r=1e-9+0.1*(hi(x)-lo(x));return I{x.a+r,x.b+r};};B={w(G.z),w(G.v),w(G.J)};}
 return false;}
int main(int ac,char**av){fesetround(FE_UPWARD);int N=ac>1?atoi(av[1]):400,M=ac>2?atoi(av[2]):2000;D m1=1e9,m2=1e9;D zi=1e9,zr=1e9;
 for(int k=0;k<N;k++){E=mk((D)k/N*(1-1e-16),min(1.0,(D)(k+1)/N*(1+4e-16)));
  {// (i) u from pi/2 to 3pi/2
   D u0=HP;S y={mk(0,0),mk(2,2),mk(0,0)};D h=2*HP/M;for(int i=0;i<M;i++)if(!pas(u0+i*h,h,y)){printf("failed, case i\n");return 1;}
   // then J can only lose <= 1/z^3 (on (3pi/2,2pi)); we want J > 1/z^3
   D z3=-(-lo(y.z))*1;z3=lo(y.z);D perte=1/(z3*z3*z3)*(1+1e-12);m1=min(m1,lo(y.J)-perte);zi=min(zi,z3);}
  {// (ii) u from -pi/2 to pi/2; then J can only win <= (1+e/2)/z^3; we want J + (1+e/2)/z^3 < 0
   D u0=-HP;S y={mk(0,0),mk(2,2),mk(0,0)};D h=2*HP/M;for(int i=0;i<M;i++)if(!pas(u0+i*h,h,y)){printf("failed, case ii, e=%g\n",lo(E));return 1;}
   D z3=lo(y.z);D gain=(1+hi(E)/2)/(z3*z3*z3)*(1+1e-12);m2=min(m2,-(hi(y.J)+gain));zr=min(zr,z3);}
 }
 printf("e in [0,1], %d slices, %d steps: margin (i) = %.3f (z>=%.2f)   margin (ii) = %.3f (z>=%.2f)\n",N,M,m1,zi,m2,zr);}
