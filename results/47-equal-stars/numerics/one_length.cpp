// The three inequalities of one variable (Lemma 2 and Lemma 5), with the Bessel function J0, by interval arithmetic.
#include "iv.h"
#include <cstdio>
// J0(t) and J1(t) at a point t, 0 <= t <= 20 : alternating series, the remainder is bounded by the last term computed
static void bessel(double t,I&a,I&b){ I x=I(t)*I(t)*I(0.25),p(1.0),q=I(t)*I(0.5); a=I(0.0); b=I(0.0); double m=0; for(int k=0;k<90;k++){ if(k%2==0){a=a+p;b=b+q;}else{a=a-p;b=b-q;} p=p*x/(I(k+1.0)*I(k+1.0)); q=q*x/(I(k+1.0)*I(k+2.0)); m=p.hi()+q.hi(); } a=a+I(-m,m,0); b=b+I(-m,m,0); }
struct Par{ const char*nom; double K; I M; double c0,a1,k1,a2,k2; }; // r^-3 - K/r + M r^2 - c0 - a1 J0(k1 r) - a2 J0(k2 r)
// lower bound on [l,h] : value at the centre, minus half width times the largest slope ; |J0'|=|J1| and |J1'|<=1
static double low(const Par&P,double l,double h){ double c=.5*(l+h),d=(h-l)*.5*(1+1e-12); I a,b,e,f; double t1=P.k1*c,t2=P.k2*c; fesetround(FE_UPWARD); bessel(t1,a,b); bessel(t2,e,f); I C(c),u=inv(C); I t1e(-1e-14,1e-14,0);
  I v=u*u*u-I(P.K)*u+P.M*C*C-I(P.c0)-I(P.a1)*(a+t1e)-I(P.a2)*(e+t1e); I R(l,h,0),U=inv(R); I s1(-P.k1*d-1e-14,P.k1*d+1e-14,0),s2(-P.k2*d-1e-14,P.k2*d+1e-14,0);
  I s=I(0.0)-I(3.0)*sqr(U)*sqr(U)+I(P.K)*sqr(U)+P.M*I(2.0)*R+I(P.a1)*I(P.k1)*(b+s1)+I(P.a2)*I(P.k2)*(f+s2); I w=v+s*I(-d,d,0); return w.lo(); }
static bool prouve(const Par&P,double l,double h,double cible,long&n){ double L=l; bool ok=true; while(L<h){ double d=.02; for(;;){ double H=std::min(h,L+d); n++; if(low(P,L,H)>cible){L=H;break;} d*=.5; if(d<1e-7){printf("fails near %g\n",L);return false;} } } return ok; }
int main(){ fesetround(FE_UPWARD); I nine=I(0.371)/I(9.0),eight=I(0.3478)/I(8.0); bool all=true; long n;
  Par F{"F",2.0,I(2.33),2.33,7.53,4.1,2.72,6.8},G9{"G9",0.371,nine,0.0,0.597,1.85,0.184,3.07},G8{"G8",0.3478,eight,0.0,0.5779,1.878,0.1634,3.12};
  // outside the interval the Bessel functions are bounded by 1 : r small (r^-3 - K/r decreases when K r^2 <= 3) and r large
  auto bouts=[&](const Par&P,double ri,double ro,double ci,double co){ I A=I(P.c0)+I(P.a1)+I(P.a2); I u=inv(I(ri)),w=inv(I(ro)); I x=u*u*u-I(P.K)*u-A; I y=P.M*I(ro)*I(ro)-I(P.K)*w-A; return x.lo()>ci&&y.lo()>co&&(I(P.K)*I(ri)*I(ri)).hi()<=3; };
  n=0; bool b=bouts(F,.3,2.5,1.07,1.07)&&prouve(F,.3,2.5,1.07,n); all&=b; printf("F  >= 1.07 for all r > 0 : %s (%ld intervals) ;  7.53 + 2.72 = 10.25 < 1 + 9*1.07 = 10.63\n",b?"proved":"NOT PROVED",n);
  n=0; b=bouts(G9,.6,5.3,.84,.30)&&prouve(G9,.6,5.3,.30,n)&&prouve(G9,.6,.88,.84,n); all&=b; printf("G9 >= 0.30 for all r > 0, >= 0.84 for r <= 0.88 : %s (%ld intervals) ;  72*0.30 - 9*0.781 + 2*0.54 - 15 = %.3f > 0\n",b?"proved":"NOT PROVED",n,72*.3-9*.781+1.08-15);
  n=0; b=bouts(G8,.6,5.1,.924,.3177)&&prouve(G8,.6,5.1,.3177,n)&&prouve(G8,.6,.87,.924,n); all&=b; printf("G8 >= 0.3177 for all r > 0, >= 0.924 for r <= 0.87 : %s (%ld intervals) ;  56*0.3177 - 8*0.7413 + 2*0.6063 - 13 = %.4f > 0\n",b?"proved":"NOT PROVED",n,56*.3177-8*.7413+2*.6063-13);
  printf("%s\n",all?"PROVED":"PROBLEM"); return !all; }
