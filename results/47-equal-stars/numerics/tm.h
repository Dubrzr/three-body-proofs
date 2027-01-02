// Taylor forms of degree 2 in 3 variables h in [-1,1]^3 : sum c_k h^k + remainder, interval coefficients (rounding upward)
#pragma once
#include "iv.h"
// order : 1, h0,h1,h2, h0h0,h1h1,h2h2, h0h1,h0h2,h1h2
struct TM{ I c[10]; I r; TM(){} TM(double x){c[0]=I(x);} TM(const I&x){c[0]=x;} };
static inline I sym(const I&x){ double m=std::max(fabs(x.lo()),fabs(x.hi())); return I(-m,m,0);} // x*[-1,1]
static inline I pos1(const I&x){ return I(std::min(0.,x.lo()),std::max(0.,x.hi()),0);} // x*[0,1]
static inline I lin(const TM&x){ return sym(x.c[1])+sym(x.c[2])+sym(x.c[3]); }
static inline I quad(const TM&x){ return pos1(x.c[4])+pos1(x.c[5])+pos1(x.c[6])+sym(x.c[7])+sym(x.c[8])+sym(x.c[9]); }
static inline I rng(const TM&x){ return x.c[0]+lin(x)+quad(x)+x.r; }
static inline TM operator+(const TM&x,const TM&y){TM z;for(int i=0;i<10;i++)z.c[i]=x.c[i]+y.c[i];z.r=x.r+y.r;return z;}
static inline TM operator-(const TM&x,const TM&y){TM z;for(int i=0;i<10;i++)z.c[i]=x.c[i]-y.c[i];z.r=x.r-y.r;return z;}
static inline TM operator*(const TM&x,const I&k){TM z;for(int i=0;i<10;i++)z.c[i]=x.c[i]*k;z.r=x.r*k;return z;}
static inline TM operator*(const TM&x,double k){return x*I(k);} static inline TM operator*(double k,const TM&x){return x*I(k);}
static inline TM operator+(const TM&x,double k){TM z=x;z.c[0]=z.c[0]+I(k);return z;} static inline TM operator-(const TM&x,double k){TM z=x;z.c[0]=z.c[0]-I(k);return z;}
static inline TM operator*(const TM&x,const TM&y){ TM z; const I*a=x.c,*b=y.c; z.c[0]=a[0]*b[0]; for(int i=1;i<10;i++) z.c[i]=a[0]*b[i]+a[i]*b[0];
  z.c[4]=z.c[4]+a[1]*b[1]; z.c[5]=z.c[5]+a[2]*b[2]; z.c[6]=z.c[6]+a[3]*b[3]; z.c[7]=z.c[7]+a[1]*b[2]+a[2]*b[1]; z.c[8]=z.c[8]+a[1]*b[3]+a[3]*b[1]; z.c[9]=z.c[9]+a[2]*b[3]+a[3]*b[2];
  I lx=lin(x),ly=lin(y),qx=quad(x),qy=quad(y); z.r=lx*qy+qx*(ly+qy)+x.r*(b[0]+ly+qy+y.r)+(a[0]+lx+qx)*y.r; return z; }
static inline TM sqr(const TM&x){ return x*x; }
static inline TM inv(const TM&x){ I k=inv(x.c[0]); TM e=x*k; e.c[0]=e.c[0]-I(1.0); // x = a(1+e)
  // 1/(1+e) = 1 - e + e^2 - e^3/(1+e)
  TM e2=e*e; TM z=e2-e; z.c[0]=z.c[0]+I(1.0); I R=rng(e); I t=sqr(R)*R; I den=R+I(1.0); z.r=z.r-t*inv(den); return z*k; }
static inline double minorant(const TM&x){ // minorant de c0 + somme sur h
  double s=x.c[0].lo()+(-sym(x.c[7]).hi()-sym(x.c[8]).hi()-sym(x.c[9]).hi())+x.r.lo(); // arrondi corrige plus bas par une marge
  for(int i=0;i<3;i++){ double b=std::max(fabs(x.c[1+i].lo()),fabs(x.c[1+i].hi())),a=x.c[4+i].lo(); double m; if(a>0&&b<2*a) m=-b*b/(4*a); else m=std::min(0.,a-b); if(a<=0) m=std::min(0.,a-b); s+=m; }
  return s-1e-9*(1+fabs(s)); }
static inline double lower(const TM&x){ // lower bound of the form on [-1,1]^3 ; all roundings are made downward, by computing the opposite upward
  double s=-x.c[0].lo(); s+=sym(x.c[7]).hi(); s+=sym(x.c[8]).hi(); s+=sym(x.c[9]).hi(); s+=-x.r.lo();
  for(int i=0;i<3;i++){ double b=std::max(fabs(x.c[1+i].lo()),fabs(x.c[1+i].hi())),a=x.c[4+i].lo(); if(a>0&&b<2*a) s+=(b*b)/(-(-4*a)); else s+=b+std::max(0.,-a); }
  return -s; }
