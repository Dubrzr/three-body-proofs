// intervals [-a,b] with upward rounding, and forward differentiation (4 variables)
#pragma once
#include <cmath>
#include <cfenv>
#include <algorithm>
struct I{ double a,b; I():a(0),b(0){} I(double x):a(-x),b(x){} I(double l,double h,int):a(-l),b(h){} double lo()const{return -a;} double hi()const{return b;} };
static inline I mk(double l,double h){return I(l,h,0);}
static inline I operator+(const I&x,const I&y){I r;r.a=x.a+y.a;r.b=x.b+y.b;return r;}
static inline I operator-(const I&x,const I&y){I r;r.a=x.a+y.b;r.b=x.b+y.a;return r;}
static inline I operator-(const I&x){I r;r.a=x.b;r.b=x.a;return r;}
static inline I operator*(const I&x,const I&y){ // x=[-xa,xb], y=[-ya,yb]
  I r; double xa=x.a,xb=x.b,ya=y.a,yb=y.b; // upper bound, then minus the lower bound
  r.b=std::max(std::max(xa*ya,xb*yb),std::max((-xa)*yb,xb*(-ya))); r.a=std::max(std::max(xa*yb,xb*ya),std::max((-xa)*ya,(-xb)*yb)); return r;}
static inline I inv(const I&x){ // x>0
  I r; double l=-x.a; if(!(l>0)) {r.a=INFINITY;r.b=INFINITY;return r;} r.b=1.0/l; r.a=-1.0/x.b;  r.a=(-1.0)/x.b; return r;}
static inline I operator/(const I&x,const I&y){return x*inv(y);}
static inline I sqr(const I&x){ double l=-x.a,h=x.b; if(l>=0){I r;r.b=h*h;r.a=(-l)*l;return r;} if(h<=0){I r;r.b=l*l;r.a=(-h)*h;return r;} I r;r.a=0;double m=std::max(-l,h);r.b=m*m;return r;}
static inline I sqrtI(const I&x){ double l=-x.a; I r; r.b=std::nextafter(std::sqrt(x.b),INFINITY); double s=std::sqrt(l>0?l:0); r.a=-std::nextafter(s,-INFINITY); if(l<=0) r.a=0; return r;}
struct D{ I v; I d[4]; D(){} D(double c):v(c){} D(const I&c):v(c){} };
static inline D operator+(const D&x,const D&y){D r;r.v=x.v+y.v;for(int i=0;i<4;i++)r.d[i]=x.d[i]+y.d[i];return r;}
static inline D operator-(const D&x,const D&y){D r;r.v=x.v-y.v;for(int i=0;i<4;i++)r.d[i]=x.d[i]-y.d[i];return r;}
static inline D operator-(const D&x){D r;r.v=-x.v;for(int i=0;i<4;i++)r.d[i]=-x.d[i];return r;}
static inline D operator*(const D&x,const D&y){D r;r.v=x.v*y.v;for(int i=0;i<4;i++)r.d[i]=x.d[i]*y.v+x.v*y.d[i];return r;}
static inline D operator*(const D&x,double c){D r;I k(c);r.v=x.v*k;for(int i=0;i<4;i++)r.d[i]=x.d[i]*k;return r;}
static inline D operator*(double c,const D&x){return x*c;}
static inline D operator+(const D&x,double c){D r=x;r.v=r.v+I(c);return r;}
static inline D operator-(const D&x,double c){D r=x;r.v=r.v-I(c);return r;}
static inline D operator-(double c,const D&x){return (-x)+c;}
static inline D inv(const D&x){D r;r.v=inv(x.v);I k=-sqr(r.v);for(int i=0;i<4;i++)r.d[i]=x.d[i]*k;return r;}
static inline D operator/(const D&x,const D&y){return x*inv(y);}
static inline D sqr(const D&x){D r;r.v=sqr(x.v);I k=x.v*I(2.0);for(int i=0;i<4;i++)r.d[i]=x.d[i]*k;return r;}
static inline D sqrtI(const D&x){D r;r.v=sqrtI(x.v);I k=inv(r.v*I(2.0));for(int i=0;i<4;i++)r.d[i]=x.d[i]*k;return r;}
static inline I operator*(const I&x,double c){return x*I(c);} static inline I operator*(double c,const I&x){return x*I(c);} static inline I operator+(const I&x,double c){return x+I(c);} static inline I operator-(const I&x,double c){return x-I(c);} static inline I operator-(double c,const I&x){return I(c)-x;}
static inline double sqr(double x){return x*x;} static inline double inv(double x){return 1/x;} static inline double sqrtI(double x){return std::sqrt(x);}
