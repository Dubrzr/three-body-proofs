// Classical helium on a line, ordinary double precision, energy -1, EP = 1/Z. Written separately from the other programs.
#pragma once
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <random>
#include <string>
#include <algorithm>
#ifdef FAST
#define HALF 30
#else
#define HALF 48
#endif
typedef double R; static R EP;
// r_i = q_i^2, p_i = w_i/q_i, e_i = p_i^2/2-1/r_i, time dt = r_1 r_2 dsigma : regular at the hits (zeros of q_i)
struct T{R q[2],w[2],e[2],t;};
static T g(const T&a){ T k; R r[2]={a.q[0]*a.q[0],a.q[1]*a.q[1]},s=r[0]+r[1]; for(int i=0;i<2;i++){int j=1-i; k.q[i]=a.w[i]*r[j]/2; k.w[i]=r[j]*(a.q[i]*a.e[i]+EP*a.q[i]*r[i]/(s*s)); k.e[i]=EP*a.w[i]*a.q[i]*r[j]/(s*s);} k.t=r[0]*r[1]; return k; }
static T ax(const T&a,R h,const T&k){T z;for(int i=0;i<2;i++){z.q[i]=a.q[i]+h*k.q[i];z.w[i]=a.w[i]+h*k.w[i];z.e[i]=a.e[i]+h*k.e[i];}z.t=a.t+h*k.t;return z;}
static T rk(const T&a,R h){T k1=g(a),k2=g(ax(a,h/2,k1)),k3=g(ax(a,h/2,k2)),k4=g(ax(a,h,k3)),k;for(int i=0;i<2;i++){k.q[i]=(k1.q[i]+2*k2.q[i]+2*k3.q[i]+k4.q[i])/6;k.w[i]=(k1.w[i]+2*k2.w[i]+2*k3.w[i]+k4.w[i])/6;k.e[i]=(k1.e[i]+2*k2.e[i]+2*k3.e[i]+k4.e[i])/6;}k.t=(k1.t+2*k2.t+2*k3.t+k4.t)/6;return ax(a,h,k);}
static R step(const T&a){R r0=a.q[0]*a.q[0],r1=a.q[1]*a.q[1],s=r0+r1; 
#ifdef FAST
return .07/std::max(sqrt(s),s);}
#else
return .05/std::max(sqrt(s),s);}
#endif
// goes to the next hit ; c = S (same electron) or X (the other one). Returns 0, or 1 if the outer electron leaves, 2 if the other one leaves
int next_hit(T&a,int&nucleus,char&c){
  for(long it=0;it<4000000;it++){ R h=step(a); T z=rk(a,h); int ch=-1; R best=2; for(int i=0;i<2;i++) if(a.q[i]*z.q[i]<0||(z.q[i]==0)){ R fr=a.q[i]/(a.q[i]-z.q[i]); if(fr<best&&fr>1e-12L){best=fr;ch=i;} }
    if(ch>=0){ R lo=0,hi=h; T w=a; for(int k=0;k<HALF;k++){ R m=(lo+hi)/2; w=rk(a,m); if(w.q[ch]*a.q[ch]>0) lo=m; else hi=m; } a=w; a.q[ch]=0; c=(ch==nucleus)?'S':'X'; nucleus=ch; return 0; }
    a=z; for(int i=0;i<2;i++){ if(a.e[i]>=0&&a.w[i]*a.q[i]>0) return i==nucleus?2:1; } }
  return 3; }
// state (y,v) : electron 0 outside, electron 1 at the nucleus
T state(R y,R v){T a;a.q[0]=sqrtl(y);a.w[0]=v*a.q[0];a.e[0]=v*v/2-1/y;a.q[1]=0;a.w[1]=sqrtl((R)2);a.e[1]=-1-EP/y-a.e[0];a.t=0;return a;}
