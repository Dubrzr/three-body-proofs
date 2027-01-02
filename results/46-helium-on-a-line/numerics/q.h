// The function Q(e,t,u,w) of Section 8 : x = t^2 <= 1/2, y = 1-x, P = u^2, R = w^2 ; electron 1 : (x,u), electron 2 : (y,w)
#pragma once
#include "iv.h"
#include "ex.h"
template<class T> T Q(const T&e,const T&t,const T&u,const T&w){
  T x=sqr(t),y=1.0-x,P=sqr(u),R=sqr(w),x2=sqr(x),y2=sqr(y),xy=x*y,N1=1.0-e*x2,N2=1.0-e*y2,Mi=inv(10.0-e*3.0),iN1=inv(N1),iN2=inv(N2),iy=inv(y);
  T l1=R*45.0-P*15.0,l2=P*45.0-R*15.0;
  T g1=x*x2*7.0+x2*y*36.0+x*y2*45.0+y2*l1, g2=y*y2*7.0+y2*x*36.0+y*x2*45.0+x2*l2;
  T g1p=x2*21.0+(xy*2.0-x2)*36.0+(y2-xy*2.0)*45.0-y*l1*2.0, g2p=y2*21.0+(xy*2.0-y2)*36.0+(x2-xy*2.0)*45.0-x*l2*2.0;
  T al=x*2.0*(1.0-e*x*x2)*sqr(iN1)+y*2.0*(1.0-e*y*y2)*sqr(iN2)+e*sqr(xy)*4.0*iN1*iN2;
  T K0=-(sqr(N1)*x*g1+sqr(N2)*y*g2)*Mi;
  T K1x=(N1*(y*(x*g1*3.0+x2*g1p)-x2*g1*2.0+x*y2*(N1-P)*15.0)-e*x*x2*y*g1*2.0-e*y2*N1*x2*g1*iN2*4.0)*Mi+e*al*sqr(N1*g1*Mi)*x2*x2*x;
  T h2=y*y2*g2;
  T K2=(N2*(x*(y2*g2*3.0+y*y2*g2p)-h2*2.0+y2*x2*(N2-R)*15.0)-e*xy*h2*2.0-e*x2*N2*h2*iN1*4.0)*Mi+e*al*sqr(N2*h2*Mi);
  T Kx=Ex10(x,e,P,R)*Mi+e*al*N1*N2*x2*g1*h2*sqr(Mi)*2.0;
  return K0+P*K1x*2.0+R*iy*K2*2.0+t*u*w*Kx*inv(sqrtI(y))*2.0;
}
