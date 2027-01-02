// proves Q < -m on the box e in [e0,e1], t in [0,0.70711], u in [0,1], w in [-1,1] :  ./inequality e0 e1 m
#include "q.h"
#include <cstdio>
#include <cstdlib>
#include <chrono>
#include <vector>
struct B{double l[4],h[4];int p;};
int main(int c,char**v){ std::fesetround(FE_UPWARD); double e0=atof(v[1]),e1=atof(v[2]),mg=atof(v[3]); auto t0=std::chrono::steady_clock::now(); long nb=0,ok1=0; int pm=0; double pire=-9;
  std::vector<B> S; B b0={{e0,0,0,-1},{e1,0.70711,1,1},0}; S.push_back(b0);
  while(!S.empty()){ B b=S.back(); S.pop_back(); nb++; if(b.p>pm)pm=b.p; if(b.p>90){printf("FAILED e[%g %g] t[%g %g] u[%g %g] w[%g %g]\n",b.l[0],b.h[0],b.l[1],b.h[1],b.l[2],b.h[2],b.l[3],b.h[3]);return 1;}
    D X[4]; double m[4]; for(int i=0;i<4;i++){ X[i]=D(mk(b.l[i],b.h[i])); X[i].d[i]=I(1.0); m[i]=.5*(b.l[i]+b.h[i]); }
    D q=Q<D>(X[0],X[1],X[2],X[3]); double s=q.v.hi(); int k=0; double best=-1; I c0=Q<I>(I(m[0]),I(m[1]),I(m[2]),I(m[3])),r=c0;
    for(int i=0;i<4;i++){ I dx=mk(b.l[i],b.h[i])-I(m[i]); r=r+q.d[i]*dx; double a=std::max(std::fabs(q.d[i].lo()),std::fabs(q.d[i].hi()))*(b.h[i]-b.l[i]); if(!(a<=best)){best=a;k=i;} }
    double h=std::min(s,r.hi()); if(h<-mg){ok1++; if(h>pire)pire=h; continue;}
    if(c0.lo()>=-mg){printf("FALSE at the point %.17g %.17g %.17g %.17g : Q>=%.6f\n",m[0],m[1],m[2],m[3],c0.lo());return 2;}
    B d=b,f=b; d.h[k]=m[k]; f.l[k]=m[k]; d.p=f.p=b.p+1; S.push_back(d); S.push_back(f); }
  double T=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count(); printf("PROVED : Q < %g for e in [%g,%g] ; %ld boxes (%ld final ones), depth %d, %.1f s\n",-mg,e0,e1,nb,ok1,pm,T); }
