// Three bodies on a line, x1<x2<x3, elastic double collisions, G=1, masses m1=1-m, m2=m, m3=m*l.  Interval arithmetic: CAPD.
//   rho1=x2-x1, rho2=x3-x2, R=rho2+m1 rho1 (distance of 3 to the centre of 1,2), v=R', be=m*l, M=1+be, sig=m*(1+l), nu=l/(1+l), ka=l/(M*m1)
//   energy = -eta*m1*m2.  A state (y,v) is a collision 1-2 (rho1=0) with R=y.
// Chart B (regular at rho1=0) : q=+-sqrt(rho1), a=q*rho1', e=rho1'^2/2-1/rho1, R, v ; time s, dt=rho1 ds.
// Chart A (through the collision 2-3, used when E>0) : the clock is q=sqrt(rho2), from o>0 to -f ; E, X, u as in chart C, o constant.
// Chart C (regular at rho2=0) : q=+-sqrt(rho2), a=q*rho2', E=rho2'^2/2-sig/rho2, X=rho1+nu*rho2, u=X' ; time s, dt=rho2 ds.
#pragma once
#include <iostream>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <memory>
#include <string>
#include <algorithm>
#include "capd/capdlib.h"
using namespace capd; using std::vector; using std::cout; using std::endl;
#ifndef ORD
#define ORD 5
#endif
static const int N=7,K=6,P5=5;                          // number of variables in the charts, of parameters (eta,y,v,m,l)
static double TH=1,TC=.6,HB=.25,KB=4,KC=1.2,DT=.06,HC=.2,DA=.1,DS=.1,EA=.02;static int NA=16;   // step sizes and the place where the chart is changed (no influence on the truth of the result)
static double PM=.0001,QM=.03;                       // masses m<=PM : the last piece rho2<=QM^2 before the collision 2-3 is enclosed by hand (see bout)
typedef const IVector& V;
static double md(interval x){return x.mid().leftBound();}
static double up(interval x){return x.rightBound();}
static double lo(interval x){return x.leftBound();}
static interval zer(interval x){return interval(std::min(0.,lo(x)),std::max(0.,up(x)));}
// S(E), nondecreasing, >=0. A collision 2-3 with u<-S(E) is never met by a state of K
static double SU=.48,SS=1.6;
static interval Sf(double E){interval x(E),a=interval(SU)+interval(SS)*x,b=interval(48)/100+interval(35)/100*x,c=interval(78)/100+x/10;double l=std::min(std::min(lo(a),lo(b)),std::min(lo(c),1.45)),u=std::min(std::min(up(a),up(b)),std::min(up(c),1.45));return interval(std::max(l,0.),std::max(u,0.));}
static bool stopS(interval E,interval u){return up(u)<0&&up(u)<-up(Sf(up(E)));}
static IMap& champB(){static IMap f("var:q,a,e,R,v,m,l;fun:a/2,q*(e+q^2*m*l*((R-(1-m)*q^2)^(-2)-(R+m*q^2)^(-2))),q*a*m*l*((R-(1-m)*q^2)^(-2)-(R+m*q^2)^(-2)),q^2*v,-q^2*(1+m*l)*((1-m)*(R+m*q^2)^(-2)+m*(R-(1-m)*q^2)^(-2)),0,0;");return f;}
static IMap& champA(){static IMap f("time:t;par:f;var:E,X,u,o,m,l;fun:-(f+o)*2*(o-(f+o)*t)*(1-m)*((X-l/(1+l)*(o-(f+o)*t)^2)^(-2)-(X+(o-(f+o)*t)^2/(1+l))^(-2)),(f+o)*2*(o-(f+o)*t)^2*u/sqrt(2*m*(1+l)+2*E*(o-(f+o)*t)^2),-(f+o)*2*(o-(f+o)*t)^2*(1+m*l)*((X-l/(1+l)*(o-(f+o)*t)^2)^(-2)/(1+l)+l/(1+l)*(X+(o-(f+o)*t)^2/(1+l))^(-2))/sqrt(2*m*(1+l)+2*E*(o-(f+o)*t)^2),0,0,0;");return f;}
static IMap& BA(){static IMap f("var:q,a,e,R,v,m,l;fun:(v-(1-m)*a/q)^2/2-m*(1+l)/(R-(1-m)*q^2),q^2+l/(1+l)*(R-(1-m)*q^2),a/q+l/(1+l)*(v-(1-m)*a/q),sqrt(R-(1-m)*q^2),m,l;");return f;}
static IMap& AB(){static IMap f("par:f;var:E,X,u,o,m,l;fun:sqrt(X-l/(1+l)*f^2),sqrt(X-l/(1+l)*f^2)*(u-l/(1+l)*sqrt(2*m*(1+l)+2*E*f^2)/f),(u-l/(1+l)*sqrt(2*m*(1+l)+2*E*f^2)/f)^2/2-1/(X-l/(1+l)*f^2),f^2+(1-m)*(X-l/(1+l)*f^2),sqrt(2*m*(1+l)+2*E*f^2)/f+(1-m)*(u-l/(1+l)*sqrt(2*m*(1+l)+2*E*f^2)/f),m,l;");return f;}
static IMap& champC(){static IMap f("var:q,a,E,X,u,m,l;fun:a/2,q*(E+q^2*(1-m)*((X-l/(1+l)*q^2)^(-2)-(X+q^2/(1+l))^(-2))),q*a*(1-m)*((X-l/(1+l)*q^2)^(-2)-(X+q^2/(1+l))^(-2)),q^2*u,-q^2*(1+m*l)/(1+l)*((X-l/(1+l)*q^2)^(-2)+l*(X+q^2/(1+l))^(-2)),0,0;");return f;}
static IMap& BC(){static IMap f("var:q,a,e,R,v,m,l;fun:sqrt(R-(1-m)*q^2),sqrt(R-(1-m)*q^2)*(v-(1-m)*a/q),(v-(1-m)*a/q)^2/2-m*(1+l)/(R-(1-m)*q^2),q^2+l/(1+l)*(R-(1-m)*q^2),a/q+l/(1+l)*(v-(1-m)*a/q),m,l;");return f;}
static IMap& CB(){static IMap f("var:q,a,E,X,u,m,l;fun:sqrt(X-l/(1+l)*q^2),sqrt(X-l/(1+l)*q^2)*(u-l/(1+l)*a/q),(u-l/(1+l)*a/q)^2/2-1/(X-l/(1+l)*q^2),q^2+(1-m)*(X-l/(1+l)*q^2),a/q+(1-m)*(u-l/(1+l)*a/q),m,l;");return f;}
static IMap& init(){static IMap f("var:h,y,v,m,l;fun:0*h,sqrt(2)+0*h,-h-l/((1+m*l)*(1-m))*(v^2/2-(1+m*l)/y),y,v,m,l;");return f;}
// a set of states z = c + C d + r, d in (parameters - their centre) ; J = derivative with respect to the parameters, on the whole set
struct Etat{int n;IVector c,r,d;IMatrix C,J;Etat(int k=N):n(k),c(k),r(k),d(P5),C(k,P5),J(k,P5){}IVector hull()const{return c+C*d+r;}
 static Etat faire(V pc,const IMatrix&L,V rr,V d,const IMatrix&J){Etat E(pc.dimension());E.d=d;E.J=J;for(int i=0;i<E.n;i++){interval s=pc[i]-pc[i].mid()+rr[i];E.c[i]=pc[i].mid();for(int j=0;j<P5;j++){interval k=L[i][j];E.C[i][j]=k.mid();s+=(k-E.C[i][j])*d[j];}E.r[i]=s;}return E;}
 Etat appl(IMap&phi)const{IVector h=hull();IMatrix D(phi.imageDimension(),n);phi(h,D);return faire(phi(c),D*C,D*r,d,D*J);}
 C1Rect2Set ens(interval t=0)const{IMatrix C2(n,n);IVector r0(n);for(int j=0;j<P5&&j<n;j++){r0[j]=d[j];for(int i=0;i<n;i++)C2[i][j]=C[i][j];}return C1Rect2Set(c,C2,r0,r,t);}};
static Etat depart(V B){IVector c(P5),d(P5);for(int i=0;i<P5;i++){c[i]=B[i].mid();d[i]=B[i]-c[i];}IMatrix D(N,P5);init()(B,D);return Etat::faire(init()(c),D,IVector(N),d,D);}
struct Passe{IOdeSolver sA,sC,sB;ITimeMap tC,tB;ICoordinateSection se;IPoincareMap pm;int diag;
 Passe():sA(champA(),ORD),sC(champC(),ORD),sB(champB(),ORD),tC(sC),tB(sB),se(N,0,0.),pm(sB,se,poincare::PlusMinus),diag(0){tB.stopAfterStep(true);tC.stopAfterStep(true);sA.turnOffStepControl();sC.turnOffStepControl();sB.turnOffStepControl();}
 template<class TM,class ST> IVector avance(TM&tm,IOdeSolver&so,ST&S,interval T,double&h){for(int k=0;;k++){ST S0(S);try{so.setStep(h);return tm(T,S);}catch(std::exception&x){if(k>7)throw;S=S0;h*=.6;}}}
 double pasB(V w){double q=std::fabs(md(w[0])),a=std::fabs(md(w[1])),r=md(w[3])-(1-md(w[5]))*q*q,v=std::fabs(md(w[4])),t=q>0?r/(KC*q*q):1,h=HB*(t<.12?.12:t>1?1:t);for(int i=0;i<16;i++){double qm=q+a*h/2;if((qm*qm*v+qm*a)*h<=r/KB)break;h*=.8;}return h;}
 // the centre of the set, until the same time
 IVector centreB(interval T,C0Rect2Set&Z){ITimeMap t4(sB);t4.stopAfterStep(true);IVector w(Z);do{double h=std::min(pasB(w),up(T-Z.getCurrentTime()));w=avance(t4,sB,Z,T,h);}while(!t4.completed());return IVector(Z);}
 Etat etatB(const Etat&E,const C1Rect2Set&S){C0Rect2Set Z(E.c);IVector pc=centreB(S.getCurrentTime(),Z);IMatrix D(S);return Etat::faire(pc,D*E.C,D*E.r,E.d,D*E.J);}
 double pasA(V w,double tau,double f){double E=md(w[0]),X=md(w[1]),o=md(w[3]),m=md(w[4]),l=md(w[5]),sg=m*(1+l),L=f+o,q=o-L*tau,nu=l/(1+l),h=1./NA;for(int i=0;i<24;i++){double qn=q-L*h,qm=std::max(std::fabs(q),std::fabs(qn)),p2=2*sg+2*E*q*q,r1=X-nu*q*q;if(p2<=0||r1<=0)break;double dt=2*qm*qm/std::sqrt(p2)*L*h,qs=E<0?DS*(std::sqrt(sg/-E)-std::fabs(q)):.2*std::sqrt(q*q+sg/(E+1e-9));if(dt<=DA*r1*std::sqrt(r1)&&L*h<=qs)break;h*=.8;}return h;}
 // chart A, from q=o to q=-f. returns 1 : done ; 2 : stopped (u<-S(E) here, hence also at the collision) ; 0 : undecided
 int carteA(Etat&E,double f,bool arret=false){champA().setParameter("f",interval(f));C1Rect2Set S=E.ens(interval(0));C0Rect2Set Z(E.c);IVector w(E.hull());ITimeMap t(sA),tz(sA);t.stopAfterStep(true);tz.stopAfterStep(true);double tau=0;for(int i=0;;i++){if(i==400){diag=17;return 0;}double h=pasA(w,tau,f);if(tau+h>=1-1e-9)h=1-tau;w=avance(t,sA,S,interval(1),h);double t1=up(S.getCurrentTime());if(arret&&md(w[3])*(1-t1)>-1&&t1*(f+up(w[3]))<=lo(w[3])&&stopS(w[0],w[2]))return 2;IVector e=S.getLastEnclosure();interval q=e[3]-(f+e[3])*interval(tau,t1);if(!(e[1]-e[5]/(1+e[5])*sqr(q)>0)||!(e[4]*(1+e[5])+e[0]*sqr(q)>0)){diag=14;return 0;}tau=t1;if(t.completed())break;}
  IVector wz(E.c);double tz0=0;for(int i=0;;i++){if(i==400){diag=18;return 0;}double h=std::min(pasA(wz,tz0,f),1-tz0);if(tz0+h>=1-1e-9)h=1-tz0;wz=avance(tz,sA,Z,interval(1),h);tz0=up(Z.getCurrentTime());if(tz.completed())break;}IMatrix D(S);E=Etat::faire(IVector(Z),D*E.C,D*E.r,E.d,D*E.J);return 1;}
 // coordinates (E,X,u,o), o=q=sqrt(rho2), rho2'<0 : all the states are moved along their orbits to the same place q=o0 (the centre's, so the centre does not move). The derivative of this map is enclosed by hand :
 // on a displacement |q-o|<=d, Y'=A Y (A : derivative of the field zq=d(E,X,u)/dq) gives the part in (E,X,u,m,l), and the part in o is -Y zq.
 static IMap& zq(){static IMap f("var:E,X,u,o,m,l;fun:2*o*(1-m)*((X-l/(1+l)*o^2)^(-2)-(X+o^2/(1+l))^(-2)),-2*o^2*u/sqrt(2*m*(1+l)+2*E*o^2),2*o^2*(1+m*l)/(1+l)*((X-l/(1+l)*o^2)^(-2)+l*(X+o^2/(1+l))^(-2))/sqrt(2*m*(1+l)+2*E*o^2);");return f;}
 bool fixe(Etat&E){double o0=E.c[3].leftBound();IVector H=E.hull(),Z(H);double d=up(abs(H[3]-o0));interval D(-d,d);H[3]=intervalHull(H[3],interval(o0));if(!(H[4]*(1+H[5])+H[0]*sqr(H[3])>0))return false;bool ok=false;for(int k=0;k<6&&!ok;k++){Z[3]=H[3];IVector g=zq()(Z);ok=true;for(int i=0;i<3;i++){interval w=H[i]+D*g[i];if(!subset(w,Z[i])){ok=false;Z[i]=intervalHull(Z[i],w)+1.1*D*up(abs(g[i]))+interval(-1e-9,1e-9);}}}if(!ok)return false;IMatrix A(3,K);zq()(Z,A);
  IMatrix Y(3,K);for(int i=0;i<3;i++)for(int j=0;j<K;j++)Y[i][j]=(i==j?interval(1):interval(0))+2*D*(up(abs(A[i][j]))+1e-9);ok=false;for(int k=0;k<12&&!ok;k++){ok=true;IMatrix W(3,K);for(int i=0;i<3;i++)for(int j=0;j<K;j++)if(j!=3){interval s=j>3?A[i][j]:interval(0);for(int n=0;n<3;n++)s+=A[i][n]*Y[n][j];W[i][j]=(i==j?interval(1):interval(0))+D*s;if(!subset(W[i][j],Y[i][j]))ok=false;}if(!ok){for(int i=0;i<3;i++)for(int j=0;j<K;j++)if(j!=3)Y[i][j]=intervalHull(Y[i][j],W[i][j])+1e-2*D;}else for(int i=0;i<3;i++)for(int j=0;j<K;j++)if(j!=3)Y[i][j]=W[i][j];}if(!ok)return false;
  IVector g=zq()(H);IMatrix P(K,K);for(int i=0;i<3;i++){for(int j=0;j<K;j++)if(j!=3)P[i][j]=Y[i][j];interval s(0);for(int n=0;n<3;n++)s-=Y[i][n]*g[n];P[i][3]=s;}P[4][4]=1;P[5][5]=1;E=Etat::faire(E.c,P*E.C,P*E.r,E.d,P*E.J);E.c[3]=o0;E.r[3]=0;return true;}
 double pasC(V w){double q=std::fabs(md(w[0])),a=std::fabs(md(w[1])),X=md(w[3]),l=md(w[6]),r1=X-l/(1+l)*q*q,h=HC;for(int i=0;i<16;i++){double qm=q+a*h/4;if(r1<=0||qm*qm*h<=DT*r1*std::sqrt(r1))break;h*=.8;}return h;}
 // the centre of the set in chart C, with the same steps
 Etat etatC(const Etat&E,const C1Rect2Set&S){C0Rect2Set Z(E.c);ITimeMap t4(sC);t4.stopAfterStep(true);IVector w(Z);interval T=S.getCurrentTime();do{double h=std::min(pasC(w),up(T-Z.getCurrentTime()));w=avance(t4,sC,Z,T,h);}while(!t4.completed());IMatrix D(S);return Etat::faire(IVector(Z),D*E.C,D*E.r,E.d,D*E.J);}
 // chart C, from q>0 (rho2'<0) to q=0 [fin<0 : then until q<fin]. returns 1 : done, E at the last time, where q is a small interval around 0 [q<fin] ; 2 : stopped (if the next collision is 2-3 then u<-S(E) there) ; 0 : undecided
 int carteC(Etat&E,bool arret,double fin=0){C1Rect2Set S=E.ens();IVector w(E.hull());bool avant=w[0]>0;for(int i=0;;i++){if(i==300){diag=17;return 0;}double h=pasC(w),q=md(w[0]),a=md(w[1]);bool der=false;if(fin==0&&a<0&&q>0&&-q*2/a<1.3*h){h=-q*2/a;if(q>.12)h*=.75;else der=true;}w=avance(tC,sC,S,interval(1e9),h);IVector e=S.getLastEnclosure();if(!(e[3]-e[6]/(1+e[6])*sqr(e[0])>0)){diag=14;return 0;}
   if(!(e[0]>0))avant=false;
   if(arret&&avant){if(w[4]<-1.45||(w[2]<0&&up(w[4])<-up(Sf(0.)))||(w[1]<0&&stopS(w[2],w[4])))return 2;if(w[1]>0&&w[4]<0){interval r2=sqr(w[0]),r1=w[3]-w[6]/(1+w[6])*r2,r13=r1+r2;if((1-w[5])*(1/sqr(r1)-1/sqr(r13))>w[5]*(1+w[6])/sqr(r2))return 2;}} // last case : rho2'>0, rho2''>0, u<0 : rho2 grows until the next collision 1-2if(!(diam(w[3])<.3&&diam(w[4])<.8&&diam(w[0])<.3)){diag=16;return 0;}
   if(fin==0?((der&&std::fabs(md(w[0]))<.003)||md(w[0])<=0):up(w[0])<fin)break;}
  E=etatC(E,S);return 1;}
 // values and derivatives at the collision itself (q=0), from a set where q is small
 bool zero(const Etat&A,IVector&c,IMatrix&Yc){IVector h=A.hull();interval m=h[5],l=h[6],a=h[1];if(!(a<0))return false;double d=std::max(std::fabs(lo(h[0])),std::fabs(up(h[0]))),am=-up(a)*.9,D=2*d/am,aM=-lo(a)*1.1;interval qb(-d*1.5,d*1.5),r1=h[3]-l/(1+l)*sqr(qb)+interval(-1e-3,1e-3),r13=h[3]+sqr(qb)/(1+l)+interval(-1e-3,1e-3);if(!(r1>0)||d>.1)return false;interval g=(1-m)*sqr(qb)*(r1+r13)/sqr(r1*r13),dt=interval(-D,D);
  // between the last time and the collision (duration <=D) q goes monotonically to 0, so |q|<=d ; |a| in [am,aM], E, X, u nearly constant (checked)
  double G=up(abs(g)),Q=1.5*d;interval E2=h[2]+interval(-1,1)*Q*aM*G*D,u2=h[4]+interval(-1,1)*Q*Q*10*D;if(up(abs(qb*(E2+sqr(qb)*g)))*D>.1*(-up(a)))return false;if(up(abs(u2))*Q*Q*D>1e-3)return false;interval XX=(1+m*l)*(1/sqr(r1)+l/sqr(r13))/(1+l);if(up(XX)>10)return false;
  c=IVector(3);c[0]=E2;c[1]=h[3]+interval(-1,1)*Q*Q*up(abs(u2))*D;c[2]=h[4]+interval(-1,1)*Q*Q*up(XX)*D;
  interval g1=2*(1-m)*(1/(r1*sqr(r1))+1/(r13*sqr(r13))),x1=2*(1+m*l)*(1/(r1*sqr(r1))+l/(r13*sqr(r13)))/(1+l);double B1=up(g1),X1=up(x1),U=up(abs(u2));
  for(int j=0;j<2;j++){double y0=up(abs(A.J[0][j+1]))*1.3+.1,y1=up(abs(A.J[1][j+1]))*1.3+.1,y2=up(abs(A.J[2][j+1]))+.1,y3=up(abs(A.J[3][j+1]))+.1,y4=up(abs(A.J[4][j+1]))+.1;double dr=y3+2*Q*y0;  // a priori bounds of the derivatives of q,a,E,X,u during this time, checked below
   double v0=y1/2*D,v1=(y0*(up(abs(E2))+Q*Q*G)+Q*(y2+2*Q*y0*G+Q*Q*B1*dr))*D,v2=(y0*aM*G+Q*y1*G+Q*aM*B1*dr)*D,v3=(2*Q*y0*U+Q*Q*y4)*D,v4=(2*Q*y0*up(XX)+Q*Q*X1*dr)*D;
   if(up(abs(A.J[0][j+1]))+v0>y0||up(abs(A.J[1][j+1]))+v1>y1||v2>.1||v3>.1||v4>.1)return false;interval w(-1.001,1.001);Yc[0][j]=A.J[2][j+1]+w*v2;Yc[1][j]=A.J[3][j+1]+w*v3;Yc[2][j]=A.J[4][j+1]+w*v4;}return true;}
 // the last piece before the collision 2-3, from rho2=qf^2 to 0, when E>0, uniformly in the masses m>=0. Time spent <= qf^2*sp, sp=1/sqrt(2 Emin).
 // in : A in chart A at q=qf. out : c=(E,X,u) at the collision, Yc their derivatives in (y,v), enc enclosure of (E,X,u) during the piece, tps the time spent. false : undecided
 bool bout(const Etat&A,double qf,IVector&c,IMatrix&Yc,IVector&enc,interval&tps,bool der){IVector h=A.hull();interval m=h[4],l=h[5],m1=1-m,nu=l/(1+l),M=1+m*l,ro=sqr(interval(0.,qf));IVector E0(3),Z(3);for(int i=0;i<3;i++){E0[i]=h[i];Z[i]=h[i]+interval(-1e-2,1e-2);}interval g,Xp,sp,r1,r13;bool ok=false;IVector W(3);for(int k=0;k<12&&!ok;k++){if(!(Z[0]>0))return false;r1=Z[1]-nu*ro;r13=Z[1]+ro/(1+l);if(!(r1>0))return false;sp=interval(0.,up(1/sqrt(2*interval(lo(Z[0])))));g=m1*ro*(r1+r13)/sqr(r1*r13);Xp=-M*(1/sqr(r1)+l/sqr(r13))/(1+l);W[0]=E0[0]-ro*g;W[1]=E0[1]+ro*Z[2]*sp;W[2]=E0[2]+ro*Xp*sp;ok=true;for(int i=0;i<3;i++)if(!subset(W[i],Z[i]))ok=false;if(!ok)for(int i=0;i<3;i++)Z[i]=intervalHull(Z[i],W[i])+interval(-1e-3,1e-3);}
  if(!ok)return false;c=W;enc=Z;tps=ro*sp;if(!der)return true;interval gX=-2*m1*(1/(r1*sqr(r1))-1/(r13*sqr(r13))),XX=2*M*(1/(r1*sqr(r1))+l/(r13*sqr(r13)))/(1+l),s3=interval(0.,up(sp*sqr(sp)));
  for(int j=0;j<2;j++){interval Y0[3]={A.J[0][j+1],A.J[1][j+1],A.J[2][j+1]},Y[3],V3[3];for(int i=0;i<3;i++)Y[i]=Y0[i]+interval(-.1,.1);bool o2=false;for(int k=0;k<20&&!o2;k++){V3[0]=Y0[0]-ro*gX*Y[1];V3[1]=Y0[1]+ro*(Y[2]*sp-enc[2]*s3*Y[0]);V3[2]=Y0[2]+ro*(XX*Y[1]*sp-Xp*s3*Y[0]);o2=true;for(int i=0;i<3;i++)if(!subset(V3[i],Y[i]))o2=false;if(!o2)for(int i=0;i<3;i++)Y[i]=intervalHull(Y[i],V3[i])+interval(-.1,.1)*(1+diam(Y[i]).rightBound());}if(!o2)return false;for(int i=0;i<3;i++)Yc[i][j]=V3[i];}return true;}
 // from a state (y,v) to the next collision 2-3. 1 : c=(E,X,u), Y=their derivatives in (y,v) at this collision ; 2 : if the next collision is 2-3 then u<-S(E) there ; 0 : undecided.  suite!=0 : also continue after the collision, F becomes the state (chart B) at rho2=f^2
 int contact(Etat E,IVector&c,IMatrix&Y,bool arret=true,Etat*F=0){diag=0;C1Rect2Set S=E.ens();IVector w(E.hull());bool parti=false;for(int n=0;n<300;n++){double h=pasB(w);w=avance(tB,sB,S,interval(1e9),h);IVector e=S.getLastEnclosure();interval m=w[5],l=w[6],m1=1-m;if(!(e[3]-m1*sqr(e[0])>0)){diag=1;return 0;}
   if(!parti){if(!(w[0]>0)||!(e[1]>0)){diag=2;return 0;}parti=true;}else if(e[0].contains(0.)){diag=3;return 0;}
   interval r1=w[1]/w[0],r2=w[3]-m1*sqr(w[0]),rd=w[4]-m1*r1,u=r1+l/(1+l)*rd,eb=sqr(rd)/2-m*(1+l)/r2;if(arret&&(u<-1.45||(eb<0&&up(u)<-up(Sf(0.)))||(rd<0&&stopS(eb,u))))return 2; // second case : E_b<0 remains true until the collision
   bool petit=up(m)<=PM,carA=false;{double x1=md(sqr(w[0])),x2=md(r2);carA=md(eb)-1.3*x2*x2/(x1*x1*(x1+x2))>EA;} // carA : E should stay >0 until the collision, chart A is then better than chart C
   if(rd<0&&((!petit&&r2<std::min(TC,3*std::sqrt(md(m)))*sqr(w[0]))||(carA&&r2<TH*sqr(w[0])))){Etat A=etatB(E,S).appl(carA?BA():BC());if(carA&&!fixe(A)){diag=32;return 0;}
    if(petit){if(!carA){diag=29;return 0;}double o0=A.c[3].leftBound();int k=carteA(A,-QM,arret);if(k!=1)return k;IVector enc(3);interval tps;if(!bout(A,QM,c,Y,enc,tps,F==0)){diag=30;return 0;}
     if(F){/* after the collision : the same piece backwards, then chart A again from q=-QM */Etat G=A;interval r2=sqr(interval(QM)),r1=enc[1]-interval(0.,1.)*r2+interval(-.01,.01),XX=(1+m*l)/sqr(r1),uu=enc[2]+interval(-.1,.1);/* |change of E| <= r2^2/rho1^3, 0<=-X''<=XX, duration <=2 tps, |change of X|<.01, |change of u|<.1 */if(!(r1>0)||!(2*tps*abs(uu)<.01)||!(2*tps*XX<.1)){diag=33;return 0;}G.r[0]+=interval(-1,1)*sqr(r2)/(r1*sqr(r1));G.r[1]+=2*tps*uu;G.r[2]-=2*tps*XX;G.c[3]=-QM;G.r[3]=0;for(int j=0;j<P5;j++){G.C[3][j]=0;G.J[3][j]=0;}double f=.5*o0;if(carteA(G,f)!=1)return 0;AB().setParameter("f",interval(f));*F=G.appl(AB());}return 1;}
    if(carA){Etat A0=A;int k=carteA(A,0.,arret);if(k!=1)return k;IVector z=A.hull();c=IVector(3);for(int i=0;i<3;i++){c[i]=z[i];for(int j=0;j<2;j++)Y[i][j]=A.J[i][j+1];}if(F){double f=.5*md(z[3]);if(carteA(A0,f)!=1)return 0;AB().setParameter("f",interval(f));*F=A0.appl(AB());}return 1;}
    Etat A0=A;int k=carteC(A,arret);if(k!=1)return k;if(!zero(A,c,Y)){diag=31;return 0;}
    if(F){double f=-.5*md(A0.c[0]);if(carteC(A0,false,f)!=1)return 0;*F=A0.appl(CB());}return 1;}
   if(!(diam(w[0])<.15&&diam(w[1])<.5&&diam(w[3])<.3&&diam(w[4])<.6)){diag=6;return 0;}}diag=7;return 0;}
 // body 3 leaves for ever (two sufficient conditions)
 static bool fuite(V w,interval eta){interval m=w[5],l=w[6],m1=1-m,M=1+m*l,ka=l/(M*m1),R=w[3],v=w[4],r1=sqr(w[0]);if(!(v>0))return false;{interval th=interval(6)/10,c2=m1+m/sqr(1-m1*th),e0=sqr(v)/2-M*c2/R;if(r1<th*R&&e0>0&&2*e0*th*sqr(th)*R>2)return true;}
  for(double e:{.005,.01,.02,.05,.1,.2,.35,.5,.75,1.,1.5,2.,3.,5.,8.,13.,20.}){interval den=eta+ka*e;if(!(den>0))continue;interval L=1/den;if(!(r1<L)||!(R>m1*L))continue;if(sqr(v)/2-M*(m1/(R+m*L)+m/(R-m1*L))>e)return true;}return false;}
 // chart B from a state after the collision 2-3, until fuite. 1 : yes ; 0 : undecided
 int sortie(Etat E,interval eta){C1Rect2Set S=E.ens();IVector w(E.hull());for(int n=0;n<200;n++){if(fuite(w,eta))return 1;double h=pasB(w);w=avance(tB,sB,S,interval(1e9),h);IVector e=S.getLastEnclosure();if(!(e[3]-(1-w[5])*sqr(e[0])>0)){diag=21;return 0;}if(!(diam(w[0])<.5&&diam(w[3])<1.5&&diam(w[4])<1.5)){diag=26;return 0;}if(!(w[4]>-.5)){diag=25;return 0;}}diag=27;return 0;}
 // flight without collision 2-3 until the next collision 1-2. 1 : E becomes the state there (J : derivatives of R and v) ; 2 : at the next collision 1-2, if it comes before a collision 2-3, R<Y0 ; 0 : undecided
 int vol(Etat&E,double Y0){diag=0;C1Rect2Set S=E.ens();IVector w(E.hull());bool parti=false;for(int n=0;n<300;n++){Etat Ep=E;if(parti&&w[0]<.45&&w[1]<0){C1Rect2Set T(S);try{sB.setStep(.1);IMatrix D(N,N);IVector z=pm(T,D);IMatrix DP=pm.computeDP(z,D);C0Rect2Set Z(E.c);sB.setStep(.1);centreB(S.getCurrentTime(),Z);sB.setStep(.1);IVector pc=pm(Z);E=Etat::faire(pc,DP*Ep.C,DP*Ep.r,Ep.d,DP*Ep.J);return 1;}catch(std::exception&x){}}
   double h=pasB(w);w=avance(tB,sB,S,interval(1e9),h);IVector e=S.getLastEnclosure();if(w[4]<0&&w[0]>0){interval x=sqr(w[0])*w[0],t=w[1]>0?interval(111)/100*x:w[2]<0?interval(47)/100*x:interval(0);if(w[3]+w[4]*t-(1+w[5]*w[6])*sqr(t/w[3])/2<Y0)return 2;/* t : lower bound of the time before the next collision 1-2 */}if(!(e[3]-(1-w[5])*sqr(e[0])>0)){diag=1;return 0;}if(!parti){if(!(w[0]>0)||!(e[1]>0)){diag=2;return 0;}parti=true;}else if(e[0].contains(0.)){diag=3;return 0;}if(!(diam(w[0])<.3&&diam(w[3])<.8)){diag=6;return 0;}}diag=7;return 0;}
};
// V(y)^2/2 : above this, body 3 (going away) never comes back (eta=1)
static interval Vh(interval y,interval m,interval l){return (1+m*l)*((1-m)/(y+m)+m/(y-(1-m)));}
