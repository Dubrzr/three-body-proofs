// Probleme des trois corps sur une ligne, masses m1,m2,m3 (ordre x1<x2<x3), energie h=-1, collisions doubles regularisees.
// rho_i=Q_i^2, p_i=P_i/(2Q_i), dt=rho1 rho2 ds ; Gamma=rho1 rho2 (H-h)=0
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <random>
using namespace std; typedef double D; static D M1,M2,M3,a1,a2,a12,g1,g2,g3,hh_=-1;
static void masses(D x,D y,D z){M1=x;M2=y;M3=z;a1=(1/x+1/y)/8;a2=(1/y+1/z)/8;a12=1/(4*y);g1=x*y;g2=y*z;g3=x*z;}
struct V{D q1,q2,p1,p2,t;};
static inline V f(const V&y){D A=y.q1*y.q1,B=y.q2*y.q2,S=A+B,c=g3*A*B/S;V k;(void)c;D dA=g3*B*B/(S*S),dB=g3*A*A/(S*S);// d(AB/S)/dA = B^2/S^2
 k.q1=2*a1*y.p1*B-a12*y.p2*y.q1*y.q2;k.q2=2*a2*y.p2*A-a12*y.p1*y.q1*y.q2;
 k.p1=-(-a12*y.p1*y.p2*y.q2+2*y.q1*(a2*y.p2*y.p2-g2-dA-hh_*B));k.p2=-(-a12*y.p1*y.p2*y.q1+2*y.q2*(a1*y.p1*y.p1-g1-dB-hh_*A));k.t=A*B;return k;}
static inline V ax(const V&y,D h,const V&k){return {y.q1+h*k.q1,y.q2+h*k.q2,y.p1+h*k.p1,y.p2+h*k.p2,y.t+h*k.t};}
// Dormand-Prince 5(4)
static V dp(const V&y,D h,D&err){V k1=f(y),k2,k3,k4,k5,k6,k7;auto L=[&](initializer_list<pair<D,const V*>>l){V z=y;for(auto&q:l)z=ax(z,h*q.first,*q.second);return z;};
 k2=f(L({{1./5,&k1}}));k3=f(L({{3./40,&k1},{9./40,&k2}}));k4=f(L({{44./45,&k1},{-56./15,&k2},{32./9,&k3}}));k5=f(L({{19372./6561,&k1},{-25360./2187,&k2},{64448./6561,&k3},{-212./729,&k4}}));k6=f(L({{9017./3168,&k1},{-355./33,&k2},{46732./5247,&k3},{49./176,&k4},{-5103./18656,&k5}}));
 V z=L({{35./384,&k1},{500./1113,&k3},{125./192,&k4},{-2187./6784,&k5},{11./84,&k6}});k7=f(z);D e[4];auto E=[&](D a,D c,D d,D e_,D g,D j){return h*(71./57600*a-71./16695*c+71./1920*d-17253./339200*e_+22./525*g-1./40*j);};
 e[0]=E(k1.q1,k3.q1,k4.q1,k5.q1,k6.q1,k7.q1);e[1]=E(k1.q2,k3.q2,k4.q2,k5.q2,k6.q2,k7.q2);e[2]=E(k1.p1,k3.p1,k4.p1,k5.p1,k6.p1,k7.p1);e[3]=E(k1.p2,k3.p2,k4.p2,k5.p2,k6.p2,k7.p2);err=max({fabs(e[0]),fabs(e[1]),fabs(e[2]),fabs(e[3])});return z;}
static D TOL=1e-10;
// fuite : corps exterieur loin par rapport a la taille de la paire, energie exterieure positive, vitesse vers l'exterieur
static inline int fuite(const V&y,D A,D B){if(A>20*B&&A>0){D p=y.p1/(2*y.q1),R=A+B*M3/(M2+M3),mu=M1*(M2+M3)/(M1+M2+M3),e=p*p/(2*mu)-M1*(M2+M3)/R,a=g2/(fabs(hh_)+max(e,0.));if(p>0&&A>40*a&&e>1e-3*M1*(M2+M3)/A*(40*a/A))return -1;}if(B>20*A&&B>0){D p=y.p2/(2*y.q2),R=B+A*M1/(M1+M2),mu=M3*(M1+M2)/(M1+M2+M3),e=p*p/(2*mu)-M3*(M1+M2)/R,a=g1/(fabs(hh_)+max(e,0.));if(p>0&&B>40*a&&e>1e-3*M3*(M1+M2)/B*(40*a/B))return -3;}return 0;}
// depart : collision 2-3 (rho2=0), spectateur 1 a distance rho, impulsion p
static V dep(int type,D rho,D p){V y;if(type==2){y.q1=sqrt(rho);y.p1=2*y.q1*p;y.q2=0;y.p2=sqrt(g2/a2);}else{y.q2=sqrt(rho);y.p2=2*y.q2*p;y.q1=0;y.p1=sqrt(g1/a1);}y.t=0;return y;}
// avance jusqu'a la prochaine collision : 1 (rho1=0), 2 (rho2=0) ; -1/-3 : fuite du corps 1/3 ; 0 probleme
static int suiv(V&y,D&h){int s1=0,s2=0;for(int it=0;it<200000;it++){D er;V z=dp(y,h,er);if(er>TOL){h*=max(.2,.9*pow(TOL/er,.2));continue;}D hu=h;h*=min(3.,.9*pow(TOL/(er+1e-300),.2));
   int c=0;if(y.q1*z.q1<0&&!(y.q1==0))c=1;if(y.q2*z.q2<0&&!(y.q2==0)){if(c){h=hu/3;continue;}c=2;}
   if(c){D lo=0,hi=hu,a=c==1?y.q1:y.q2,b=c==1?z.q1:z.q2,s=hu*a/(a-b);V w;for(int i=0;i<40;i++){w=dp(y,s,er);D q=c==1?w.q1:w.q2;if(fabs(q)<1e-15)break;if(q*a>0)lo=s;else hi=s;V k=f(w);D n=s-q/(c==1?k.q1:k.q2);if(!(n>lo&&n<hi))n=(lo+hi)/2;s=n;}y=w;if(c==1)y.q1=0;else y.q2=0;return c;}
   y=z;D A=y.q1*y.q1,B=y.q2*y.q2;if(!(A+B<1e12))return 0;
   int fu=fuite(y,A,B);if(fu)return fu;}
 (void)s1;(void)s2;return 0;}
