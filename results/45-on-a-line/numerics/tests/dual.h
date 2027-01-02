// meme champ, avec un vecteur tangent (nombres duaux)
#include "c3.h"
struct W{V y,v;};
static inline W fw(const W&w){const V&y=w.y,&v=w.v;W k;k.y=f(y);D A=y.q1*y.q1,B=y.q2*y.q2,S=A+B,dA=2*y.q1*v.q1,dB=2*y.q2*v.q2,S2=S*S,S3=S2*S;D G1=g3*B*B/S2,G2=g3*A*A/S2;D dG1=g3*2*B*(A*dB-B*dA)/S3,dG2=g3*2*A*(B*dA-A*dB)/S3;
 k.v.q1=2*a1*(v.p1*B+y.p1*dB)-a12*(v.p2*y.q1*y.q2+y.p2*v.q1*y.q2+y.p2*y.q1*v.q2);k.v.q2=2*a2*(v.p2*A+y.p2*dA)-a12*(v.p1*y.q1*y.q2+y.p1*v.q1*y.q2+y.p1*y.q1*v.q2);
 D E1=a2*y.p2*y.p2-g2-G1-hh_*B,E2=a1*y.p1*y.p1-g1-G2-hh_*A;D dE1=2*a2*y.p2*v.p2-dG1-hh_*dB,dE2=2*a1*y.p1*v.p1-dG2-hh_*dA;
 k.v.p1=a12*(v.p1*y.p2*y.q2+y.p1*v.p2*y.q2+y.p1*y.p2*v.q2)-2*(v.q1*E1+y.q1*dE1);k.v.p2=a12*(v.p1*y.p2*y.q1+y.p1*v.p2*y.q1+y.p1*y.p2*v.q1)-2*(v.q2*E2+y.q2*dE2);k.v.t=dA*B+A*dB;return k;}
static inline W aw(const W&w,D h,const W&k){return {ax(w.y,h,k.y),ax(w.v,h,k.v)};}
static W dw(const W&w,D h,D&err){W k1=fw(w),k2,k3,k4,k5,k6,k7;auto L=[&](initializer_list<pair<D,const W*>>l){W z=w;for(auto&q:l)z=aw(z,h*q.first,*q.second);return z;};
 k2=fw(L({{1./5,&k1}}));k3=fw(L({{3./40,&k1},{9./40,&k2}}));k4=fw(L({{44./45,&k1},{-56./15,&k2},{32./9,&k3}}));k5=fw(L({{19372./6561,&k1},{-25360./2187,&k2},{64448./6561,&k3},{-212./729,&k4}}));k6=fw(L({{9017./3168,&k1},{-355./33,&k2},{46732./5247,&k3},{49./176,&k4},{-5103./18656,&k5}}));
 W z=L({{35./384,&k1},{500./1113,&k3},{125./192,&k4},{-2187./6784,&k5},{11./84,&k6}});k7=fw(z);auto E=[&](D a,D c,D d,D e_,D g,D j){return fabs(h*(71./57600*a-71./16695*c+71./1920*d-17253./339200*e_+22./525*g-1./40*j));};
 err=max({E(k1.y.q1,k3.y.q1,k4.y.q1,k5.y.q1,k6.y.q1,k7.y.q1),E(k1.y.q2,k3.y.q2,k4.y.q2,k5.y.q2,k6.y.q2,k7.y.q2),E(k1.y.p1,k3.y.p1,k4.y.p1,k5.y.p1,k6.y.p1,k7.y.p1),E(k1.y.p2,k3.y.p2,k4.y.p2,k5.y.p2,k6.y.p2,k7.y.p2)});return z;}
// coordonnees de section : type c ; (rho,p) du spectateur et vecteur (drho,dp) projete
static void sec(const W&w,int c,D&rho,D&p,D&dr,D&dp_){V X=f(w.y);V v=w.v;D s=c==1?v.q1/X.q1:v.q2/X.q2;v=ax(v,-s,X);if(c==1){rho=w.y.q2*w.y.q2;p=w.y.p2/(2*w.y.q2);dr=2*w.y.q2*v.q2;dp_=v.p2/(2*w.y.q2)-w.y.p2*v.q2/(2*w.y.q2*w.y.q2);}else{rho=w.y.q1*w.y.q1;p=w.y.p1/(2*w.y.q1);dr=2*w.y.q1*v.q1;dp_=v.p1/(2*w.y.q1)-w.y.p1*v.q1/(2*w.y.q1*w.y.q1);}}
static W depw(int c,D rho,D p,D dr,D dpp){W w;w.y=dep(c,rho,p);w.v={0,0,0,0,0};if(c==1){w.v.q2=dr/(2*w.y.q2);w.v.p2=2*w.y.q2*dpp+2*w.v.q2*p;}else{w.v.q1=dr/(2*w.y.q1);w.v.p1=2*w.y.q1*dpp+2*w.v.q1*p;}return w;}
static int suw(W&w,D&h){for(int it=0;it<400000;it++){D er;W z=dw(w,h,er);if(er>TOL){h*=max(.2,.9*pow(TOL/er,.2));continue;}D hu=h;h*=min(3.,.9*pow(TOL/(er+1e-300),.2));const V&y=w.y;int c=0;if(y.q1*z.y.q1<0&&y.q1!=0)c=1;if(y.q2*z.y.q2<0&&y.q2!=0){if(c){h=hu/3;continue;}c=2;}
   if(c){D lo=0,hi=hu,a=c==1?y.q1:y.q2,b=c==1?z.y.q1:z.y.q2,s=hu*a/(a-b);W u;for(int i=0;i<40;i++){u=dw(w,s,er);D q=c==1?u.y.q1:u.y.q2;if(fabs(q)<1e-15)break;if(q*a>0)lo=s;else hi=s;V k=f(u.y);D n=s-q/(c==1?k.q1:k.q2);if(!(n>lo&&n<hi))n=(lo+hi)/2;s=n;}w=u;D rho,p,dr,dq;sec(w,c,rho,p,dr,dq);if(c==1)w.y.q1=0;else w.y.q2=0;return c;}
   w=z;D A=w.y.q1*w.y.q1,B=w.y.q2*w.y.q2;if(!(A+B<1e12))return 0;
   int fu=fuite(w.y,A,B);if(fu)return fu;}return 0;}
