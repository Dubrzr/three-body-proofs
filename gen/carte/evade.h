#pragma once
// critere d'evasion de l'etoile k (0,1,2), en variables du moteur : y=(a1,b1,a2,b2,a3,b3), E, w, Pi
struct Cri{double p1,X,lam,c2;};
static bool critD(const E6&y,const Par&q,int k,double&marge){double E=q.E,w=q.w;double U[3]={y[0]*y[0],E*y[2]*y[2],E*w*y[4]*y[4]};double s=U[0]+U[1]+U[2],r[3]={U[1]+U[2],U[0]+U[2],U[0]+U[1]};double mu1=y[4]*y[3]-y[2]*y[5],mu2=y[0]*y[5]-E*y[4]*y[1],mu3=E*y[2]*y[1]-y[0]*y[3];
 double Q[3]={2*y[0]*(s*r[0]*y[1]+y[2]*r[2]*mu3-w*y[4]*r[1]*mu2),2*y[2]*(s*r[1]*y[3]+E*w*y[4]*r[0]*mu1-y[0]*r[2]*mu3),2*w*y[4]*(s*r[2]*y[5]+y[0]*r[1]*mu2-E*y[2]*r[0]*mu1)};
 int i=(k+1)%3,l=(k+2)%3;double X=(r[i]*r[i]+r[l]*r[l])*.5-r[k]*r[k]*.25,p1=r[i]*(Q[l]+Q[k])+r[l]*(Q[k]+Q[i])-r[k]*(Q[i]+Q[l])*.5,J=8*r[0]*r[1]*r[2];if(!(p1>0)||!(X>0)||!(r[k]*q.Pi<.98*E))return false;double g=E*p1*p1*(4*q.Pi*q.Pi*X-E*E),d=12*q.Pi*q.Pi*2*X*sqrt(X)*J*J;marge=g/d;return g>1.05*d;}
static int evD(const E6&z,const Par&q){double m;for(int k=0;k<3;k++)if(critD(z,q,k,m))return k;return -1;}
static double bas(const TM&x){return x.c0()-(x.s-fabs(x.c0()))-x.e;}
static int DEV=8;
static bool critTM(const Etat&S,int k){E6 z;for(int i=0;i<6;i++)z[i]=S.P[i].c0();Par q={S.E.c0(),S.w.c0(),S.Pi.c0()};double mg;if(!critD(z,q,k,mg))return false;int D=DEV;TM y[6];for(int i=0;i<6;i++){y[i]=tronq(S.P[i],D);double r=0;for(int j=0;j<6;j++)r+=fabs(S.B[i][j])*S.rho[j];y[i].e+=r;}
 TM E=tronq(S.E,D),w=tronq(S.w,D),Pi=tronq(S.Pi,D);auto M=[&](const TM&a,const TM&b){return mul(a,b,D);};TM U0=M(y[0],y[0]),U1=M(E,M(y[2],y[2])),Ew=M(E,w),U2=M(Ew,M(y[4],y[4]));TM r[3]={add(U1,U2),add(U0,U2),add(U0,U1)},s=add(U0,r[0]);
 TM mu1=add(M(y[4],y[3]),M(y[2],y[5]),-1),mu2=add(M(y[0],y[5]),M(E,M(y[4],y[1])),-1),mu3=add(M(E,M(y[2],y[1])),M(y[0],y[3]),-1);TM r1m1=M(r[0],mu1),r2m2=M(r[1],mu2),r3m3=M(r[2],mu3);
 TM Q[3];Q[0]=M(sca(y[0],2),add(add(M(M(s,r[0]),y[1]),M(y[2],r3m3)),M(M(w,y[4]),r2m2),-1));Q[1]=M(sca(y[2],2),add(add(M(M(s,r[1]),y[3]),M(M(Ew,y[4]),r1m1)),M(y[0],r3m3),-1));Q[2]=M(sca(M(w,y[4]),2),add(add(M(M(s,r[2]),y[5]),M(y[0],r2m2)),M(M(E,y[2]),r1m1),-1));
 int i=(k+1)%3,l=(k+2)%3;TM X=add(sca(add(M(r[i],r[i]),M(r[l],r[l])),.5),sca(M(r[k],r[k]),.25),-1),p1=add(add(M(r[i],add(Q[l],Q[k])),M(r[l],add(Q[k],Q[i]))),sca(M(r[k],add(Q[i],Q[l])),.5),-1);
 if(!(bas(p1)>0)||!(bas(X)>0)||!(bas(add(E,M(r[k],Pi),-1))>0))return false;TM J=M(M(r[0],r[1]),r[2]),P2=M(Pi,Pi);double x0=sqrt(X.c0());x0=ldexp(round(ldexp(x0,6)),-6);if(!(x0>0))return false;TM g=M(M(E,M(p1,p1)),add(sca(M(P2,X),4),M(E,E),-1)),d=sca(M(M(P2,M(X,add(X,cst(x0*x0)))),M(J,J)),768/x0);TM W=add(g,d,-1);double ma=(W.s-fabs(W.c0())+W.e);return W.c0()-1.05*ma>0&&p1.c0()-1.05*(p1.s-fabs(p1.c0())+p1.e)>0;}
static int evTM(const Etat&S){for(int k=0;k<3;k++)if(critTM(S,k))return k;return -1;}
