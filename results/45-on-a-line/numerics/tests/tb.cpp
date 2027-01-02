#include "dual.h"
#include <random>
#include <ctime>
// essai dense de (B) (calcul ordinaire) : masses, y, v au hasard ; compte les violations
static D mu3,Mt;
static D Eb(const V&y){D r1=y.q1*y.q1,p1=y.p1/(2*y.q1);D mu=M1*(M2+M3)/(M1+M2+M3);return (hh_-(p1*p1/(2*mu)-M1*(M2+M3)/r1))*(M2+M3)/(M2*M3);}
static D Ux(const V&y){D p1=y.p1/(2*y.q1);D mu=M1*(M2+M3)/(M1+M2+M3);return p1/mu;}
static bool ev(D y,D v,D&E,D&u,D&r){V s=dep(1,y,mu3*v);D h=.003*y;int k=suiv(s,h);if(k!=2)return false;E=Eb(s);u=Ux(s);r=s.q1*s.q1;return true;}
static D U[][3]={{0,-.12,2.2},{.005,-.08,2.2},{.01,-.03,2.2},{.015,.02,2.2},{.025,.12,2.2},{.04,.22,2.0},{.05,.29,1.9},{.06,.33,1.7},{.07,.39,1.7},{.08,.42,1.6},{.0909091,.45,1.5}};
static D Mi[]={0,1e-4,2e-4,4e-4,8e-4,.0016,.0032,.006,.010,.014,.018,.0215,.025,.029,.033,.037,.041,.0455,.05,.054,.058,.062,.066,.07,.074,.078,.082,.0865,.0909091};
int main(int c,char**a){mt19937_64 g(atoi(a[1]));int sec=atoi(a[2]);uniform_real_distribution<D>R(0,1);TOL=1e-12;long n=0,k=0,bad[5]={0};D mg=9,mk=9,mS=9;auto t0=time(0);while(time(0)-t0<sec){D al=R(g)<.3?pow(10,-4+3*R(g)):R(g)/11;al=min(al,1./11);D la=R(g)<.1?1e-4:.1*R(g);int i=0;while(Mi[i+1]<al)i++;D mb=Mi[i+1];int j=0;while(U[j+1][0]<mb)j++;D t=(mb-U[j][0])/(U[j+1][0]-U[j][0]),ua=U[j][1]+t*(U[j+1][1]-U[j][1]),ub=U[j][2]+t*(U[j+1][2]-U[j][2]);D Y=mb<=.025?1.12:mb<=.05?1.10:mb<=.07?1.08:1.06;
 masses(1-al,al,al*la);hh_=-M1*M2;mu3=M3*(M1+M2)/(M1+M2+M3);Mt=M1+M2+M3;D y=Y+(3.3-Y)*pow(R(g),2),V=sqrt(2*Mt*(M1/(y+M2)+M2/(y-M1))),v=V*(2*R(g)-1),E,u,r;n++;if(!ev(y,v,E,u,r))continue;k++;auto S=[&](D E){return max(0.,min(min(ua+ub*E,.48+.35*E),min(.78+.1*E,1.45)));};D s=S(E);mS=min(mS,s-u);if(u>s){bad[0]++;printf("u>S %g %g %g %g E %g u %g\n",al,la,y,v,E,u);}if(u<-s)continue;
 D h=1e-5,e1,e2,e3,e4,u1,u2,u3,u4,x;if(!ev(y+h,v,e1,u1,x)||!ev(y-h,v,e2,u2,x)||!ev(y,v+h,e3,u3,x)||!ev(y,v-h,e4,u4,x)){bad[4]++;continue;}D Ey=(e1-e2)/2/h,Ev=(e3-e4)/2/h,uy=(u1-u2)/2/h,uv=(u3-u4)/2/h;D q[4]={Ey-u/2*uy,Ev-u/2*uv,uy+u/2*Ey,uv+u/2*Ev};for(D z:q){mg=min(mg,-z);if(z>=0){bad[1]++;printf("signe %g %g %g %g\n",al,la,y,v);}}
 if(E<=0){D sg=M2+M3,Tb=2*M_PI*sg/pow(-2*E,1.5),X=r,d=u*u*X/(2*Mt),xm=X/(1-d),ps=asin(sqrt(d))+sqrt(d*(1-d)),Tf=pow(xm,1.5)/sqrt(2*Mt)*(M_PI/2+(u>0?ps:-ps));mk=min(mk,Tb/Tf);if(Tb<=Tf){bad[2]++;printf("K' %g %g %g %g\n",al,la,y,v);}}}
 printf("tires %ld, rencontres %ld ; violations u>S %ld signes %ld temps %ld (bord %ld) ; marges : S-u %.4f, signes %.4f, Tb/Tf %.3f\n",n,k,bad[0],bad[1],bad[2],bad[4],mS,mg,mk);}
