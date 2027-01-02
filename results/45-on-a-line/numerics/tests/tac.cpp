// ordinary precision : random trials of the statements (A) and (C)
#include "dual.h"
#include <random>
#include <ctime>
static D mu3;
static bool un(D y,D v,int&k,D&yy,D&vv){V s=dep(1,y,mu3*v);D h=.003*y;k=suiv(s,h);if(k!=1)return false;yy=s.q2*s.q2;vv=s.p2/(2*s.q2)/mu3;return true;}
int main(int c,char**a){mt19937_64 g(atoi(a[1]));int sec=atoi(a[2]);uniform_real_distribution<D>R(0,1);TOL=1e-12;long nA=0,bA=0,nC=0,sC=0,mC=0,bC=0,xx=0;D mg=9;auto t0=time(0);
 while(time(0)-t0<sec){D al=R(g)<.3?pow(10,-4+3*R(g)):R(g)/11;al=min(al,1./11);D la=R(g)<.1?1e-4:.1*R(g);D Y=al<=.025?1.12:al<=.05?1.10:al<=.07?1.08:1.06,Mt=1+al*la;masses(1-al,al,al*la);mu3=M3*(M1+M2)/(M1+M2+M3);
  {D eta=Y*R(g),v=-3.5*R(g);hh_=-M1*M2*eta;V s=dep(1,1,mu3*v);D h=.003;int k=suiv(s,h),n=0,r=0;nA++;if(k!=2){bA++;printf("A : first collision %d, m %g l %g eta %g v %g\n",k,al,la,eta,v);}else{for(n=1;;){r=suiv(s,h);if(r==2)n++;if(r<=0||n>1)break;}if(!(r==-3&&n==1)){if(r==0&&n==1)xx++;else{bA++;printf("A : end %d, meetings %d, m %g l %g eta %g v %g\n",r,n,al,la,eta,v);}}}}
  {hh_=-M1*M2;D y=Y*pow(R(g)<.5?3./Y:40.,R(g)),V0=sqrt(2*Mt*(M1/(y+M2)+M2/(y-M1))),v=V0*(2*R(g)-1),y1,v1,p[4][2];int k;nC++;if(!un(y,v,k,y1,v1)){mC++;if(y>=3.3){bC++;printf("C : meeting from y %g v %g\n",y,v);}continue;}if(y1<Y){sC++;continue;}D h=2e-5*y,z=2e-5*V0;bool o=un(y+h,v,k,p[0][0],p[0][1])&&un(y-h,v,k,p[1][0],p[1][1])&&un(y,v+z,k,p[2][0],p[2][1])&&un(y,v-z,k,p[3][0],p[3][1]);if(!o){xx++;continue;}
   D d[4]={(p[0][0]-p[1][0])/2/h,(p[0][1]-p[1][1])/2/h*y*y*y,(p[2][0]-p[3][0])/2/z,(p[2][1]-p[3][1])/2/z};for(D q:d){mg=min(mg,q);if(!(q>0)){bC++;printf("C : sign, m %g l %g y %g v %g : %g %g %g %g\n",al,la,y,v,d[0],d[1],d[2],d[3]);break;}}}}
 printf("(A) %ld trials, %ld exceptions ; (C) %ld trials (%ld end with a meeting, %ld under Y), %ld exceptions, smallest derivative %.3f ; not decided %ld\n",nA,bA,nC,mC,sC,bC,mg,xx);}
