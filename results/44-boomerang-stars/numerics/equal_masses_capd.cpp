// Three EQUAL masses, isosceles problem (nu=1, e=1/2): two motions which come from infinity and cross the plane a different number of times
// before they go back to infinity. So the manifolds W^s and W^u of infinity do not coincide. Rigorous computation (CAPD).
#include <iostream>
#include "capd/capdlib.h"
using namespace capd; using namespace std;
// x'=a, a'=J2/(4x^3)-1/(4x^2)-nu x/(x^2+z^2)^{3/2}, z'=w, w'=-(2+nu) z/(x^2+z^2)^{3/2}; J2=1-e^2 ; h=-1/4
int orbit(interval nu,interval e2,double x0,double a0,bool retour,int sens){
 IMap f("par:n,j;var:x,a,z,w;fun:a,j/(4*x^3)-1/(4*x^2)-n*x*((x^2+z^2)^(-1.5)),w,-(2+n)*z*((x^2+z^2)^(-1.5));");
 f.setParameter("n",nu);f.setParameter("j",interval(1)-e2);
 IOdeSolver s(f,22);ITimeMap tm(s);tm.stopAfterStep(true);
 interval x(x0),a(sens*a0),J2=interval(1)-e2;interval Mz=2*nu/(2+nu);
 interval K=interval(-0.25)-a*a-J2/(4*x*x)+(1+4*nu)/(2*x);if(!(K>0)){cout<<"outside of the domain\n";return -2;}
 IVector y(4);y[0]=x;y[1]=a;y[2]=0;y[3]=sqrt(2*K/Mz);
 C0HORect2Set S(y);interval T(4000);int n=0;int signe=1;bool quitte=false;
 interval tp(0);
 do{IVector v=tm(T,S);interval tc=tm.getCurrentTime();const IOdeSolver::SolutionCurve& cu=s.getCurve();interval dom=interval(0,1)*s.getStep();int P=16;
  // zeros of z during the step: on each subinterval either z keeps its sign, or w does (then there is at most one zero)
  for(int i=0;i<P;i++){interval u=interval(i,i+1)/P*s.getStep();intersection(dom,u,u);IVector q=cu(u);
   if(signe*q[2]>0)continue;
   if(!(q[3]>0||q[3]<0)){cout<<"undecided\n";return -3;}
   IVector qf=cu(interval(i+1)/P*s.getStep());
   if(signe*qf[2]<0){n++;signe=-signe;}
   else if(!(signe*qf[2]>0)){ if(i==P-1 && false){} }
  }
  if(abs(v[2])>40 && signe*v[3]>0){interval Ez=v[3]*v[3]/2-(2+nu)/abs(v[2]);if(Ez>0.01){cout<<"  escape after "<<n<<" returns, t="<<tc.leftBound()<<"  E_z>="<<Ez.leftBound()<<"  width="<<diam(v[2]).rightBound()<<endl;return n;}}
 }while(!tm.completed());
 return -1;}
int main(int c,char**a){cout.precision(6);try{interval nu(1),e2=interval(1)/4;double L[2][2]={{atof(a[1]),atof(a[2])},{atof(a[3]),atof(a[4])}};
 for(auto&p:L){cout<<"start x="<<p[0]<<" x'="<<p[1]<<"\n past (time reversed):";int r=orbit(nu,e2,p[0],p[1],false,-1);cout<<" future:";int q=orbit(nu,e2,p[0],p[1],false,1);cout<<" => comes from infinity: "<<(r==0)<<", returns before the escape: "<<q<<"\n";}
 }catch(exception&e){cout<<e.what()<<endl;}}
