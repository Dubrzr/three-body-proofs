#include "ligne.h"
// (H). eta=1. For every state (y,v), y0<=y<=y1, |v|<=V(y), whose next collision is 2-3, at this collision (E,X,u) :
//  either u<-S(E), or : u<=S(E), dE-(u/2)du<0 and du+(u/2)dE<0 for the derivatives d=d/dy and d=d/dv, and, if E<=0 is possible, the return time of the pair (2,3) is > the time of fall on body 1 [no second collision 2-3]
int main(int c,char**a){if(c<14){cout<<"H m0 m1 l0 l1 y0 y1 v0 v1 U1a U1b s1a s1b prof : S(E) uses U1=U1a+U1b*m, s1=s1a+s1b*m (m = m1, the largest mass)"<<endl;return 2;}cout.precision(5);double A[8];for(int i=0;i<8;i++)A[i]=atof(a[i+1]);double Ua=atof(a[9]),Ub=atof(a[10]),sa=atof(a[11]),sb=atof(a[12]);int prof=atoi(a[13]);
 struct B{double x[8];int d;};const double ech[4]={.006,.03,.05,.05};auto larg=[&](const B&b,int i){double w=b.x[2*i+1]-b.x[2*i];return w/(i?ech[i]:std::min(ech[0],4*b.x[0]+4e-4));};/* natural sizes of a box in m,l,y,v */vector<B>L;{B b;for(int i=0;i<8;i++)b.x[i]=A[i];b.d=0;L.push_back(b);}
 SU=Ua+Ub*A[1];SS=sa+sb*A[1];long tot=0,ok=0,hors=0,av=0;int dm=0;double umax=-9,emin=9,mE=-9,mU=-9;
 auto coupe=[&](const B&b){int k=0;double w=-1;for(int i=0;i<4;i++){double z=larg(b,i);if(z>w){w=z;k=i;}}B p=b,q=b;p.x[2*k+1]=q.x[2*k]=(b.x[2*k]+b.x[2*k+1])/2;p.d=q.d=b.d+1;L.push_back(p);L.push_back(q);};
 while(!L.empty()){B b=L.back();L.pop_back();double w=0;for(int i=0;i<4;i++)w=std::max(w,larg(b,i));interval m(b.x[0],b.x[1]),l(b.x[2],b.x[3]),y(b.x[4],b.x[5]),v(b.x[6],b.x[7]);if(sqr(v)/2>up(Vh(interval(b.x[4]),m,l))){hors++;continue;}if(w>1.0001){coupe(b);continue;}tot++;
  bool r=false;int dg=0;{std::unique_ptr<Passe>P(new Passe);try{IVector X(5),z;IMatrix Y(3,2);X[0]=1;X[1]=y;X[2]=v;X[3]=m;X[4]=l;int k=P->contact(depart(X),z,Y);if(k>=2){r=true;av++;}else if(k==1){interval q0=z[2]/2,a0=Y[2][0]+q0*Y[0][0],a1=Y[2][1]+q0*Y[0][1],b0=Y[0][0]-q0*Y[2][0],b1=Y[0][1]-q0*Y[2][1];bool s=b0<0&&b1<0&&a0<0&&a1<0,nul=lo(z[0])<=0;
    if(s&&nul){interval e(-lo(z[0])),sg=m*(1+l),M=1+m*l,x(up(z[1])),uu(up(z[2])),d=sqr(uu)*x/(2*M);if(e>0){interval Tb=2*interval::pi()*sg/(2*e*sqrt(2*e));if(!(d<1))s=false;else{interval xm=x/(1-d),ps=uu<0?-sqrt(d)*(1+sqrt(1-d)):interval(2.5708)*sqrt(d);if(!(Tb>xm*sqrt(xm)/sqrt(2*M)*(interval::pi()/2+ps)))s=false;}}}
    bool st=stopS(z[0],z[2]);if(!(up(z[2])<=lo(Sf(lo(z[0])))))s=false;if(s||st){r=true;if(st)av++;else{ok++;umax=std::max(umax,up(z[2]));emin=std::min(emin,lo(z[0]));mE=std::max(mE,std::max(up(b0),up(b1)));mU=std::max(mU,std::max(up(a0),up(a1)));}}}}catch(std::exception&x){dg=99;}if(!dg)dg=P->diag;}
  if(r){if(b.d>dm)dm=b.d;
#ifdef HIST
   static long H[40];H[(int)((b.x[6]+1.95)/.1)]++;if(L.empty()){for(int i=0;i<39;i++)if(H[i])cout<<-1.95+.1*i<<":"<<H[i]<<" ";cout<<endl;}
#endif
   continue;}
  if(w<std::pow(2.,-prof)){cout<<"ECHEC H m "<<m<<" l "<<l<<" y "<<y<<" v "<<v<<" diag "<<dg<<endl;return 1;}coupe(b);}
 cout<<"OK H m "<<A[0]<<" "<<A[1]<<" l "<<A[2]<<" "<<A[3]<<" y "<<A[4]<<" "<<A[5]<<" v "<<A[6]<<" "<<A[7]<<" : boites "<<tot<<" verifiees "<<ok<<" arretees "<<av<<" hors "<<hors<<" prof "<<dm<<" ; max u "<<umax<<" ; min E "<<emin<<" ; dE-(u/2)du "<<mE<<" du+(u/2)dE "<<mU<<endl;return 0;}
