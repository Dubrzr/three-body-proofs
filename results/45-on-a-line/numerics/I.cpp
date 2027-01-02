#include "ligne.h"
// (I). By scaling y=1 and the energy is -eta*m1*m2, 0<=eta<=Y0. For every state (1,v), -6<=v<=0 : body 3 meets body 2 once, then leaves for ever.
int main(int c,char**a){if(c<10){cout<<"I m0 m1 l0 l1 eta0 eta1 v0 v1 prof"<<endl;return 2;}cout.precision(5);double A[8];for(int i=0;i<8;i++)A[i]=atof(a[i+1]);int prof=atoi(a[9]);
 struct B{double x[8];int d;};const double ech[4]={.01,.05,.1,.1};auto larg=[&](const B&b,int i){double w=b.x[2*i+1]-b.x[2*i];return w/(i?ech[i]:std::min(ech[0],4*b.x[0]+4e-4));};vector<B>L;{B b;for(int i=0;i<8;i++)b.x[i]=A[i];b.d=0;L.push_back(b);}long tot=0,ok=0;int dm=0;double Em=9;
 auto coupe=[&](const B&b){int k=0;double w=-1;for(int i=0;i<4;i++){double z=larg(b,i);if(z>w){w=z;k=i;}}B p=b,q=b;p.x[2*k+1]=q.x[2*k]=(b.x[2*k]+b.x[2*k+1])/2;p.d=q.d=b.d+1;L.push_back(p);L.push_back(q);};
 while(!L.empty()){B b=L.back();L.pop_back();double w=0;for(int i=0;i<4;i++)w=std::max(w,larg(b,i));if(w>1.0001){coupe(b);continue;}tot++;interval m(b.x[0],b.x[1]),l(b.x[2],b.x[3]),h(b.x[4],b.x[5]),v(b.x[6],b.x[7]);
  bool r=false;int dg=0;{std::unique_ptr<Passe>P(new Passe);try{IVector X(5),z;IMatrix Y(3,2);X[0]=h;X[1]=1;X[2]=v;X[3]=m;X[4]=l;Etat F;int k=P->contact(depart(X),z,Y,false,&F);if(k==1&&z[0]>0&&P->sortie(F,h)==1){r=true;ok++;Em=std::min(Em,lo(z[0]));}}catch(std::exception&x){dg=99;}if(!dg)dg=P->diag;}
  if(r){dm=std::max(dm,b.d);continue;}if(w<std::pow(2.,-prof)){cout<<"ECHEC I m "<<m<<" l "<<l<<" eta "<<h<<" v "<<v<<" diag "<<dg<<endl;return 1;}coupe(b);}
 cout<<"OK I m "<<A[0]<<" "<<A[1]<<" l "<<A[2]<<" "<<A[3]<<" eta "<<A[4]<<" "<<A[5]<<" v "<<A[6]<<" "<<A[7]<<" : boites "<<tot<<" verifiees "<<ok<<" prof "<<dm<<" ; min E "<<Em<<endl;return 0;}
