// ordinary precision : for every task of results.txt, random states of its box, followed with the second program ; the values must lie inside the bounds given by the rigorous program
#include "dual.h"
#include <random>
#include <fstream>
#include <sstream>
#include <iostream>
#include <map>
static D mu3;static D Eb(const V&y,D r1,D p1){D mu=M1*(M2+M3)/(M1+M2+M3);return (hh_-(p1*p1/(2*mu)-M1*(M2+M3)/r1))*(M2+M3)/(M2*M3);}
static int un(D y,D v,D*o){V s=dep(1,y,mu3*v);D h=.003*y;int k=suiv(s,h);if(k==2){D p1=s.p1/(2*s.q1),r=s.q1*s.q1;o[0]=Eb(s,r,p1);o[1]=p1*(M1+M2+M3)/(M1*(M2+M3));}else if(k==1){o[0]=s.q2*s.q2;o[1]=s.p2/(2*s.q2)/mu3;}return k;}
static D ap(const string&l,const string&k){size_t i=l.find(k);if(i==string::npos){cerr<<"?"<<k<<endl;exit(3);}return atof(l.c_str()+i+k.size());}
int main(int c,char**a){ifstream f(a[1]);int N=atoi(a[2]),part=atoi(a[3]),np=atoi(a[4]);mt19937_64 g(17+part);uniform_real_distribution<D>R(0,1);TOL=1e-12;string l;map<char,long>nt,nv,nb;int num=0;
 while(getline(f,l)){if(num++%np!=part)continue;size_t q=l.find("| OK");if(q==string::npos)continue;stringstream w(l);char T;D A[12];w>>T;for(int i=0;i<8;i++)w>>A[i];D X[5]={0};if(T=='H')for(int i=0;i<4;i++)w>>X[i];else if(T=='F')w>>X[0];nt[T]++;string r=l.substr(q);
  for(int n=0;n<N;n++){D m=A[0]+(A[1]-A[0])*R(g),la=A[2]+(A[3]-A[2])*R(g);m=max(m,1e-5);la=max(la,1e-3);masses(1-m,m,m*la);mu3=M3*(M1+M2)/(M1+M2+M3);D Mt=1+m*la;hh_=-M1*M2;D o[2],p[4][2];
   if(T=='I'){hh_=-M1*M2*(A[4]+(A[5]-A[4])*R(g));if(un(1,-3.5*R(g),o)!=2||o[0]<ap(r,"min E ")-1e-7){nb[T]++;cout<<"A LOOK "<<l.substr(0,60)<<endl;}nv[T]++;continue;}
   D y=A[4]+(A[5]-A[4])*R(g);if(T=='G')y=1/max(y,.02);D V0=sqrt(2*Mt*(M1/(y+M2)+M2/(y-M1))),v=V0*(2*R(g)-1);int k=un(y,v,o);D h=2e-5*y,z=2e-5*V0;
   if(T=='H'){if(k!=2)continue;D E=o[0],u=o[1],U=X[0]+X[1]*A[1],s1=X[2]+X[3]*A[1],S=max(0.,min(min(U+s1*E,.48+.35*E),min(.78+.1*E,1.45)));if(u<-S)continue;nv[T]++;bool bad=u>ap(r,"max u ")+1e-7||E<ap(r,"min E ")-1e-7;
     if(un(y+h,v,p[0])==2&&un(y-h,v,p[1])==2&&un(y,v+z,p[2])==2&&un(y,v-z,p[3])==2){D e=ap(r,"dE-(u/2)du "),w2=ap(r,"du+(u/2)dE ");for(int i=0;i<2;i++){D d=i?2*z:2*h,Ed=(p[2*i][0]-p[2*i+1][0])/d,ud=(p[2*i][1]-p[2*i+1][1])/d;if(Ed-u/2*ud>e+1e-6||ud+u/2*Ed>w2+1e-6)bad=true;}}if(bad){nb[T]++;cout<<"B LOOK "<<l.substr(0,70)<<" y "<<y<<" v "<<v<<" E "<<E<<" u "<<u<<endl;}}
   else{D Y=T=='F'?X[0]:0;if(k!=1){if(T=='G'||A[4]>=3.3){nb[T]++;cout<<"C LOOK meeting"<<endl;}continue;}if(o[0]<Y)continue;if(!(un(y+h,v,p[0])==1&&un(y-h,v,p[1])==1&&un(y,v+z,p[2])==1&&un(y,v-z,p[3])==1))continue;nv[T]++;D d[4]={(p[0][0]-p[1][0])/2/h,(p[0][1]-p[1][1])/2/h*(T=='G'?y*y*y:1),(p[2][0]-p[3][0])/2/z,(p[2][1]-p[3][1])/2/z},b[4]={ap(r,"min dy'/dy "),T=='G'?ap(r,"(dv'/dy)/p^3 "):ap(r,"dv'/dy "),ap(r,"dy'/dv "),ap(r,"dv'/dv ")};bool bad=false;for(int i=0;i<4;i++)if(d[i]<b[i]-2e-6*(T=='G'?y*y*y:1))bad=true;if(bad){nb[T]++;cout<<"C LOOK "<<l.substr(0,60)<<" y "<<y<<" v "<<v<<" : "<<d[0]<<" "<<d[1]<<" "<<d[2]<<" "<<d[3]<<endl;}}}}
 for(auto&t:nt)cout<<t.first<<" : "<<t.second<<" tasks, "<<nv[t.first]<<" states compared, "<<nb[t.first]<<" outside the bounds"<<endl;}
