// The same lemma with an independent tool, the library CAPD. Variable u, z'=q v, v'=-q z/d^{3/2}, J'=sin u q/d^{3/2}, q=1-e cos u, d=z^2+q^2/4.
#include <iostream>
#include "capd/capdlib.h"
using namespace capd; using namespace std;
int main(int c,char**a){int N=atoi(a[1]);IMap f("par:e;var:z,v,J,u;fun:(1-e*cos(u))*v,-(1-e*cos(u))*z*((z^2+(1-e*cos(u))^2/4)^(-1.5)),sin(u)*(1-e*cos(u))*((z^2+(1-e*cos(u))^2/4)^(-1.5)),1;");
 IOdeSolver s(f,16);ITimeMap tm(s);double m1=1e9,m2=1e9;interval pi=interval::pi();
 for(int k=0;k<N;k++){interval e=interval(k,k+1)/N;f.setParameter("e",e);for(int sg=1;sg>=-1;sg-=2){IVector y(4);y[0]=0;y[1]=2;y[2]=0;y[3]=sg*pi/2;C0HORect2Set S(y);IVector v=tm(pi,S);
   interval z3=v[0]*v[0]*v[0];if(sg>0)m1=std::min<double>(m1,(v[2]-1/z3).leftBound());else m2=std::min<double>(m2,(-(v[2]+(1+e/2)/z3)).leftBound());}}
 cout<<"CAPD, "<<N<<" slices of e in [0,1]: margin (i) = "<<m1<<"   margin (ii) = "<<m2<<endl;}
