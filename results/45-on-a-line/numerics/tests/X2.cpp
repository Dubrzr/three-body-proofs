#include "ligne.h"
int main(){cout.precision(13);double m,l,y,v;while(std::cin>>m>>l>>y>>v){IVector X(5),z;IMatrix Y(3,2);X[0]=1;X[1]=y;X[2]=v;X[3]=m;X[4]=l;int k=-1;{Passe P;try{k=P.contact(depart(X),z,Y,false);}catch(std::exception&x){k=-1;}}if(k!=1){cout<<"-"<<endl;continue;}interval t[7]={z[0],z[1],z[2],Y[0][0],Y[0][1],Y[2][0],Y[2][1]};for(auto&x:t)cout<<lo(x)<<" "<<up(x)<<" ";cout<<endl;}}
