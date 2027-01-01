#include "sit.h"
static D uDe(D t){D u=t;for(int i=0;i<60;i++){D d=(u-e_*sin(u)-t)/(1-e_*cos(u));u-=d;if(fabs(d)<1e-14)break;}return u;}
static D tDe(D u){return u-e_*sin(u);}
int main(int c,char**a){e_=atof(a[1]);int N=atoi(a[2]),M=atoi(a[3]);D T0=atof(a[4]),T1=atof(a[5]);const int G=240;vector<D>vs(G);
 // speed of escape: bisection, then refined with the final energy (trips of 2000 periods at most)
 for(int i=0;i<G;i++){D u0=uDe(2*M_PI*i/G),A=.5,B=6;for(int k=0;k<44;k++){D m=(A+B)/2,x,y;int r=suiv(u0,m,x,y,2*M_PI*3000);if(r==0)B=m;else A=m;}vs[i]=(A+B)/2;}
 auto V=[&](D t){D x=t/(2*M_PI);x-=floor(x);x*=G;int i=(int)x%G;D f=x-(int)x;int p=(i+G-1)%G,q=(i+1)%G,r=(i+2)%G;return vs[i]+f*(vs[q]-vs[p])/2+f*f*(vs[p]-2.5*vs[i]+2*vs[q]-.5*vs[r])+f*f*f*(-.5*vs[p]+1.5*vs[i]-1.5*vs[q]+.5*vs[r]);};
 vector<unsigned char>im(N*M);
 for(int i=0;i<N;i++){D t=2*M_PI*(i+.5)/N,u=uDe(t),vm=V(t);const int Q=500;vector<D>Ts,S;D sa=.5*pow(T0-1.5,-2./3)/vm*1.3,sb=.5*pow(T1+1.5,-2./3)/vm*.75;for(int k=0;k<=Q;k++){D s=sa*pow(sb/sa,(D)k/Q),u1,v1;int r=suiv(u,vm-s,u1,v1,2*M_PI*400);if(r==1){Ts.push_back((tDe(u1)-t)/(2*M_PI));S.push_back(log(s));}}
  for(int j=0;j<M;j++){D but=T0+(T1-T0)*(j+.5)/M;size_t k=lower_bound(Ts.begin(),Ts.end(),but)-Ts.begin();if(k==0||k>=Ts.size())continue;D f=(but-Ts[k-1])/(Ts[k]-Ts[k-1]);D v=vm-exp(S[k-1]+f*(S[k]-S[k-1]));D u1,v1;int r=suiv(u,v,u1,v1,2*M_PI*400);im[j*N+i]=v>=V(-t)?1:r!=1?0:v1<V(tDe(u1))?3:2;}}
 FILE*f=fopen(a[6],"wb");fwrite(im.data(),1,N*M,f);fclose(f);}
