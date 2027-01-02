// central configurations of n equal masses found from random starts (not a proof that the list is complete for n >= 8) : n, U, p1, p2
#include <cstdio>
#include <vector>
#include <map>
#include <random>
#include <cmath>
#include <cstdlib>
using namespace std; typedef vector<double> V; typedef vector<V> M;
bool solve(M A,V b,V&x){ int N=b.size(); for(int c=0;c<N;c++){ int p=c; for(int i=c;i<N;i++) if(fabs(A[i][c])>fabs(A[p][c])) p=i; if(fabs(A[p][c])<1e-11) return false; swap(A[p],A[c]);swap(b[p],b[c]); for(int i=c+1;i<N;i++){ double f=A[i][c]/A[c][c]; for(int k=c;k<N;k++) A[i][k]-=f*A[c][k]; b[i]-=f*b[c]; } } x.assign(N,0); for(int i=N-1;i>=0;i--){ double s=b[i]; for(int k=i+1;k<N;k++) s-=A[i][k]*x[k]; x[i]=s/A[i][i]; } return true; }
int main(int c,char**a){ int n0=atoi(a[1]),n1=atoi(a[2]),essais=atoi(a[3]); for(int n=n0;n<=n1;n++){ mt19937_64 g(7*n); normal_distribution<double> nd; map<long,V> L;
  for(int t=0;t<essais;t++){ V x(2*n); double e=pow(n,.33)*(.5+.7*(g()%1000)/1000.); for(auto&v:x) v=nd(g)*e; if(t<2){ int k=n-t; double s=t; for(int i=1;i<k;i++) s+=.25/sin(M_PI*i/k); s=cbrt(s); x.assign(2*n,0.0); for(int i=0;i<k;i++){x[2*i]=s*cos(2*M_PI*i/k);x[2*i+1]=s*sin(2*M_PI*i/k);} } // the regular polygon, without and with a body at the centre
    else if(t%50==0) for(int i=0;i<n;i++) x[2*i+1]*=1e-9; bool ok=false;
    for(int it=0;it<150;it++){ M A(2*n+1,V(2*n+1,0.0)); V b(2*n+1,0.0),d; for(int i=0;i<2*n;i++){A[i][i]=1;b[i]=-x[i];double J=(i%2==0)?-x[i+1]:x[i-1];A[i][2*n]=J;A[2*n][i]=J;}
      for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){double p=x[2*i]-x[2*j],q=x[2*i+1]-x[2*j+1],r2=p*p+q*q,w=pow(r2,-1.5),u=w/r2; b[2*i]+=p*w;b[2*i+1]+=q*w; double h[2][2]={{3*p*p*u-w,3*p*q*u},{3*p*q*u,3*q*q*u-w}}; for(int s=0;s<2;s++)for(int k=0;k<2;k++){A[2*i+s][2*i+k]+=h[s][k];A[2*i+s][2*j+k]-=h[s][k];}}
      if(!solve(A,b,d)) break; double m=0; for(int i=0;i<2*n;i++) m=max(m,fabs(d[i])); if(!(m<1e9)) break; double f=min(1.,.3/m); for(int i=0;i<2*n;i++) x[i]+=f*d[i]; if(m<1e-12){ok=true;break;} }
    if(!ok) continue; double U=0,rm=9,p1=2*n-3,p2=2*n-3; for(int i=0;i<n;i++){ double f=0,kr=0,ki=0,s=0; for(int j=0;j<n;j++)if(i!=j){double p=x[2*j]-x[2*i],q=x[2*j+1]-x[2*i+1],r=hypot(p,q),w=1/(r*r*r); U+=.5/r;rm=min(rm,r);f+=w;s+=5*w*w;kr+=(p*p-q*q)*w/r/r;ki+=2*p*q*w/r/r;} p1-=f;p2+=-6*f+s+.5*f*f+4.5*(kr*kr+ki*ki);} if(rm<1e-2) continue; long k=lround(U*1e6); if(!L.count(k)&&!L.count(k-1)&&!L.count(k+1)) L[k]={p1,p2}; }
  for(auto&k:L) printf("%d %.6f %.8g %.8g\n",n,k.first/1e6,k.second[0],k.second[1]); fflush(stdout);} }
