// n = 3,...,7 equal masses : finds the central configurations (angular velocity 1), proves that each one exists (Krawczyk),
// and encloses the two traces p1, p2. Spectral stability would need p1 >= 0 and 0 <= p2 <= p1^2.
#include "iv.h"
#include <cstdio>
#include <vector>
#include <map>
#include <random>
using namespace std;
typedef vector<double> V; typedef vector<V> M; typedef vector<I> IV; typedef vector<IV> IM;
template<class T> void field(int n,const vector<T>&x,vector<T>&F){ F.assign(2*n,T(0.0)); for(int i=0;i<2*n;i++) F[i]=x[i]; for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(i!=j){ T a=x[2*i]-x[2*j],b=x[2*i+1]-x[2*j+1]; T r2=sqr(a)+sqr(b); T w=inv(r2*sqrtI(r2)); F[2*i]=F[2*i]-a*w; F[2*i+1]=F[2*i+1]-b*w; } }
template<class T> void jac(int n,const vector<T>&x,vector<vector<T>>&D){ D.assign(2*n,vector<T>(2*n,T(0.0))); for(int i=0;i<2*n;i++) D[i][i]=T(1.0); // D = 1 + S
  for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(i!=j){ T a=x[2*i]-x[2*j],b=x[2*i+1]-x[2*j+1]; T r2=sqr(a)+sqr(b); T w=inv(r2*sqrtI(r2)); T u=w*inv(r2); T h[2][2]={{sqr(a)*u*3.0-w,a*b*u*3.0},{a*b*u*3.0,sqr(b)*u*3.0-w}}; for(int p=0;p<2;p++)for(int q=0;q<2;q++){ D[2*i+p][2*i+q]=D[2*i+p][2*i+q]+h[p][q]; D[2*i+p][2*j+q]=D[2*i+p][2*j+q]-h[p][q]; } } }
bool solve(M A,V b,V&x){ int N=b.size(); for(int c=0;c<N;c++){ int p=c; for(int i=c;i<N;i++) if(fabs(A[i][c])>fabs(A[p][c])) p=i; if(fabs(A[p][c])<1e-11) return false; swap(A[p],A[c]);swap(b[p],b[c]); for(int i=c+1;i<N;i++){ double f=A[i][c]/A[c][c]; for(int k=c;k<N;k++) A[i][k]-=f*A[c][k]; b[i]-=f*b[c]; } } x.assign(N,0); for(int i=N-1;i>=0;i--){ double s=b[i]; for(int k=i+1;k<N;k++) s-=A[i][k]*x[k]; x[i]=s/A[i][i]; } return true; }
M invm(const M&A){ int N=A.size(); M R(N,V(N)); for(int c=0;c<N;c++){ V e(N,0.0),x; e[c]=1; if(!solve(A,e,x)) return M(); for(int i=0;i<N;i++) R[i][c]=x[i]; } return R; }
// bordered system : unknowns x (2n) and s ; equations x_i - sum w (x_i-x_j) + s J x0_i = 0, <x, J x0> = 0 ; the torque identity gives s = 0
int main(){ int attendu[8]={0,0,0,2,4,5,9,14}; bool tout=true; for(int n=3;n<=7;n++){ mt19937_64 g(7*n); normal_distribution<double> nd; map<long,V> L; int essais=n<7?4000:20000;
    for(int t=0;t<essais;t++){ V x(2*n); double e=pow(n,.33)*(.5+.7*(g()%1000)/1000.); for(auto&v:x) v=nd(g)*e; if(t%5==0) for(int i=0;i<n;i++) x[2*i+1]*=1e-9; bool ok=false;
      for(int it=0;it<200;it++){ V F; M D; field(n,x,F); jac(n,x,D); // D here is 1+S = derivative of x + grad U ; F = x - sum w(x_i-x_j)
        M A(2*n+1,V(2*n+1,0.0)); V b(2*n+1,0.0),d; for(int i=0;i<2*n;i++){ for(int j=0;j<2*n;j++) A[i][j]=D[i][j]; b[i]=-F[i]; double Jx=(i%2==0)?-x[i+1]:x[i-1]; A[i][2*n]=Jx; A[2*n][i]=Jx; } if(!solve(A,b,d)) break; double m=0; for(int i=0;i<2*n;i++) m=max(m,fabs(d[i])); if(!(m<1e9)) break; double f=min(1.,.3/m); for(int i=0;i<2*n;i++) x[i]+=f*d[i]; if(m<1e-13){ok=true;break;} }
      if(!ok) continue; double U=0,rm=9; for(int i=0;i<n;i++)for(int j=0;j<i;j++){ double r=hypot(x[2*i]-x[2*j],x[2*i+1]-x[2*j+1]); U+=1/r; rm=min(rm,r);} if(rm<1e-2) continue; long k=lround(U*1e6); if(!L.count(k)&&!L.count(k-1)&&!L.count(k+1)) L[k]=x; }
    printf("n = %d : %zu configurations (expected %d)\n",n,L.size(),attendu[n]); tout&=((int)L.size()==attendu[n]); vector<pair<double,double>> P; // enclosures of p1, to check that the configurations are different
    for(auto&kv:L){ V x=kv.second; int N=2*n+1; fesetround(FE_UPWARD); double e=1e-9; IV X(2*n),c(2*n); for(int i=0;i<2*n;i++){X[i]=I(x[i]-e,x[i]+e,0);c[i]=I(x[i]);} IV Fc; IM DX; field(n,c,Fc); jac(n,X,DX); V Jx(2*n); for(int i=0;i<2*n;i++) Jx[i]=(i%2==0)?-x[i+1]:x[i-1];
      M A(N,V(N,0.0)); M Dm; fesetround(FE_TONEAREST); jac(n,x,Dm); for(int i=0;i<2*n;i++){for(int j=0;j<2*n;j++)A[i][j]=Dm[i][j];A[i][2*n]=Jx[i];A[2*n][i]=Jx[i];} M C=invm(A); fesetround(FE_UPWARD); bool prouve=C.size()>0; IM B(N,IV(N)); IV G(N); for(int i=0;i<2*n;i++){for(int j=0;j<2*n;j++)B[i][j]=DX[i][j];B[i][2*n]=I(Jx[i]);B[2*n][i]=I(Jx[i]);G[i]=Fc[i];} { I s(0.0); for(int i=0;i<2*n;i++) s=s+c[i]*I(Jx[i]); G[2*n]=s; }
      for(int i=0;i<N&&prouve;i++){ I k(0.0); for(int j=0;j<N;j++) k=k-I(C[i][j])*G[j]; for(int j=0;j<N;j++){ I a(i==j?1.0:0.0); for(int l=0;l<N;l++) a=a-I(C[i][l])*B[l][j]; k=k+a*I(-e,e,0);} if(!(k.lo()>-e&&k.hi()<e)) prouve=false; }
      // traces over the box X
      I a(0.0),b(0.0); for(int i=0;i<n;i++){ I f(0.0),kr(0.0),ki(0.0); for(int j=0;j<n;j++) if(i!=j){ I p=X[2*j]-X[2*i],q=X[2*j+1]-X[2*i+1]; I r2=sqr(p)+sqr(q); I w=inv(r2*sqrtI(r2)); I u=w*inv(r2); f=f+w; kr=kr+(sqr(p)-sqr(q))*u; ki=ki+p*q*u*2.0; b=b+sqr(w)*5.0; } a=a+f; b=b+sqr(f)*.5+(sqr(kr)+sqr(ki))*4.5; }
      I p1=I(2.0*n-3)-a,p2=I(2.0*n-3)-a*6.0+b; I d=p2-sqr(p1); const char*r=p1.hi()<0?"p1 < 0":p2.hi()<0?"p2 < 0":d.lo()>0?"p2 > p1^2":"?"; bool ok=prouve&&r[0]!='?'; for(auto&q:P) if(!(p1.hi()<q.first||p1.lo()>q.second)) ok=false; P.push_back({p1.lo(),p1.hi()}); tout&=ok;
      printf("  U = %.6f  p1 in [%.6f,%.6f]  p2 in [%.5f,%.5f]  %-10s %s\n",kv.first/1e6,p1.lo(),p1.hi(),p2.lo(),p2.hi(),r,ok?"unstable":"PROBLEM"); fesetround(FE_TONEAREST); } }
  printf("%s\n",tout?"PROVED : all the configurations of the lists are unstable":"PROBLEM"); return !tout; }
