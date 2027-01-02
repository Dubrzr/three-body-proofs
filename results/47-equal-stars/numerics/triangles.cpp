// The inequality on triangles (Section 4), for the certificates nine.txt, eight.txt and close.txt.
// For a triangle with sides s1 <= s2 <= s3 <= s1+s2 : EX = P(s1)+P(s2)+P(s3) - V(s1,s2;s3) - V(s2,s3;s1) - V(s1,s3;s2) > tau/2.
// Usage : ./triangles file Rmax depth
#include "tm.h"
#include <cstdio>
#include <vector>
#include <cstdlib>
#include <memory>
using namespace std;
int n,d,nq,Mm=0; double c_,lam,tau,sig,r0,spec,Rmax; bool p2; struct Sq{int m;double t,g0;vector<double>g;}; vector<Sq> Q; vector<double> vv;
// one variable : a0 + a1 h + a2 h^2 + remainder
struct U1{ I a[3]; I r; U1(){} U1(double x){a[0]=I(x);} };
static I l1(const U1&x){return sym(x.a[1]);} static I q1(const U1&x){return pos1(x.a[2]);}
static U1 operator+(const U1&x,const U1&y){U1 z;for(int i=0;i<3;i++)z.a[i]=x.a[i]+y.a[i];z.r=x.r+y.r;return z;} static U1 operator-(const U1&x,const U1&y){U1 z;for(int i=0;i<3;i++)z.a[i]=x.a[i]-y.a[i];z.r=x.r-y.r;return z;}
static U1 operator*(const U1&x,const I&k){U1 z;for(int i=0;i<3;i++)z.a[i]=x.a[i]*k;z.r=x.r*k;return z;} static U1 operator+(const U1&x,const I&k){U1 z=x;z.a[0]=z.a[0]+k;return z;}
static U1 operator*(const U1&x,const U1&y){U1 z;const I*a=x.a,*b=y.a;z.a[0]=a[0]*b[0];z.a[1]=a[0]*b[1]+a[1]*b[0];z.a[2]=a[0]*b[2]+a[1]*b[1]+a[2]*b[0];I lx=l1(x),ly=l1(y),qx=q1(x),qy=q1(y);z.r=lx*qy+qx*(ly+qy)+x.r*(b[0]+ly+qy+y.r)+(a[0]+lx+qx)*y.r;return z;}
static U1 inv(const U1&x){I k=inv(x.a[0]);U1 e=x*k;e.a[0]=e.a[0]-I(1.0);U1 z=e*e-e;z.a[0]=z.a[0]+I(1.0);I R=e.a[0]+l1(e)+q1(e)+e.r;I t=sqr(R)*R;z.r=z.r-t*inv(R+I(1.0));return z*k;}
struct Node{ double a,b; U1 S,U,X2,P,E,Gv; vector<U1> G; unique_ptr<Node> l,r; };
U1 horner(const vector<double>&g,const U1&z){U1 s(g.back());for(int i=(int)g.size()-2;i>=0;i--)s=s*z+I(g[i]);return s;}
I in,im;
unique_ptr<Node> mk(double a,double b,int k){ unique_ptr<Node> p(new Node); p->a=a;p->b=b; double m=.5*(a+b),w=.5*(b-a)*(1+1e-12); p->S=U1(m);p->S.a[1]=I(w); p->U=inv(p->S); U1 W=p->U*p->U*p->U; p->X2=p->S*p->S; U1 Z=p->U*I(2.0)+I(-6.0)*inv(I(5.0));
  U1 s(0.0); for(auto&q:Q){U1 G=p->U*horner(q.g,Z);U1 h=G*G; if(q.g0!=0)h=h+G*(I(2.0)*I(q.g0)); s=s-h*I(q.t); p->G.push_back(G);} if(p2) s=s+W*(I(6.0)+I(c_))-W*W*I(10.0); else s=s+W; s=s-(p->U-p->X2*in)*I(lam);
  if(vv.size()){p->E=p->U*p->U-p->S*in;p->Gv=p->U*horner(vv,Z);s=s-p->E*p->Gv;} p->P=s*im; p->G.push_back(W); if(k>0){p->l=mk(a,m,k-1);p->r=mk(m,b,k-1);} return p; }
static const int L_[3]={1,2,3},S_[3]={4,5,6}; static int C_(int i,int j){ if(i>j)swap(i,j); return i==0?(j==1?7:8):9; }
struct B2{ I c[6]; I r; };
static void addp(B2&z,const U1&x,const U1&y,const I&k){ const I*a=x.a,*b=y.a; z.c[0]=z.c[0]+a[0]*b[0]*k; z.c[1]=z.c[1]+a[1]*b[0]*k; z.c[2]=z.c[2]+a[0]*b[1]*k; z.c[3]=z.c[3]+a[2]*b[0]*k; z.c[4]=z.c[4]+a[0]*b[2]*k; z.c[5]=z.c[5]+a[1]*b[1]*k;
  I lx=l1(x),ly=l1(y),qx=q1(x),qy=q1(y); z.r=z.r+(lx*qy+qx*(ly+qy)+x.r*(b[0]+ly+qy+y.r)+(a[0]+lx+qx)*y.r)*k; }
static TM put(const B2&z,int i,int j){TM t;t.c[0]=z.c[0];t.c[L_[i]]=z.c[1];t.c[L_[j]]=z.c[2];t.c[S_[i]]=z.c[3];t.c[S_[j]]=z.c[4];t.c[C_(i,j)]=z.c[5];t.r=z.r;return t;}
static TM put(const U1&x,int i){TM t;t.c[0]=x.a[0];t.c[L_[i]]=x.a[1];t.c[S_[i]]=x.a[2];t.r=x.r;return t;}
typedef vector<B2> Ker; // minus the kernels for the angles 0,...,Mm, then the product u u' / 2
Ker kernel(const Node&x,const Node&y){ Ker K(Mm+2); for(int q=0;q<nq;q++) addp(K[Q[q].m],x.G[q],y.G[q],I(-Q[q].t)); if(p2){addp(K[2],x.G[nq],y.G[nq],I(-4.5));addp(K[0],x.G[nq],y.G[nq],I(-.5));} if(vv.size()){addp(K[1],x.E,y.Gv,I(-.5));addp(K[1],x.Gv,y.E,I(-.5));} addp(K[Mm+1],x.U,y.U,I(.5)); return K; }
long nb=0,nf=0;
bool rec(const Node*N[3],const Ker&K01,const Ker&K12,const Ker&K02,double target,int p){
  const Node&x=*N[0],&y=*N[1],&z=*N[2]; if(x.a>=y.b||y.a>=z.b||z.a>=x.b+y.b) return true; nb++;
  const Ker*K[3]={&K01,&K12,&K02}; int A[3]={0,1,0},B[3]={1,2,2},C[3]={2,0,1};
  TM f=put(x.P,0)+put(y.P,1)+put(z.P,2); TM X2[3]={put(x.X2,0),put(y.X2,1),put(z.X2,2)};
  for(int k=0;k<3;k++){ TM co=(X2[A[k]]+X2[B[k]]-X2[C[k]])*put((*K[k])[Mm+1],A[k],B[k]); TM c2=co*2.0; TM b1=put((*K[k])[Mm],A[k],B[k]),b2(0.0); for(int m=Mm-1;m>=1;m--){TM b=c2*b1-b2+put((*K[k])[m],A[k],B[k]);b2=b1;b1=b;} f=f+co*b1-b2+put((*K[k])[0],A[k],B[k]); }
  f.c[0]=f.c[0]-(I(tau)+I(target))*I(.5); double lo=lower(f); double hx=.5*(x.b-x.a),hy=.5*(y.b-y.a),hz=.5*(z.b-z.a);
  if(lo<=0){ double mu=-f.c[3].hi()/hz; if(mu>0){ TM g; g.c[0]=(I(x.a)+I(x.b)+I(y.a)+I(y.b)-I(z.a)-I(z.b))*I(.5); g.c[1]=I(hx)+I(-1e-15,1e-15,0);g.c[2]=I(hy)+I(-1e-15,1e-15,0);g.c[3]=I(-hz)+I(-1e-15,1e-15,0); lo=lower(f-g*mu); } } // x+y-z >= 0
  if(lo>0){nf++;return true;} int dir=hx>=hy&&hx>=hz?0:hy>=hz?1:2; if(!N[dir]->l){printf("not proved near %g %g %g\n",x.a,y.a,z.a);return false;}
  for(int s=0;s<2;s++){ const Node*M[3]={N[0],N[1],N[2]}; M[dir]=s?N[dir]->r.get():N[dir]->l.get(); bool ok; if(dir==0) ok=rec(M,kernel(*M[0],*M[1]),K12,kernel(*M[0],*M[2]),target,p+1); else if(dir==1) ok=rec(M,kernel(*M[0],*M[1]),kernel(*M[1],*M[2]),K02,target,p+1); else ok=rec(M,K01,kernel(*M[1],*M[2]),kernel(*M[0],*M[2]),target,p+1); if(!ok) return false; }
  return true; }
bool start(const Node&a,const Node&b,const Node&c,double target){ const Node*N[3]={&a,&b,&c}; return rec(N,kernel(a,b),kernel(b,c),kernel(a,c),target,0); }
int main(int c,char**a){ FILE*f=fopen(a[1],"r"); int P; if(!f||fscanf(f,"%d %d %d %d %lf %lf %lf %lf %lf %lf",&n,&d,&nq,&P,&r0,&spec,&c_,&lam,&tau,&sig)!=10) return 1; p2=P;
  for(int i=0;i<nq;i++){Sq q; q.g.resize(d); if(fscanf(f,"%d %lf %lf",&q.m,&q.t,&q.g0)!=3) return 1; for(auto&x:q.g) if(fscanf(f,"%lf",&x)!=1) return 1; if(q.t<0) return 1; Q.push_back(q); Mm=max(Mm,q.m);} int nv; if(fscanf(f,"%d",&nv)==1&&nv){vv.resize(nv);for(auto&x:vv) if(fscanf(f,"%lf",&x)!=1) return 1;}
  Rmax=atof(a[2]); int K=atoi(a[3]); fesetround(FE_UPWARD); Mm=max(Mm,2); in=inv(I((double)n)); im=inv(I(n-2.0)); bool ok=true;
  // the constant : n(n-1)(n-2)/6 tau + (n-2) sigma - (2n-3)(1+c) - n sum t g0^2, which must be positive
  I k=I(n*(n-1.0)*(n-2.0)/6)*I(tau)+I(n-2.0)*I(sig)-I(2.0*n-3)*(p2?I(1.0)+I(c_):I(1.0)); for(auto&q:Q) k=k-I((double)n)*I(q.t)*sqr(I(q.g0)); printf("n = %d, %d squares, constant in [%.6f,%.6f]\n",n,nq,k.lo(),k.hi()); ok=k.lo()>0;
  auto T=mk(spec>0?spec:r0,Rmax,K); ok=ok&&start(*T,*T,*T,0); fesetround(FE_TONEAREST); printf("sides in [%.4g,%.4g) : %s, %ld boxes (%ld final)\n",T->a,Rmax,ok?"proved":"NOT PROVED",nb,nf);
  if(ok&&spec>0){ fesetround(FE_UPWARD); nb=nf=0; auto X=mk(r0,spec,K-5); ok=start(*X,*X,*X,sig)&&start(*X,*X,*T,sig)&&start(*X,*T,*T,sig); fesetround(FE_TONEAREST); printf("smallest side in [%.4g,%.4g) : %s, %ld boxes (%ld final)\n",r0,spec,ok?"proved":"NOT PROVED",nb,nf); }
  printf("%s\n",ok?"PROVED":"PROBLEM"); return !ok; }
