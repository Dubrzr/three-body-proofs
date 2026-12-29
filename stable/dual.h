// nombres duaux a 7 derivees, champ de Lemaitre (trois masses egales, moment nul, E=-1), Fehlberg 7(8)
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
using namespace std;
typedef double V8 __attribute__((vector_size(64)));
struct U{V8 x;};
static const V8 MK={0,1,1,1,1,1,1,1};
static inline V8 bc(double a){return V8{a,a,a,a,a,a,a,a};}
static inline U operator+(U a,U b){return{a.x+b.x};}static inline U operator-(U a,U b){return{a.x-b.x};}
static inline U operator*(U a,U b){return{bc(a.x[0])*b.x+MK*a.x*bc(b.x[0])};}static inline U operator*(double a,U b){return{a*b.x};}
static inline U cst(double a){return{V8{a,0,0,0,0,0,0,0}};}static inline U var(double a,int i){U r=cst(a);r.x[1+i]=1;return r;}
static inline U fn(U a,double f,double df){V8 r=df*a.x;r[0]=f;return{r};}
static inline U rac(U a){double s=sqrt(a.x[0]);return fn(a,s,.5/s);}static inline U inv(U a){double i=1/a.x[0];return fn(a,i,-i*i);}
struct ZD{U v[6];};
static inline void champ(const ZD&z,ZD&d){const U*a=z.v,*b=z.v+3;U q0=a[0]*a[0],q1=a[1]*a[1],q2=a[2]*a[2],s=q0+q1+q2;U r[3]={q1+q2,q0+q2,q0+q1};
 U L[3]={a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]},M[3]={r[0]*L[0],r[1]*L[1],r[2]*L[2]};
 U Ma[3]={M[1]*a[2]-M[2]*a[1],M[2]*a[0]-M[0]*a[2],M[0]*a[1]-M[1]*a[0]},bM[3]={b[1]*M[2]-b[2]*M[1],b[2]*M[0]-b[0]*M[2],b[0]*M[1]-b[1]*M[0]};
 U bb[3]={b[0]*b[0],b[1]*b[1],b[2]*b[2]},g[3]={s*bb[0]+L[0]*L[0],s*bb[1]+L[1]*L[1],s*bb[2]+L[2]*L[2]},rb=r[0]*bb[0]+r[1]*bb[1]+r[2]*bb[2];
 for(int k=0;k<3;k++){int i=(k+1)%3,j=(k+2)%3;d.v[k]=.25*(s*r[k]*b[k]+Ma[k]);U w=2*(4*s-r[i]-r[j]-r[k]*(r[i]+r[j]))-.25*(rb+g[i]+g[j]);d.v[3+k]=a[k]*w-.25*bM[k];}}
static const double B[13][12]={{0},{2./27},{1./36,1./12},{1./24,0,1./8},{5./12,0,-25./16,25./16},{1./20,0,0,1./4,1./5},{-25./108,0,0,125./108,-65./27,125./54},{31./300,0,0,0,61./225,-2./9,13./900},{2,0,0,-53./6,704./45,-107./9,67./90,3},{-91./108,0,0,23./108,-976./135,311./54,-19./60,17./6,-1./12},{2383./4100,0,0,-341./164,4496./1025,-301./82,2133./4100,45./82,45./164,18./41},{3./205,0,0,0,0,-6./41,-3./205,-3./41,3./41,6./41,0},{-1777./4100,0,0,-341./164,4496./1025,-289./82,2193./4100,51./82,33./164,12./41,0,1}};
static const double C8[13]={0,0,0,0,0,34./105,9./35,9./35,9./280,9./280,0,41./840,41./840};
// un pas ; renvoie l'erreur (valeurs seulement)
static inline double pas(const ZD&z,double h,ZD&y){ZD k[13],w;champ(z,k[0]);for(int i=1;i<13;i++){for(int j=0;j<6;j++){V8 a=V8{};for(int m=0;m<i;m++)if(B[i][m]!=0)a+=B[i][m]*k[m].v[j].x;w.v[j].x=z.v[j].x+h*a;}champ(w,k[i]);}
 double er=0;for(int j=0;j<6;j++){V8 a=V8{};for(int m=5;m<13;m++)if(C8[m]!=0)a+=C8[m]*k[m].v[j].x;y.v[j].x=z.v[j].x+h*a;double e=fabs(41./840*h*(k[0].v[j].x[0]+k[10].v[j].x[0]-k[11].v[j].x[0]-k[12].v[j].x[0]))/(j<3?1:3);if(!(e<=er))er=e;}return er;}
// depart de l'arret, coordonnees u=a1/a0, w=a2/a0
static void depart(double u,double w,ZD&z){U q[3]={cst(1),var(u,0),var(w,1)};U Q[3]={q[0]*q[0],q[1]*q[1],q[2]*q[2]},s=Q[0]+Q[1]+Q[2];U E=inv(s-Q[0])+inv(s-Q[1])+inv(s-Q[2]);U e=rac(E);for(int k=0;k<3;k++){z.v[k]=e*q[k];z.v[3+k]=cst(0);}}
static double taille(const ZD&z){return z.v[0].x[0]*z.v[0].x[0]+z.v[1].x[0]*z.v[1].x[0]+z.v[2].x[0]*z.v[2].x[0];}
// avance de tau exactement
static bool avance(ZD&z,double tau,double tol,int&n){double t=0,h=.01;ZD y;int c=0;while(t<tau){if(++c>200000)return false;bool der=false;double hh=h;if(t+hh>=tau){hh=tau-t;der=true;}double e=pas(z,hh,y);if(!(e<=tol)){h=hh*(e==e?max(.1,min(.9,.88*pow(tol/e,.125))):.2);if(h<1e-13)return false;continue;}for(int j=0;j<3;j++)n+=(z.v[j].x[0]>0)!=(y.v[j].x[0]>0);z=y;t+=hh;if(der)break;h=min(.1,hh*(e>0?min(3.,.88*pow(tol/e,.125)):3));}return taille(z)<100;}
// les 19 types de symetrie : S signee d'ordre 2
struct Sy{char nom[8];int p[3];int e[3];};// (Sa)_k=e_k a_{p_k}
static vector<Sy> TY;
static void types(){for(int m=0;m<7;m++){Sy s;for(int k=0;k<3;k++){s.p[k]=k;s.e[k]=(m>>k&1)?-1:1;}snprintf(s.nom,8,"D%c%c%c",s.e[0]>0?'+':'-',s.e[1]>0?'+':'-',s.e[2]>0?'+':'-');TY.push_back(s);}
 for(int k=0;k<3;k++)for(int ep=1;ep>=-1;ep-=2)for(int de=1;de>=-1;de-=2){Sy s;int i=(k+1)%3,j=(k+2)%3;s.p[k]=k;s.e[k]=de;s.p[i]=j;s.p[j]=i;s.e[i]=s.e[j]=ep;snprintf(s.nom,8,"T%d%c%c",k+1,ep>0?'+':'-',de>0?'+':'-');TY.push_back(s);}}
// trois conditions independantes (I-S)a=0, (I+S)b=0
static void cond(const Sy&s,const ZD&z,U*c){int m=0;for(int k=0;k<3;k++){if(s.p[k]==k){if(s.e[k]<0)c[m++]=z.v[k];else c[m++]=(1/3.)*z.v[3+k];}else if(s.p[k]>k){c[m++]=.7071067811865476*(z.v[k]-(double)s.e[k]*z.v[s.p[k]]);c[m++]=(.7071067811865476/3)*(z.v[3+k]+(double)s.e[k]*z.v[3+s.p[k]]);}}}
static double dist2(const Sy&s,const ZD&z){U c[3];cond(s,z,c);return c[0].x[0]*c[0].x[0]+c[1].x[0]*c[1].x[0]+c[2].x[0]*c[2].x[0];}
static bool lin3(double A[3][4]){for(int i=0;i<3;i++){int p=i;for(int j=i+1;j<3;j++)if(fabs(A[j][i])>fabs(A[p][i]))p=j;if(fabs(A[p][i])<1e-300)return false;if(p!=i)for(int k=0;k<4;k++)swap(A[p][k],A[i][k]);for(int j=0;j<3;j++)if(j!=i){double f=A[j][i]/A[i][i];for(int k=i;k<4;k++)A[j][k]-=f*A[i][k];}}for(int i=0;i<3;i++)A[i][3]/=A[i][i];return true;}
// Newton : depart (u,w), duree tau, type s
static bool newton(const Sy&s,double&u,double&w,double&tau,int&n,double tol=1e-13,double rmax=.05){double pr=1e9;double u0=u,w0=w;for(int it=0;it<14;it++){ZD z,d;depart(u,w,z);n=0;if(!avance(z,tau,tol,n))return false;champ(z,d);U c[3],cd[3];cond(s,z,c);cond(s,d,cd);double A[3][4];double r=0;for(int i=0;i<3;i++){A[i][0]=c[i].x[1];A[i][1]=c[i].x[2];A[i][2]=cd[i].x[0];A[i][3]=-c[i].x[0];r+=c[i].x[0]*c[i].x[0];}r=sqrt(r);if(!lin3(A))return false;double pz=hypot(A[0][3],A[1][3]);if(fabs(A[2][3])>.3||pz>rmax)return false;u+=A[0][3];w+=A[1][3];tau+=A[2][3];if(hypot(u-u0,w-w0)>rmax||tau<=0)return false;if(r<1e-10&&pz<1e-11)return true;if(it>6&&r>pr*.5)return r<1e-9;pr=r;}return false;}
// stabilite : M=R1 J^-1 R_S J ; p,q = lambda+1/lambda des deux paires ; renvoie le discriminant
static bool stab(const Sy&s,double u,double w,double tau,double&p,double&q,double&disc,double&nj){ZD z;depart(u,w,z);for(int k=0;k<6;k++)z.v[k]=var(z.v[k].x[0],k);int n=0;if(!avance(z,tau,1e-13,n))return false;double J[6][6],Ji[6][6],R[6][6],M[6][6];nj=0;for(int i=0;i<6;i++)for(int j=0;j<6;j++){J[i][j]=z.v[i].x[1+j];nj=max(nj,fabs(J[i][j]));}
 for(int i=0;i<3;i++)for(int j=0;j<3;j++){Ji[i][j]=J[3+j][3+i];Ji[i][3+j]=-J[j][3+i];Ji[3+i][j]=-J[3+j][i];Ji[3+i][3+j]=J[j][i];}
 for(int j=0;j<6;j++)for(int k=0;k<3;k++){R[k][j]=s.e[k]*J[s.p[k]][j];R[3+k][j]=-s.e[k]*J[3+s.p[k]][j];}
 for(int i=0;i<6;i++)for(int j=0;j<6;j++){double x=0;for(int k=0;k<6;k++)x+=Ji[i][k]*R[k][j];M[i][j]=i<3?x:-x;}
 double t1=0,t2=0;for(int i=0;i<6;i++){t1+=M[i][i];for(int j=0;j<6;j++)t2+=M[i][j]*M[j][i];}t1-=2;t2-=2;/* p+q=t1, p^2+q^2-4=t2 */double P2=t2+4;double pq=(t1*t1-P2)/2;disc=t1*t1-4*pq;double r=sqrt(fabs(disc));if(disc>=0){p=(t1+r)/2;q=(t1-r)/2;}else{p=t1/2;q=r/2;}return true;}
