// Three equal stars released from rest, zero total spin. Which starts keep the three stars together for a very long time?
// Regular variables of Lemaitre: a_k = +-sqrt(s - r_k), s half of the perimeter, b_k conjugate; every two-star collision is regular. Energy -1.
// The start is drawn uniformly in the domain of Agekyan and Anosova: longest side from (-1/2,0) to (1/2,0), third star at (x,y), x>=0, y>=0, (x+1/2)^2+y^2<=1.
// First pass: tolerance 1e-9, a start is dropped as soon as s > Rm ; it passes when the stars have been aligned n1 times.
// Second pass, only for those which passed: same start, tolerance 1e-12, up to n2 alignments, together with the two derivatives with respect to the start.
// Every start which lasts longer than the threshold is printed: number of alignments, growth of the derivatives (log10; a regular motion grows like time, a chaotic one exponentially),
// and how near to a new rest the motion comes again (a motion on a torus which crosses the plane of rest must come back near rest again and again).
// usage: ./stable seconds seed Rm n1 n2 threshold [x0 x1 y0 y1]
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <ctime>
#include <sys/time.h>
#include "dual.h"
#define W 8
typedef double V __attribute__((vector_size(8*W)));
struct S{V v[6];};
struct Fin{long n;double g,dm;long nb;};
static Fin suite2(double x,double y,double Rm,long n2){ZD z,Y;double r2=1,r1=sqrt((x+.5)*(x+.5)+y*y),r0=sqrt((x-.5)*(x-.5)+y*y),s=.5*(r0+r1+r2);double a0=sqrt(s-r0),a1=sqrt(s-r1),a2=sqrt(fmax(0.,s-r2));depart(a1/a0,a2/a0,z);Fin f={0,0,1e9,0};double h=.004;bool bas=false;long np=0;
 while(f.n<n2&&np<60*n2){double e=pas(z,h,Y);np++;if(!(e<=1e-12)){h*=e==e?max(.1,min(.9,.88*pow(1e-12/e,.125))):.2;if(h<1e-13)break;continue;}for(int j=0;j<3;j++)f.n+=(z.v[j].x[0]>0)!=(Y.v[j].x[0]>0);z=Y;h=min(.1,h*(e>0?min(3.,.88*pow(1e-12/e,.125)):3));if(taille(z)>Rm)break;
  if((np&15)==0){double g=0;for(int j=0;j<6;j++)g=max(g,max(fabs(z.v[j].x[1]),fabs(z.v[j].x[2])));if(g>1e6){f.g+=log10(g);for(int j=0;j<6;j++){double v=z.v[j].x[0];z.v[j].x=z.v[j].x*(1/g);z.v[j].x[0]=v;}}}
  if(f.n>60){double d=sqrt(z.v[3].x[0]*z.v[3].x[0]+z.v[4].x[0]*z.v[4].x[0]+z.v[5].x[0]*z.v[5].x[0])/3;if(d<f.dm)f.dm=d;if(d<.25&&!bas){bas=true;f.nb++;}if(d>.5)bas=false;}}
 double g=0;for(int j=0;j<6;j++)g=max(g,max(fabs(z.v[j].x[1]),fabs(z.v[j].x[2])));f.g+=log10(g+1e-300);return f;}

static inline __attribute__((always_inline)) void champS(const S&z,S&d){const V*a=z.v,*b=z.v+3;V q0=a[0]*a[0],q1=a[1]*a[1],q2=a[2]*a[2],s=q0+q1+q2;V r[3]={q1+q2,q0+q2,q0+q1};
 V L[3]={a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]},M[3]={r[0]*L[0],r[1]*L[1],r[2]*L[2]};
 V Ma[3]={M[1]*a[2]-M[2]*a[1],M[2]*a[0]-M[0]*a[2],M[0]*a[1]-M[1]*a[0]},bM[3]={b[1]*M[2]-b[2]*M[1],b[2]*M[0]-b[0]*M[2],b[0]*M[1]-b[1]*M[0]};
 V bb[3]={b[0]*b[0],b[1]*b[1],b[2]*b[2]},g[3]={s*bb[0]+L[0]*L[0],s*bb[1]+L[1]*L[1],s*bb[2]+L[2]*L[2]},rb=r[0]*bb[0]+r[1]*bb[1]+r[2]*bb[2];
 for(int k=0;k<3;k++){int i=(k+1)%3,j=(k+2)%3;d.v[k]=.25*(s*r[k]*b[k]+Ma[k]);V dS=2*a[k]*(4*s-r[i]-r[j]),dP=2*a[k]*(r[k]*r[j]+r[k]*r[i]);d.v[3+k]=-.25*(bM[k]+a[k]*rb+a[k]*(g[i]+g[j]))+dS-dP;}}
static const double B_[13][12]={{0},{2./27},{1./36,1./12},{1./24,0,1./8},{5./12,0,-25./16,25./16},{1./20,0,0,1./4,1./5},{-25./108,0,0,125./108,-65./27,125./54},{31./300,0,0,0,61./225,-2./9,13./900},{2,0,0,-53./6,704./45,-107./9,67./90,3},{-91./108,0,0,23./108,-976./135,311./54,-19./60,17./6,-1./12},{2383./4100,0,0,-341./164,4496./1025,-301./82,2133./4100,45./82,45./164,18./41},{3./205,0,0,0,0,-6./41,-3./205,-3./41,3./41,6./41,0},{-1777./4100,0,0,-341./164,4496./1025,-289./82,2193./4100,51./82,33./164,12./41,0,1}};
static const double C8_[13]={0,0,0,0,0,34./105,9./35,9./35,9./280,9./280,0,41./840,41./840};
static uint64_t x_;static double al(){x_^=x_<<13;x_^=x_>>7;x_^=x_<<17;return (x_>>11)*(1./9007199254740992.);}
static double now(){timeval t;gettimeofday(&t,0);return t.tv_sec+1e-6*t.tv_usec;}
// alignments: signs of a_k. Also the "speed" b (0 at rest) smallest value met again, to recognise the motions which nearly stop again and again
int main(int c,char**w){double dur=atof(w[1]),t0=now();x_=0x9E3779B97F4A7C15ull*(uint64_t)(2*atol(w[2])+1);for(int i=0;i<50;i++)al();double Rm=atof(w[3]);long n1=atol(w[4]),n2=atol(w[5]),seuil=atol(w[6]);double X0=0,X1=.5,Y0=0,Y1=.8660254037844387;if(c>10){X0=atof(w[7]);X1=atof(w[8]);Y0=atof(w[9]);Y1=atof(w[10]);}
 S z;V h;double sx[W],sy[W],tol[W];long n[W],np[W];int et[W];/*0 empty,1,2*/long lances=0,exclus=0,perdus=0,p1=0,maxi=0;static long H1[4096],H2[4096];long passe=n1/4096+1,passe2=n2/4096+1;bool arret=false;
 auto pose=[&](int l,double x,double y){double r2=1,r1=sqrt((x+.5)*(x+.5)+y*y),r0=sqrt((x-.5)*(x-.5)+y*y),s=.5*(r0+r1+r2),E=1/r0+1/r1+1/r2;if(!(s*E<=Rm))return false;double a0=sqrt((s-r0)*E),a1=sqrt((s-r1)*E),a2=sqrt(fmax(0.,(s-r2)*E));z.v[0][l]=a0;z.v[1][l]=a1;z.v[2][l]=a2;for(int k=3;k<6;k++)z.v[k][l]=0;h[l]=.004;sx[l]=x;sy[l]=y;n[l]=np[l]=0;return true;};
 auto charge=[&](int l){while(!arret){double x,y;do{x=X0+(X1-X0)*al();y=Y0+(Y1-Y0)*al();}while((x+.5)*(x+.5)+y*y>1);lances++;if((lances&1023)==0&&now()-t0>dur)arret=true;if(!pose(l,x,y)){exclus++;continue;}tol[l]=1e-9;et[l]=1;return;}et[l]=0;for(int k=0;k<6;k++)z.v[k][l]=k<3?1:0;h[l]=1e-3;tol[l]=1e-9;n[l]=np[l]=0;};
 for(int l=0;l<W;l++)charge(l);
 for(;;){bool q=false;for(int l=0;l<W;l++)q|=et[l]!=0;if(!q)break;
  S k[13],y;champS(z,k[0]);
#define ETAGE(i) {S u;for(int j=0;j<6;j++){V a={0};for(int m=0;m<i;m++)if(B[i][m]!=0)a+=B[i][m]*k[m].v[j];u.v[j]=z.v[j]+h*a;}champS(u,k[i]);}
  ETAGE(1)ETAGE(2)ETAGE(3)ETAGE(4)ETAGE(5)ETAGE(6)ETAGE(7)ETAGE(8)ETAGE(9)ETAGE(10)ETAGE(11)ETAGE(12)
  for(int j=0;j<6;j++){V a={0};for(int m=5;m<13;m++)if(C8[m]!=0)a+=C8[m]*k[m].v[j];y.v[j]=z.v[j]+h*a;}
  double er[W]={0};for(int j=0;j<6;j++){V x=(41./840)*h*(k[0].v[j]+k[10].v[j]-k[11].v[j]-k[12].v[j]);double sc=j<3?1:1/3.;for(int l=0;l<W;l++){double f=fabs(x[l])*sc;if(!(f<=er[l]))er[l]=f;}}
  V s=y.v[0]*y.v[0]+y.v[1]*y.v[1]+y.v[2]*y.v[2];
  for(int l=0;l<W;l++){if(!et[l])continue;double e=er[l];np[l]++;int fin=0;long lim=et[l]==1?n1:n2;if(e<=tol[l]){for(int j=0;j<3;j++)n[l]+=(z.v[j][l]>0)!=(y.v[j][l]>0);for(int j=0;j<6;j++)z.v[j][l]=y.v[j][l];double f=e>0?.88*pow(tol[l]/e,.125):3;h[l]*=fmin(3,fmax(.3,f));if(h[l]>.2)h[l]=.2;if(!(s[l]<=Rm))fin=1;else if(n[l]>=lim)fin=2;}
   else{if(e!=e)h[l]*=.2;else h[l]*=fmax(.1,fmin(.9,.88*pow(tol[l]/e,.125)));if(h[l]<1e-13)fin=3;}
   if(!fin&&np[l]>400*lim+20000)fin=3;
   if(!fin)continue;if(fin==3)perdus++;
   if(et[l]==1){long b=n[l]/passe;H1[b>4095?4095:b]++;if(fin==2){p1++;Fin f=suite2(sx[l],sy[l],Rm,n2);long b2=f.n/passe2;H2[b2>4095?4095:b2]++;if(f.n>maxi)maxi=f.n;if(f.n>=seuil)printf("%s %.17g %.17g %ld growth %.1f rest %.3f times %ld\n",f.n>=n2?"STAYS":"LONG",sx[l],sy[l],f.n,f.g,f.dm,f.nb),fflush(stdout);}}
   else{long b=n[l]/passe2;H2[b>4095?4095:b]++;if(n[l]>maxi)maxi=n[l];if(fin==2)printf("STAYS %.17g %.17g %ld\n",sx[l],sy[l],n[l]);else if(n[l]>=seuil)printf("LONG %.17g %.17g %ld\n",sx[l],sy[l],n[l]);}
   charge(l);}}
 printf("STARTS %ld already-apart %ld lost %ld second-pass %ld longest %ld seconds %.0f\n",lances,exclus,perdus,p1,maxi,now()-t0);
 long r=lances-exclus,pas=n1/30/passe;if(pas<1)pas=1;printf("FIRST");for(int i=0;i<4096&&r;i++){if(i%pas==0)printf(" %ld:%ld",i*passe,r);r-=H1[i];}
 r=p1;pas=n2/60/passe2;if(pas<1)pas=1;printf("\nSECOND");for(int i=0;i<4096&&r;i++){if(i%pas==0)printf(" %ld:%ld",i*passe2,r);r-=H2[i];}printf("\n");}
