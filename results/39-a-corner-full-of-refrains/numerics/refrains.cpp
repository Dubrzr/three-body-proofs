// The drawing of the web page: starts from rest, near the stable motion of result XV, whose motion stops again after N laps, and so repeats itself for ever.
// Masses 8, 12, 15. An ordinary computation, without error bounds: it proves nothing.
//   g++ -O3 -march=native -ffast-math -fno-finite-math-only -o refrains refrains.cpp && ./refrains 0.0013 0.0010 14 256 60 > starts.txt     (a few minutes)
// Each line: N, the place of the start in the two directions of the stable motion, then x and y for the third body (the first two are at (0,0) and (1,0)).
// Arguments: half-width and half-height of the corner, size of the grid on which the two rhythms are measured, laps used to measure them, largest N.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <complex>
using namespace std;
static const double M1=8,M2=12,M3=15,X3=-0.713400890599290884626,Y3=0.195259568132950052192,PP=0.671889128259506802134;
struct E{double v[8];};// q3-q1, q2-q1, then their velocities
static inline void ch(const E&z,E&d){const double*v=z.v;double cx=v[2]-v[0],cy=v[3]-v[1];double a2=v[0]*v[0]+v[1]*v[1],b2=v[2]*v[2]+v[3]*v[3],c2=cx*cx+cy*cy;double a=1/(a2*sqrt(a2)),b=1/(b2*sqrt(b2)),c=1/(c2*sqrt(c2));for(int i=0;i<4;i++)d.v[i]=v[4+i];
 d.v[4]=-(M1+M3)*v[0]*a-M2*v[2]*b+M2*cx*c;d.v[5]=-(M1+M3)*v[1]*a-M2*v[3]*b+M2*cy*c;d.v[6]=-(M1+M2)*v[2]*b-M3*v[0]*a-M3*cx*c;d.v[7]=-(M1+M2)*v[3]*b-M3*v[1]*a-M3*cy*c;}
static const double B[13][12]={{0},{2./27},{1./36,1./12},{1./24,0,1./8},{5./12,0,-25./16,25./16},{1./20,0,0,1./4,1./5},{-25./108,0,0,125./108,-65./27,125./54},{31./300,0,0,0,61./225,-2./9,13./900},{2,0,0,-53./6,704./45,-107./9,67./90,3},{-91./108,0,0,23./108,-976./135,311./54,-19./60,17./6,-1./12},{2383./4100,0,0,-341./164,4496./1025,-301./82,2133./4100,45./82,45./164,18./41},{3./205,0,0,0,0,-6./41,-3./205,-3./41,3./41,6./41,0},{-1777./4100,0,0,-341./164,4496./1025,-289./82,2193./4100,51./82,33./164,12./41,0,1}};
static const double C8[13]={0,0,0,0,0,34./105,9./35,9./35,9./280,9./280,0,41./840,41./840};
static inline double pas(const E&z,double h,E&y){E k[13],w;ch(z,k[0]);for(int i=1;i<13;i++){for(int j=0;j<8;j++){double a=0;for(int m=0;m<i;m++)a+=B[i][m]*k[m].v[j];w.v[j]=z.v[j]+h*a;}ch(w,k[i]);}double er=0;for(int j=0;j<8;j++){double a=0;for(int m=5;m<13;m++)a+=C8[m]*k[m].v[j];y.v[j]=z.v[j]+h*a;double e=fabs(41./840*h*(k[0].v[j]+k[10].v[j]-k[11].v[j]-k[12].v[j]))/(j<4?1:10);er=max(er,e);}return er;}
static bool va(E&z,double T,double&h,double tol=1e-13){double t=0;E y;int c=0;while(t<T){if(++c>100000)return false;double hh=h;bool f=false;if(t+hh>=T){hh=T-t;f=true;}double e=pas(z,hh,y);if(!(e<=tol)){h=hh*(e==e?max(.1,min(.9,.88*pow(tol/e,.125))):.2);if(h<1e-13)return false;continue;}z=y;t+=hh;if(f)return true;h=hh*(e>0?min(3.,.88*pow(tol/e,.125)):3);}return true;}
static inline double gr(const E&z){return z.v[2]*z.v[6]+z.v[3]*z.v[7];}// zero on the section
// the state brought back to |q2-q1| = 1 along the x axis: position and velocity of body 3
struct Se{double x,y,u,v,la;};
static Se lire(const E&z){double r=hypot(z.v[2],z.v[3]),c=z.v[2]/r,s=z.v[3]/r;double k=sqrt(r);Se q;q.x=(c*z.v[0]+s*z.v[1])/r;q.y=(-s*z.v[0]+c*z.v[1])/r;// velocities in the frame which turns with q2-q1
 double wz=(z.v[2]*z.v[7]-z.v[3]*z.v[6])/(r*r);double ax=z.v[4]+wz*z.v[1],ay=z.v[5]-wz*z.v[0];q.u=(c*ax+s*ay)*k;q.v=(-s*ax+c*ay)*k;q.la=r;return q;}
typedef complex<double> cd;
// points of the section near the start, after each lap
static bool suite(double x,double y,int K,vector<Se>&S){E z={{x,y,1,0,0,0,0,0}};double h=1e-3;S.clear();S.push_back(lire(z));for(int n=1;n<K;n++){double la=S.back().la,T=2*PP*la*sqrt(la);if(!va(z,T,h,2e-12))return false;// Newton: exactly on the section
  for(int it=0;it<6;it++){E d;ch(z,d);double g=gr(z),gd=z.v[6]*z.v[6]+z.v[7]*z.v[7]+z.v[2]*d.v[6]+z.v[3]*d.v[7];double dt=-g/gd;if(fabs(dt)>.05)return false;E y;pas(z,dt,y);z=y;if(fabs(dt)<1e-12)break;}
  Se q=lire(z);if(hypot(q.x-X3,q.y-Y3)>.05)return false;S.push_back(q);}return true;}
static double Ei[2][2],w0[2];
// main frequency near w: maximum of the Fourier transform, with a Hann window
static double pic(const vector<double>&s,double w){int K=s.size();double m=0;for(double a:s)m+=a;m/=K;auto F=[&](double q){cd e=polar(1.,-q),p=1,r=0;for(int n=0;n<K;n++){double f=1-cos(2*M_PI*(n+.5)/K);r+=f*(s[n]-m)*p;p*=e;}return abs(r)/K;};double b=w,bv=0;for(double q=w-.25;q<w+.25;q+=1.5/K){double v=F(q);if(v>bv){bv=v;b=q;}}double d=1.5/K;for(int i=0;i<30;i++){double a=F(b-d),c=F(b+d),v=F(b);if(a>v){b-=d;}else if(c>v){b+=d;}else d*=.5;if(d<1e-11)break;}return b;}
int main(int c,char**v){double e=1e-6;vector<Se>S,T;double C[2][2];double dx=1e-6,dy=1e-6;for(int k=0;k<2;k++){suite(X3+(k==0?dx:0),Y3+(k==1?dy:0),2,S);suite(X3-(k==0?dx:0),Y3-(k==1?dy:0),2,T);C[0][k]=(S[1].x-T[1].x)/2e-6;C[1][k]=(S[1].y-T[1].y)/2e-6;}(void)e;
 double tr=C[0][0]+C[1][1],de=C[0][0]*C[1][1]-C[0][1]*C[1][0],r=sqrt(tr*tr/4-de);double l[2]={tr/2-r,tr/2+r};double V[2][2];for(int k=0;k<2;k++){double a=C[0][1],b=l[k]-C[0][0];double n=hypot(a,b);V[0][k]=a/n;V[1][k]=b/n;w0[k]=acos(l[k]);}
 fprintf(stderr,"cos %.6f %.6f  w %.6f %.6f  directions (%.5f,%.5f) (%.5f,%.5f)\n",l[0],l[1],w0[0],w0[1],V[0][0],V[1][0],V[0][1],V[1][1]);double D=V[0][0]*V[1][1]-V[0][1]*V[1][0];Ei[0][0]=V[1][1]/D;Ei[0][1]=-V[0][1]/D;Ei[1][0]=-V[1][0]/D;Ei[1][1]=V[0][0]/D;
 double A=atof(v[1]),Bm=atof(v[2]);int n=atoi(v[3]),K=atoi(v[4]),NM=atoi(v[5]);int L=2*n;vector<double>W1(L*L,0),W2(L*L,0);auto P=[&](double s1,double s2,double&x,double&y){x=X3+V[0][0]*s1+V[0][1]*s2;y=Y3+V[1][0]*s1+V[1][1]*s2;};
 for(int j=0;j<L;j++)for(int i=0;i<L;i++){double s1=A*(i-n+.5)/n,s2=Bm*(j-n+.5)/n;double x,y;P(s1,s2,x,y);if(!suite(x,y,K,S))continue;double w[2];for(int k=0;k<2;k++){vector<double>s;for(auto&q:S)s.push_back(Ei[k][0]*(q.x-X3)+Ei[k][1]*(q.y-Y3));w[k]=pic(s,w0[k]);}W1[j*L+i]=w[0];W2[j*L+i]=w[1];}
 fprintf(stderr,"grid done\n");
 // directions of the velocities after one lap, for each of the two modes
 double Q[2][2],Qi[2][2];for(int k=0;k<2;k++){double x,y;P(k==0?1e-6:0,k==1?1e-6:0,x,y);suite(x,y,2,S);P(k==0?-1e-6:0,k==1?-1e-6:0,x,y);suite(x,y,2,T);Q[0][k]=(S[1].u-T[1].u)/2e-6;Q[1][k]=(S[1].v-T[1].v)/2e-6;}{double D3=Q[0][0]*Q[1][1]-Q[0][1]*Q[1][0];Qi[0][0]=Q[1][1]/D3;Qi[0][1]=-Q[0][1]/D3;Qi[1][0]=-Q[1][0]/D3;Qi[1][1]=Q[0][0]/D3;}
 // velocities after N laps, in these directions
 auto F=[&](double x,double y,int N,double&u,double&vv){vector<Se>R;if(!suite(x,y,N+1,R))return false;u=Qi[0][0]*R[N].u+Qi[0][1]*R[N].v;vv=Qi[1][0]*R[N].u+Qi[1][1]*R[N].v;return true;};
 struct Pt{double s1,s2;int N;};vector<Pt>pts;long ess=0;
 for(int N=(c>6?atoi(v[6]):1);N<=NM;N+=(c>7?atoi(v[7]):1)){for(int j=0;j+1<L;j++)for(int i=0;i+1<L;i++)for(int t=0;t<2;t++){int a[3]={j*L+i,t?(j+1)*L+i+1:j*L+i+1,t?(j+1)*L+i:(j+1)*L+i+1};if(W1[a[0]]==0||W1[a[1]]==0||W1[a[2]]==0)continue;double u[3],q[3];for(int k=0;k<3;k++){u[k]=W1[a[k]]*N/M_PI;q[k]=W2[a[k]]*N/M_PI;}
   double d=(u[1]-u[0])*(q[2]-q[0])-(u[2]-u[0])*(q[1]-q[0]);if(fabs(d)<1e-9)continue;int m0=ceil(min(u[0],min(u[1],u[2]))),m1=floor(max(u[0],max(u[1],u[2]))),p0=ceil(min(q[0],min(q[1],q[2]))),p1=floor(max(q[0],max(q[1],q[2])));if(m1-m0>4||p1-p0>4)continue;
   for(int m=m0;m<=m1;m++)for(int p=p0;p<=p1;p++){double b=((m-u[0])*(q[2]-q[0])-(u[2]-u[0])*(p-q[0]))/d,g=((u[1]-u[0])*(p-q[0])-(m-u[0])*(q[1]-q[0]))/d;if(b<-.05||g<-.05||b+g>1.05)continue;double si[3],sj[3];for(int k=0;k<3;k++){si[k]=A*(a[k]%L-n+.5)/n;sj[k]=Bm*(a[k]/L-n+.5)/n;}double s1=si[0]+b*(si[1]-si[0])+g*(si[2]-si[0]),s2=sj[0]+b*(sj[1]-sj[0])+g*(sj[2]-sj[0]);double x,y;P(s1,s2,x,y);ess++;
     bool ok=false;double hx=1e-8;double z1=s1,z2=s2;bool deja=false;for(auto&o:pts)if(o.N==N&&hypot((o.s1-s1)/A,(o.s2-s2)/Bm)<.004){deja=true;break;}if(deja)continue;double J[2][2]={{0,0},{0,0}},D2=0,pr=1e9;for(int it=0;it<14;it++){double f0,f1,a0,a1,b0,b1;P(z1,z2,x,y);if(!F(x,y,N,f0,f1))break;double no=hypot(f0,f1);if(it>0&&no<2e-8){ok=true;break;}if(it==0||(no>.35*pr&&it<9)){double xx,yy;P(z1+hx,z2,xx,yy);if(!F(xx,yy,N,a0,a1))break;P(z1,z2+hx,xx,yy);if(!F(xx,yy,N,b0,b1))break;J[0][0]=(a0-f0)/hx;J[0][1]=(b0-f0)/hx;J[1][0]=(a1-f1)/hx;J[1][1]=(b1-f1)/hx;D2=J[0][0]*J[1][1]-J[0][1]*J[1][0];if(D2==0)break;}pr=no;double e1=-(f0*J[1][1]-J[0][1]*f1)/D2,e2=-(J[0][0]*f1-J[1][0]*f0)/D2;double le=hypot(e1/A,e2/Bm);if(le>.05){if(it>2)break;e1*=.05/le;e2*=.05/le;}z1+=e1;z2+=e2;if(hypot((z1-s1)/A,(z2-s2)/Bm)>.12)break;}
     if(!ok)continue;double r1=z1,r2=z2;if(fabs(r1)>1.2*A||fabs(r2)>1.2*Bm)continue;bool nv=true;for(auto&o:pts)if(fabs(o.s1-r1)<3e-8&&fabs(o.s2-r2)<3e-8){nv=false;break;}if(!nv)continue;pts.push_back({r1,r2,N});printf("%d %.10g %.10g %.12f %.12f\n",N,r1,r2,x,y);fflush(stdout);}}
  if(N%4<2)fprintf(stderr,"N=%d starts %zu tries %ld\n",N,pts.size(),ess);}}
