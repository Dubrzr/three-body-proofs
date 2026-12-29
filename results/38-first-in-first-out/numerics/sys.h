// trois masses egales, moment cinetique nul, coordonnees a_k = +-sqrt(s - r_k) (Lemaitre), b_k conjuguees ; temps regularise dt = r1 r2 r3 dtau
#pragma once
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <algorithm>
using namespace std;
struct Z{double a[3],b[3],t;};
static double EN;
static inline void champ(const Z&z,Z&d){const double*a=z.a,*b=z.b;double q[3]={a[0]*a[0],a[1]*a[1],a[2]*a[2]},s=q[0]+q[1]+q[2],r[3]={s-q[0],s-q[1],s-q[2]};
 double L[3]={a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]},M[3]={r[0]*L[0],r[1]*L[1],r[2]*L[2]};
 double Ma[3]={M[1]*a[2]-M[2]*a[1],M[2]*a[0]-M[0]*a[2],M[0]*a[1]-M[1]*a[0]},bM[3]={b[1]*M[2]-b[2]*M[1],b[2]*M[0]-b[0]*M[2],b[0]*M[1]-b[1]*M[0]};
 double g[3],rb=0,G=0;for(int k=0;k<3;k++){g[k]=s*b[k]*b[k]+L[k]*L[k];rb+=r[k]*b[k]*b[k];G+=g[k];}double P=r[0]*r[1]*r[2],S=r[0]*r[1]+r[1]*r[2]+r[2]*r[0];
 for(int k=0;k<3;k++){d.a[k]=.25*(s*r[k]*b[k]+Ma[k]);double c2=S-0;(void)c2;int i=(k+1)%3,j=(k+2)%3;double dS=2*a[k]*(4*s-r[i]-r[j]),dP=2*a[k]*(r[k]*r[j]+r[k]*r[i]);d.b[k]=-.25*(bM[k]+a[k]*rb+a[k]*(g[i]+g[j]))+dS+EN*dP;}
 d.t=P;}
static double Kham(const Z&z){const double*a=z.a,*b=z.b;double q[3]={a[0]*a[0],a[1]*a[1],a[2]*a[2]},s=q[0]+q[1]+q[2],r[3]={s-q[0],s-q[1],s-q[2]};double L[3]={a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};double A=0;for(int k=0;k<3;k++)A+=r[k]*(s*b[k]*b[k]+L[k]*L[k]);return A/8-(r[0]*r[1]+r[1]*r[2]+r[2]*r[0])-EN*r[0]*r[1]*r[2];}
static Z comb(const Z&z,double h,const Z*k,const double*c,int n){Z r=z;for(int i=0;i<n;i++)if(c[i]!=0)for(int j=0;j<7;j++)((double*)&r)[j]+=h*c[i]*((double*)&k[i])[j];return r;}
// Runge-Kutta-Fehlberg 7(8)
static const double B78[13][12]={{0},{2./27},{1./36,1./12},{1./24,0,1./8},{5./12,0,-25./16,25./16},{1./20,0,0,1./4,1./5},{-25./108,0,0,125./108,-65./27,125./54},{31./300,0,0,0,61./225,-2./9,13./900},{2,0,0,-53./6,704./45,-107./9,67./90,3},{-91./108,0,0,23./108,-976./135,311./54,-19./60,17./6,-1./12},{2383./4100,0,0,-341./164,4496./1025,-301./82,2133./4100,45./82,45./164,18./41},{3./205,0,0,0,0,-6./41,-3./205,-3./41,3./41,6./41,0},{-1777./4100,0,0,-341./164,4496./1025,-289./82,2193./4100,51./82,33./164,12./41,0,1}};
static bool pas78(const Z&z,double&h,Z&y,double tol,double&hs){for(int e=0;e<60;e++){Z k[13];champ(z,k[0]);for(int i=1;i<13;i++){Z w=comb(z,h,k,B78[i],i);champ(w,k[i]);}static const double C8[13]={0,0,0,0,0,34./105,9./35,9./35,9./280,9./280,0,41./840,41./840};y=comb(z,h,k,C8,13);double er=0,sa=0,sb=0;for(int j=0;j<3;j++){sa=max(sa,fabs(z.a[j]));sb=max(sb,fabs(z.b[j]));}sb=max(sb,1.);for(int j=0;j<6;j++){double x=41./840*h*(((double*)&k[0])[j]+((double*)&k[10])[j]-((double*)&k[11])[j]-((double*)&k[12])[j]);er=max(er,fabs(x)/(j<3?sa:sb));}
  double f=er>0?.9*pow(tol/er,1./8):4;if(er<=tol){hs=h*min(4.,max(.2,f));return true;}h*=max(.1,min(.9,f));}return false;}
static void depart(double V,double T,Z&z){z.a[0]=1;z.a[1]=V;z.a[2]=V*T;for(int k=0;k<3;k++)z.b[k]=0;z.t=0;double q[3]={1,V*V,V*V*T*T},s=q[0]+q[1]+q[2];EN=-(1/(s-q[0])+1/(s-q[1])+1/(s-q[2]));}
