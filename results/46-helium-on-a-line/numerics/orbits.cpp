// For each primitive periodic sequence of types S/X, the periodic motion of Theorem 1 (bisection on the line h = -1/2, then Newton),
// its trace and the logarithm of its multiplier over a period up to the exchange of the electrons.   ./orbits eps nmax
#include "flow.h"
static int side(R y,R v,const std::string&w,int&k){ T a=state(y,v); int no=1,o=1; for(k=0;k<(int)w.size();k++){ char c; int r=next_hit(a,no,c); if(r==3)return 0; if(r==2)return -o; if(r==1)return o;
   if(a.e[0]>=0||a.e[1]>=0){ int i=a.e[0]>=0?0:1; if(i==no){ if(c!=w[k])return c=='S'?o:-o; return -((c=='X')?-o:o);} }
   if(c!=w[k])return c=='S'?o:-o; if(c=='X')o=-o; } return 0; }
static bool Fn(R y,R v,int n,R&y2,R&v2){ T a=state(y,v); int no=1; char c; for(int k=0;k<n;k++) if(next_hit(a,no,c)) return false; int o=1-no; y2=a.q[o]*a.q[o]; v2=a.w[o]/a.q[o]; return true; }
int main(int c,char**av){ EP=c>1?atof(av[1]):.5; int nmax=c>2?atoi(av[2]):4; R Z=1-.3*EP;
 for(int n=1;n<=nmax;n++) for(int b=0;b<(1<<n);b++){ std::string w; for(int i=0;i<n;i++) w+=((b>>i)&1)?'X':'S'; if(w.find('X')==std::string::npos) continue;
   bool prim=true; for(int r=1;r<n;r++){ std::string u=w.substr(r)+w.substr(0,r); if(u<w||u==w) prim=false; } if(!prim) continue;
   std::string W; int per=18/n+2; for(int i=0;i<2*per;i++) W+=w; R lo=-9,hi=9; int k=0; for(int it=0;it<200&&hi-lo>1e-16;it++){ R t=(lo+hi)/2,v=sinh(t),y=Z/(v*v/2+.5); int s=side(y,v,W,k); if(!s)break; if(s<0)lo=t; else hi=t; }
   R t=(lo+hi)/2,v=sinh(t),y=Z/(v*v/2+.5); side(y,v,W,k); R Y,V,M[2][2]; bool ok=Fn(y,v,(k/2)/n*n,Y,V);
   for(int it=0;it<12&&ok;it++){ R a,b2,d=1e-6*Y,f=1e-6,p,q,r1,s1,yp,vp,ym,vm; ok=Fn(Y,V,n,a,b2)&&Fn(Y+d,V,n,yp,vp)&&Fn(Y-d,V,n,ym,vm)&&Fn(Y,V+f,n,p,q)&&Fn(Y,V-f,n,r1,s1); if(!ok)break;
     M[0][0]=(yp-ym)/(2*d);M[1][0]=(vp-vm)/(2*d);M[0][1]=(p-r1)/(2*f);M[1][1]=(q-s1)/(2*f); R A=M[0][0]-1,B=M[0][1],C=M[1][0],D=M[1][1]-1,De=A*D-B*C,g0=a-Y,g1=b2-V,dy=-(D*g0-B*g1)/De,dv=-(-C*g0+A*g1)/De; Y+=dy;V+=dv; if(fabs(dy)+fabs(dv)<1e-11)break; }
   if(!ok){printf("%-7s not found\n",w.c_str());continue;} R tr=M[0][0]+M[1][1],L=fabs(tr)/2+sqrt(tr*tr/4-1); printf("%-7s y %.6f  v %+.6f  h %+.4f  trace %+.5f  ln|multiplier| %.4f\n",w.c_str(),Y,V,V*V/2-Z/Y,tr,log(L)); } }
