// Random tests, in ordinary arithmetic, of the lemmas of the paper.   ./tests scale
#include "flow.h"
static std::mt19937_64 rg(5); static R U(){static std::uniform_real_distribution<double> u(0,1);return u(rg);}
static bool one(R y,R v,R&y2,R&v2,char&c){T a=state(y,v);int no=1;if(next_hit(a,no,c))return false;int o=1-no;if(a.e[0]>=0||a.e[1]>=0)return false;y2=a.q[o]*a.q[o];v2=a.w[o]/a.q[o];return true;}
int main(int c,char**av){ R k=c>1?atof(av[1]):1; const R EPS[]={.5,.35,.2,.05,.01};
 { long n=0,bad=0; R mS=99,mX=99; for(R e:EPS){ EP=e; R Z=1-.3*EP; for(int i=0;i<24000*k;i++){ R y=.03*pow(300,U()),lo=std::max(-1/y,-1-EP/y),en=lo*U(),v=(U()<.5?-1:1)*sqrt(2*(en+1/y)),h=v*v/2-Z/y; auto Y=[&](R hh,R vv){return Z/(vv*vv/2-hh);};
    char t,t2;R a,b;if(!one(y,v,a,b,t))continue;R d=1e-5*fabs(Z/y),f=1e-5*(1+fabs(v)),m[2][2];bool ok=true;for(int j=0;j<2&&ok;j++){R a1,b1,a2,b2,vp=v+(j?f:0),vm=v-(j?f:0);ok=one(Y(h+(j?0:d),vp),vp,a1,b1,t2)&&t2==t&&one(Y(h-(j?0:d),vm),vm,a2,b2,t2)&&t2==t;if(!ok)break;R q=j?f:d;m[0][j]=((b1*b1/2-Z/a1)-(b2*b2/2-Z/a2))/(2*q);m[1][j]=(b1-b2)/(2*q);}if(!ok)continue;
    n++;R s=t=='S'?1:-1;if(!(s*m[0][0]>0&&s*m[0][1]>0&&s*m[1][0]>0&&s*m[1][1]>0)){bad++;continue;}R r=a*a/(y*y)*pow(sqrt(m[0][0]*m[1][1])+sqrt(m[0][1]*m[1][0]),2);if(t=='S')mS=std::min(mS,r);else mX=std::min(mX,r);} }
   printf("Lemma 2  : %ld pairs of consecutive hits, %ld with a wrong sign ; smallest factor of L : %.3f (S), %.3f (X)\n",n,bad,mS,mX); fflush(stdout); }
 { long n=0,f=0;for(R e:{.5,.4,.3,.2,.1,.05,.02,.005}){EP=e;for(int i=0;i<=60;i++)for(int s=-1;s<=1;s+=2){R y=1e-7,Z=1-.3*e,k0=s<0?1-e:Z,k1=s<0?Z:1,q=k0+(k1-k0)*(i/60.),v=s*sqrt(2*q/y);T a=state(y,v);int no=1,att=s<0?1:0;char c;bool ok=false,back=false;
    for(int j=0;j<60;j++){int r=next_hit(a,no,c);if(r==1){ok=(1-no)==att;break;}if(r==2){ok=no==att;break;}if(r)break;if(no==att){back=true;break;}if(a.e[att]>0&&a.w[att]*a.q[att]>0){ok=true;break;}}n++;if(back||!ok)f++;}}
   printf("Barriers : %ld states near the triple collision from which an electron must leave, %ld exceptions\n",n,f); fflush(stdout); }
 { long n=0,f=0; for(R e:{.5,.3,.1,.02}){ EP=e; for(int j=0;j<5;j++){ R cc=-U()*.999-.0005; int st=0; for(R t=-5;t<=5.0001;t+=.04){ R v=sinh(t)/1.5,y=(1-.3*EP)/(v*v/2-cc); T a=state(y,v); int no=1; char c; int cl,r=next_hit(a,no,c);
      if(r==2)cl=0; else if(r==1)cl=3; else { bool x=c=='X'; cl=x?1:2; for(int q=0;q<150;q++){ int z=next_hit(a,no,c); if(z==1){cl=x?0:3;break;} if(z||c=='X')break; } } n++; if(cl<st)f++; else st=cl; } } }
   printf("Lemma 6  : %ld states on lines h=const, order (inner electron leaves, X, S, outer electron leaves) : %ld exceptions\n",n,f); fflush(stdout); }
 { long n=0,f=0; for(R e:{.5,.3,.1,.02}){ EP=e; for(int i=0;i<1500;i++){ R h=pow(10,-3*U())*5*U(),v=sqrt(2*h/(.3*EP))*(1+pow(10,-4+5*U())*U()); if(v*v/2<=h)continue; R y=(1-.3*EP)/(v*v/2-h); T a=state(y,v); if(!(a.e[0]<0&&a.e[1]<0))continue; n++; int no=1; char c; for(int q=0;q<60;q++){ if(next_hit(a,no,c))break; if(c=='X'){f++;break;} } } }
   printf("Strip    : %ld states with h>0, v>0 ; the outer electron comes back : %ld\n",n,f); } }
