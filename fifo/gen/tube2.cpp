// tube de sortie, memes parametres que Coq : ./tube2 j sg v0 v1 g0 g1   (unites 1/65536) ; variables X0=v X1=z3 X2=zd redresse X3=e
#include "arbre.h"
#include "ecrit.h"
static int DG=6;static TM M2(const TM&x,const TM&y){return mul(x,y,DG);}
static const double OP=-.8051,OM=-4.96842,BET=-2.3094,NA=.064,NB_c=-.975,NC_=2.013,ND=-.145;
static TM Kt(const TM*a,const TM*b,const TM&Pi){TM q[3],A=cst(0);for(int k=0;k<3;k++){q[k]=M2(a[k],a[k]);A=add(A,q[k]);}TM r[3],mm[3];for(int k=0;k<3;k++){int i=(k+1)%3,j=(k+2)%3;r[k]=add(q[i],q[j]);mm[k]=add(M2(a[j],b[i]),M2(a[i],b[j]),-1);}TM R=cst(0);for(int k=0;k<3;k++)R=add(R,M2(r[k],add(M2(A,M2(b[k],b[k])),M2(mm[k],mm[k]))));TM p=add(add(M2(r[0],r[1]),M2(r[1],r[2])),M2(r[2],r[0]));return add(add(R,p,-8),M2(Pi,M2(r[0],M2(r[1],r[2]))),8);}
static double sup_(const TM&t){return t.c0()+(t.s-fabs(t.c0()))+t.e;}
int main(int nc,char**av){regl();MODE=1;if(getenv("DG"))DG=atoi(getenv("DG"));int j=atoi(av[1]),sg=atoi(av[2]);double lo[4]={atof(av[3]),atof(av[5]),-459,0},hi[4]={atof(av[4]),atof(av[6]),459,328};int cp=getenv("CP")?atoi(getenv("CP")):60;
 auto lv=[&](int v){vector<double> h(4,0.);h[v]=(hi[v]-lo[v])/131072.;return linv((hi[v]+lo[v])/131072.,h);};double rho=13107/65536.;
 TM v=lv(0),z3=lv(1),zt=lv(2),Pi=lv(3);TM y[3];y[j]=cst(sg*rho);y[(j+1)%3]=sca(v,-sg);y[(j+2)%3]=sca(add(v,cst(rho),-1),sg);
 TM dy=add(y[0],y[1],-1),den=add(add(cst(1),y[2],NB_c/2),z3,NC_);TM num=add(add(zt,sca(M2(dy,y[2]),-1),NA),M2(z3,dy),-NB_c/2);num=add(num,M2(Pi,dy),ND);TM zd=M2(num,inverse(den,DG));TM z[3];z[2]=z3;z[0]=add(sca(z3,-.5),zd,.5);z[1]=add(sca(z3,-.5),zd,-.5);
 TM a[3],o[3],b[3],a0[3],o0[3],P0=Pi;for(int k=0;k<3;k++){a[k]=add(cst(1),add(y[k],z[k]));o[k]=add(sca(y[k],OP),sca(z[k],OM));a0[k]=a[k];a0[k].e=0;o0[k]=o[k];o0[k].e=0;}
 TM bm=cst(BET);for(int it=0;it<6;it++){for(int k=0;k<3;k++)b[k]=add(bm,o0[k]);TM K=Kt(a0,b,P0);bm=add(bm,K,1/83.);bm.e=0;bm.fin();}
 for(int k=0;k<3;k++)b[k]=add(bm,o[k]);TM K=Kt(a,b,Pi);double res=K.maj();TM q[3],S=cst(0);for(int k=0;k<3;k++){q[k]=M2(a[k],a[k]);S=add(S,q[k]);}TM L=cst(0),C2=cst(0);for(int k=0;k<3;k++){int i=(k+1)%3,jj=(k+2)%3;TM r=add(q[i],q[jj]),m=add(M2(a[jj],b[i]),M2(a[i],b[jj]),-1),nn=add(a[jj],a[i],-1);L=add(L,M2(r,add(M2(S,b[k]),M2(m,nn))),2);C2=add(C2,M2(r,add(S,M2(nn,nn))));}
 double pente=-sup_(L)-.25*sup_(C2)-1e-9;double del=res/pente+2*ULP;
 Etat E;E.E=cst(1);E.w=cst(1);E.Pi=Pi;E.V=cst(1);E.T=cst(1);for(int k=0;k<3;k++){E.P[2*k]=a[k];E.P[2*k+1]=b[k];E.n[k]=0;E.s[k]=1;}for(int i=0;i<6;i++){E.rho[i]=0;for(int q=0;q<6;q++)E.B[i][q]=i==q;}for(int i=0;i<6;i++)E.B[i][1]=i%2;E.rho[1]=del;
 double gn=0;int r=resout(E,.002,DG,1,cp,0,gn);double t[7]={0};if(r>=0){compte(r,t);if(getenv("OUT")){FO=fopen(getenv("OUT"),"w");ecrA(r);fclose(FO);}}
 printf("{\"ok\":%s,\"pente\":%.1f,\"del\":%.1e,\"dir\":%d,\"k\":%zu,\"pas\":%.0f,\"fi\":%.0f,\"coq\":%.1f,\"t\":%.1f}\n",r>=0?"true":"false",pente,del,ARB[0].fin==3?ARB[0].dir:-1,ARB[0].l.size(),t[0],t[4],t[3],chrono_());}
