#pragma once
#include "pasm.h"
#include "evade.h"
static double chrono_(){return (double)clock()/CLOCKS_PER_SEC;}
static double MRG=.2,TOLF=0;static int DLX=3,DX=9;static double CE1=.3,CE2=3e-4;static double CB_=0,CP_=0,TC_=0;
static double EMAX=1e-4,THE=.0005,TLIM=1e9,WX=.3;static int TRACE=0,NMAX=200,NGUI=5;
// ---------- coordonnees locales pres de L- (en tenant compte des parametres reduits) ----------
static bool localc(const E6&x,double v,double t,double Pi_red,double*y,double*z,double&e){double a[3]={x[0],v*x[2],v*t*x[4]},b[3]={v*x[1],x[3],t*x[5]};double Pi=Pi_red/(v*v);for(int k=0;k<3;k++)if(a[k]<0){a[k]=-a[k];b[k]=-b[k];}double mu=(a[0]+a[1]+a[2])/3,bm=(b[0]+b[1]+b[2])/3;for(int k=0;k<3;k++){double u=a[k]/mu-1,o=b[k]-bm;z[k]=(o-op_*u)/(om_-op_);y[k]=u-z[k];}e=Pi*mu*mu;return true;}
static double n3(const double*x){return sqrt(x[0]*x[0]+x[1]*x[1]+x[2]*x[2]);}
static bool dansBloc(const E6&x,double v,double t,double Pi,double f=1){if(v<=0||t<=0||MODE==1)return false;double y[3],z[3],e;localc(x,v,t,Pi,y,z,e);double m=0;for(int k=0;k<3;k++)m=max(m,fabs(y[k]));if(m>RHOB*f||e>EB*f||fabs(z[2])>.5)return false;double q[3],mq=0;for(int k=0;k<3;k++){q[k]=NFA*y[k]*y[k]+NFB*y[k]*z[k]+NFC*z[k]*z[k];mq+=q[k]/3;}for(int k=0;k<3;k++)z[k]-=q[k]-mq+NFD*e*y[k];return fabs(z[2])<=ZB*f&&fabs(z[0]-z[1])<=ZAB*f;}
// ---------- guide : croissance d'une petite erreur depuis l'etat courant jusqu'a la decision ----------
static int NGMAX=400;
static double nor(const E6&d,double A,double B){double m=0;for(int i=0;i<6;i++)m=max(m,fabs(d[i])/(i%2?B:A));return m;}
struct Gui{double G;double tk;bool fini;};
static Gui guide1(E6 z,Par q,double v,double t,const int*n0,const int*s0,double Tmax=1e300){double A0=0,B0=1.5;for(int k=0;k<3;k++){A0=max(A0,fabs(z[2*k]));B0=max(B0,fabs(z[2*k+1]));}const double E=1e-6;array<E6,6> d;for(int j=0;j<6;j++){d[j].fill(0);d[j][j]=j%2?B0:A0;}double tk=0,best=1;
 for(int n=0;n<NGMAX;n++){if(evD(z,q)>=0)return {best,tk,true};Tay T;tay(z,q,T);double h=pasde(T);
  E6 z1=av(T,h);double A=0,B=1.5;for(int k=0;k<3;k++){A=max(A,fabs(z1[2*k]));B=max(B,fabs(z1[2*k+1]));}double g=0;for(int j=0;j<6;j++){double m=nor(d[j],A,B);if(m==0)continue;double f=E/m;E6 y=z;for(int i=0;i<6;i++)y[i]+=f*d[j][i];Tay U;tay(y,q,U);E6 y1=av(U,h);for(int i=0;i<6;i++)d[j][i]=(y1[i]-z1[i])/f;}for(int i=0;i<6;i++){double s=0;for(int j=0;j<6;j++)s+=fabs(d[j][i]);g=max(g,s/(i%2?B:A));}best=max(best,g);z=z1;tk+=h;}
 return {best,tk,false};}
static double evp(const TM&x,const double*pt){double r=0;for(int i=0;i<nco(x.d);i++){double m=x.c[i];for(int v=0;v<NV;v++)for(int q=0;q<EX[i][v];q++)m*=pt[v];r+=m;}return r;}
static vector<array<double,NV>> PTS;static void initPts(){array<double,NV> o;o.fill(0);PTS.push_back(o);for(int m=0;m<(1<<NV);m++){array<double,NV> p;for(int v=0;v<NV;v++)p[v]=(m>>v&1)?.6:-.6;PTS.push_back(p);}}
static double guide(const Etat&E){if(PTS.empty())initPts();double G=1;for(size_t p=0;p<PTS.size()&&(int)p<NGUI;p++){const double*u=PTS[p].data();E6 z;for(int i=0;i<6;i++)z[i]=evp(E.P[i],u);Par q={evp(E.E,u),evp(E.w,u),evp(E.Pi,u)};double V=evp(E.V,u),T=evp(E.T,u);if(V>1)V=1;G=max(G,guide1(z,q,V,T,E.n,E.s).G);}return G;}
// ---------- coupe ----------
static TM moitieT(const TM&x,int dir,double s){if(x.d<=0)return x;TM r;r.d=x.d;for(int i=0;i<nco(x.d);i++)r.c[i]=0;static double C[DM+2][DM+2];if(C[0][0]==0)for(int n=0;n<=DM;n++){C[n][0]=1;for(int k=1;k<=n;k++)C[n][k]=C[n-1][k-1]+(k<n?C[n-1][k]:0);}
 static int BAS[NC][NV];static bool init=false;if(!init){init=true;for(int i=0;i<NC;i++)for(int v=0;v<NV;v++){BAS[i][v]=-1;if(EX[i][v]>0)for(int k=NCO[DEG[i]-1];k<NCO[DEG[i]];k++){bool ok=true;for(int w=0;w<NV;w++)ok&=EX[k][w]==EX[i][w]-(w==v);if(ok)BAS[i][v]=k;}}}
 for(int i=0;i<nco(x.d);i++){int m=EX[i][dir];double z=x.c[i]*ldexp(1.,-m);int k=i;for(int l=m;l>=0;l--){r.c[k]+=z*C[m][l]*((m-l)&1?s:1);if(l)k=BAS[k][dir];}}r.e=x.e;r.fin();return r;}
static Etat moitie(const Etat&E,int dir,int s){Etat F=E;for(auto&p:F.P)p=moitieT(p,dir,s);F.E=moitieT(E.E,dir,s);F.w=moitieT(E.w,dir,s);F.Pi=moitieT(E.Pi,dir,s);F.V=moitieT(E.V,dir,s);F.T=moitieT(E.T,dir,s);return F;}
// ---------- appartenance au bloc, pour toute la case ----------
static bool blocCase(const Etat&E,double*val=nullptr){if(MODE==1)return false;int D=4;const TM&V=E.V,&T=E.T;double vm=V.c0()-(V.s-fabs(V.c0()));if(vm<=0||T.c0()-(T.s-fabs(T.c0()))<=0)return false;TM x[6];for(int i=0;i<6;i++){x[i]=tronq(E.P[i],D);double r=0;for(int j=0;j<6;j++)r+=fabs(E.B[i][j])*E.rho[j];x[i].e+=r;}TM a[3]={x[0],mul(V,x[2],D),mul(mul(V,T,D),x[4],D)},b[3]={mul(V,x[1],D),x[3],mul(T,x[5],D)};for(int k=0;k<3;k++)if(a[k].c0()<0){a[k]=sca(a[k],-1);b[k]=sca(b[k],-1);}
 TM mu=sca(add(add(a[0],a[1]),a[2]),1/3.),bm=sca(add(add(b[0],b[1]),b[2]),1/3.);double m0=mu.c0(),ml=m0-(mu.s-fabs(m0))-mu.e,mh=m0+(mu.s-fabs(m0))+mu.e;if(!(ml>0))return false;double ym=0;TM zz[3],yy[3];for(int k=0;k<3;k++){TM u=add(a[k],mu,-1),o=mul(add(b[k],bm,-1),mu,D);zz[k]=sca(add(o,u,-op_),1/(om_-op_));yy[k]=add(u,zz[k],-1);ym=max(ym,yy[k].maj()/ml);}
 double e=(E.Pi.s+E.Pi.e)/(vm*vm)*mh*mh;if(val){val[0]=ym;val[1]=zz[2].maj()/ml;val[2]=add(zz[0],zz[1],-1).maj()/ml;val[3]=e;}if(ym>RHOB||e>EB||zz[2].maj()/ml>.5)return false;
 // redressement, en unites mu^2
 TM q[3],m=cst(0);for(int k=0;k<3;k++){q[k]=add(add(sca(mul(yy[k],yy[k],D),NFA),mul(yy[k],zz[k],D),NFB),mul(zz[k],zz[k],D),NFC);m=add(m,q[k],1/3.);}TM iv=sca(mul(mul(mu,mu,D),mu,D),1/(V.c0()*V.c0()));double rel=(V.s+V.e)/fabs(V.c0())-1;TM pm=mul(E.Pi,iv,D);pm.e+=pm.maj()*3*rel;TM zt[3];for(int k=0;k<3;k++)zt[k]=add(add(mul(zz[k],mu,D),add(q[k],m,-1),-1),mul(pm,yy[k],D),-NFD);
 double z3=zt[2].maj()/(ml*ml),zd=add(zt[0],zt[1],-1).maj()/(ml*ml);if(val){val[1]=z3;val[2]=zd;}return z3<=ZB&&zd<=ZAB;}
// ---------- arbre ----------
struct Pt{Etat E;double mb=0,mp=0;double w[NV],er,G,h;double lar()const{double m=0;for(double x:w)m=max(m,x);return m;}int dirm()const{int b=0;for(int v=1;v<NV;v++)if(w[v]>w[b])b=v;return b;}int D,DL;Diag dg;};static double EXM=1.02,ERM=.03;
struct Noeud{vector<Cert> l;vector<array<double,3>> co;int fin=0;/*1 acquis 2 bloc 3 coupe*/int dir=0,g=-1,d=-1;};
static vector<Noeud> ARB;static long NPAS=0,NESS=0,NCUT=0,NF=0,NB_=0,NKO=0,CA[10]={0};static double COUT=0;
static double cout_(int N,int NB,int D,int DL){auto c=[](int n){return (n+1.)*(n+2)*(n+3)*(n+4)/24;};return 77*(N+1)*(N+2)/2.*c(D)+863*(NB+1)*(NB+2)/2.*c(DL);}
// avance d'un pas depuis P ; choisit ordres et degres
static bool avance(const Pt&P,Pt&Q,Cert&C,int&cause){double tol=TOLF>0?TOLF:max(THE*EMAX/P.G,64*ULP);tol=min(tol,1e-6);int N=max(8,min(28,(int)lround(.5*log(1/tol))+1)),NB=max(5,min(14,(int)lround(N*.55)));double h=P.h;int D=P.D,DL=P.DL,nc=0;Diag dg;Etat F;bool bon=false;for(int ech=0;ech<40;ech++){C=Cert();C.h=h>=1?ldexp(round(ldexp(h,12)),-12):ldexp(round(ldexp(h,24)),-24);if(!(C.h>1e-6)){cause=6;return false;}C.el1=CE1>0?ldexp(1.,(int)floor(log2(CE1*tol))):0;C.el2=CE2>0?ldexp(1.,(int)floor(log2(CE2))):0;MB_=MP_=0;C.N=N;C.NB=NB;C.D=D;C.DL=min(DL,D);C.D2=D;dg=Diag();NESS++;if(!pas(P.E,F,C,&dg)){cause=CAUSE;h*=cause==4?.65:.75;if(cause==4&&++nc>9)return false;continue;}
   if(dg.tA>tol){h*=max(.3,.9*pow(tol/dg.tA,1./(N+1)));continue;}if(dg.tB>2e-3){if(NB<14&&dg.tB<.05){NB++;continue;}h*=max(.5,.92*pow(2e-3/dg.tB,1./(NB+1)));continue;}
   if(dg.eA>4*tol&&D<DX&&dg.eA>.05*err(P.E)){D++;continue;}
   if(dg.ex>EXM&&DL<DLX&&DL<D){DL++;continue;}
   bon=true;break;}if(!bon){cause=5;return false;}
 Q.mb=MB_;Q.mp=MP_;Q.E=F;Q.er=err(F);largeur(F,Q.w);Q.D=(dg.eA*8<max(4*tol,.05*err(P.E))&&D>1)?D-1:D;Q.DL=(dg.ex<1+(EXM-1)/5&&DL>0)?DL-1:DL;Q.dg=dg;Q.h=C.h*min(12.,.95*pow(tol/max(dg.tA,1e-300),1./(N+1)))*pow(8.,-C.k);Q.G=guide(F);cause=0;return true;}
static long NRET=0;
// rend l'indice du noeud, -1 (echec) ou -2 (il faut couper plus tot : croissance GN au lieu de celle prevue)
static int resout(const Etat&E0,double h0,int D0,int DL0,int prof,int nb,double&GN){int me=ARB.size();ARB.push_back(Noeud());vector<Pt> L(1);vector<Cert> K(1);L[0].E=E0;L[0].h=h0;L[0].D=D0;L[0].DL=DL0;L[0].er=err(E0);largeur(E0,L[0].w);L[0].G=guide(E0);if(nb>0&&L[0].er*L[0].G>EMAX){GN=L[0].G;NRET++;return -2;}int cause=0,fin=0;for(;;){if(chrono_()>TLIM)return -1;if((int)L.size()+nb>NMAX){cause=9;break;}if(L.size()>1||nb>0){{int k_=evTM(L.back().E);if(k_>=0){fin=1;ARB[me].dir=k_;break;}}}Pt Q;Cert C;if(!avance(L.back(),Q,C,cause))break;if(Q.er>ERM){cause=7;break;}if(Q.lar()>WX){cause=8;break;}L.push_back(Q);K.push_back(C);if(TRACE>1)printf("%*s%zu h %.3g N%d/%d D%d/%d larg %.1e %.1e err %.1e G %.1e tA %.1e eA %.1e ex %.3f tB %.1e\n",12-prof,"",nb+L.size()-1,C.h,C.N,C.NB,C.D,C.DL,Q.w[0],Q.w[1],Q.er,Q.G,Q.dg.tA,Q.dg.eA,Q.dg.ex,Q.dg.tB);}
 int k=L.size()-1;auto garde=[&](int k){ARB[me].l.clear();ARB[me].co.clear();for(int i=1;i<=k;i++){ARB[me].l.push_back(K[i]);ARB[me].co.push_back({L[i].mb,L[i].mp,.34e-6*L[i].mb+.5e-6*L[i].mp+.045*(K[i].NB+1)+.01*(K[i].N+1)});}};
 if(fin){garde(k);ARB[me].fin=fin;return me;}
 CA[cause]++;if(prof<=0){NKO++;return -1;}while(k>0&&!(L[k].er*L[k].G<=MRG*EMAX&&L[k].lar()<WX*.7))k--;
 for(;;){garde(k);ARB[me].fin=3;int dir=L[k].dirm();NCUT++;ARB[me].dir=dir;if(TRACE)printf("%*scoupe %d au pas %d+%d (larg %.1e %.1e err %.1e G %.1e) ; arret pas %d+%zu cause %d (larg %.1e %.1e err %.1e G %.1e)\n",80-prof,"",dir,nb,k,L[k].w[0],L[k].w[1],L[k].er,L[k].G,nb,L.size()-1,cause,L.back().w[0],L.back().w[1],L.back().er,L.back().G);
  int ret=0;double gn=0;for(int s=0;s<2;s++){int r=resout(moitie(L[k].E,dir,s?1:-1),L[k].h*1.3,L[k].D,L[k].DL,prof-1,nb+k,gn);if(r==-1)return -1;if(r==-2){ret=1;break;}(s?ARB[me].d:ARB[me].g)=r;}
  if(!ret)return me;int k2=k-1;double g0=L[k].G;while(k2>=0&&L[k2].er*L[k2].G/g0*gn>MRG*EMAX)k2--;if(k2<0){if(nb==0&&k>0){k=0;continue;}GN=L[0].G/g0*gn;return -2;}k=k2;}}
static void compte(int i,double*t){const Noeud&n=ARB[i];t[0]+=n.l.size();for(auto&c:n.co)for(int q=0;q<3;q++)t[1+q]+=c[q];if(n.fin==1)t[4]++;else if(n.fin==2)t[5]++;else{t[6]++;compte(n.g,t);compte(n.d,t);}}
// ---------- depart ----------
static TM inverse(const TM&x,int D){TM y=cst(1/x.c[0]),two=cst(2);TM xx=x;xx.e=0;for(int i=0;i<4;i++){y=mul(y,add(two,mul(xx,y,D),-1),D);y.e=0;}TM r=add(cst(1),mul(x,y,D),-1);double q=r.maj();if(!(q<.5)){y.e=1e300;return y;}y.e=y.s*q/(1-q);return y;}
static bool depart(double v0,double v1,double t0,double t1,Etat&E){int D=10;TM v=lin((v0+v1)/2,(v1-v0)/2,0),t=lin((t0+t1)/2,0,(t1-t0)/2),un=cst(1);E.E=mul(v,v,D);E.w=mul(t,t,D);E.Pi=add(add(inverse(add(un,E.w),D),mul(E.E,inverse(add(un,mul(E.E,E.w,D)),D),D)),mul(E.E,inverse(add(un,E.E),D),D));if(!(E.Pi.e<1e-3))return false;for(int k=0;k<3;k++){E.P[2*k]=cst(1);E.P[2*k+1]=cst(0);E.n[k]=0;E.s[k]=1;}for(int i=0;i<6;i++){E.rho[i]=0;for(int j=0;j<6;j++)E.B[i][j]=i==j;}E.V=v;E.T=t;return true;}
static void regl(){auto ev=[](const char*n,double d){return getenv(n)?atof(getenv(n)):d;};EMAX=ev("EMAX",EMAX);THE=ev("THE",THE);TRACE=(int)ev("TR",0);TLIM=ev("TLIM",1e9);WX=ev("WX",WX);NGUI=(int)ev("NG",NGUI);RHOB=ev("RHOB",RHOB);ZB=ev("ZB",ZB);ZAB=ev("ZAB",ZAB);EXM=ev("EXM",EXM);ERM=ev("ERM",ERM);EB=ev("EB",EB);ULP=ldexp(1.,-(int)ev("PB",56));MRG=ev("MRG",MRG);DLX=(int)ev("DLX",DLX);DX=min((int)ev("DX",DX),DM);CE1=ev("CE1",CE1);CE2=ev("CE2",CE2);}
static void bilan(int r){double t[7]={0};if(r>=0)compte(r,t);printf("pas %.0f (essais %ld retours %ld) acquis %.0f bloc %.0f coupes %.0f ; causes",t[0],NESS,NRET,t[4],t[5],t[6]);for(long x:CA)printf(" %ld",x);printf(" ; base %.1fM plein %.1fM ; Coq %.1f s ; %.1f s\n",t[1]/1e6,t[2]/1e6,t[3],chrono_());}
