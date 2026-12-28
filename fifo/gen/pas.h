#pragma once
#include <cstring>
#include "tm.h"
typedef array<double,6> E6;
// ---------- calcul ordinaire (guide) ----------
static const int NO=22;
struct Tay{double c[6][NO+1];};
struct Par{double E,w,Pi;};
static void tay(const E6&z,const Par&q,Tay&T){static thread_local double S[NVB+NP_base][NO+1];double X[9]={z[0],z[1],z[2],z[3],z[4],z[5],q.E,q.w,q.Pi};const int nv=NVB,np=NP_base;for(int i=0;i<nv;i++){memset(S[nv-1-i],0,sizeof S[0]);S[nv-1-i][0]=X[i];}
 for(int n=0;n<=NO;n++){for(int k=0;k<np;k++){int L=nv+k;const int*o=OP_base[k];if(o[0]==3)S[L][n]=S[L-1-o[2]][n]*o[1];else if(o[0]==0)S[L][n]=S[L-1-o[1]][n]+S[L-1-o[2]][n];else if(o[0]==1)S[L][n]=S[L-1-o[1]][n]-S[L-1-o[2]][n];else{double s=0;const double*x=S[L-1-o[1]],*y=S[L-1-o[2]];for(int i=0;i<=n;i++)s+=x[i]*y[n-i];S[L][n]=s;}}
  if(n<NO)for(int i=0;i<6;i++)S[nv-1-i][n+1]=S[nv+np-1-OU_base[i]][n]/(n+1);}
 for(int i=0;i<6;i++)for(int n=0;n<=NO;n++)T.c[i][n]=S[nv-1-i][n];}
static double pasde(const Tay&T,double tol=1e-14){double h=1e300;double A=0,B=1.5;for(int k=0;k<3;k++){A=max(A,fabs(T.c[2*k][0]));B=max(B,fabs(T.c[2*k+1][0]));}for(int n=NO-1;n<=NO;n++){double m=0;for(int i=0;i<6;i++)m=max(m,fabs(T.c[i][n])/(i%2?B:A));if(m>0)h=min(h,pow(tol/m,1./n));}return h;}
static double ev(const double*c,double h){double x=c[NO];for(int n=NO-1;n>=0;n--)x=x*h+c[n];return x;}
static E6 av(const Tay&T,double h){E6 r;for(int i=0;i<6;i++)r[i]=ev(T.c[i],h);return r;}
static void zeros(const Tay&T,double h,vector<pair<double,int>>&Z){const int M=16;for(int k=0;k<3;k++){const double*c=T.c[2*k];double p=c[0];for(int j=1;j<=M;j++){double q=ev(c,h*j/M);if((p>0)!=(q>0)){double lo=h*(j-1)/M,hi=h*j/M;for(int it=0;it<40;it++){double m=(lo+hi)/2;if((ev(c,m)>0)==(p>0))lo=m;else hi=m;}Z.push_back({(lo+hi)/2,k});}p=q;}}sort(Z.begin(),Z.end());}
// ---------- decision ----------
static int MODE=0; // 0 : aaba->c ; 1 : tube (chaque lettre une fois)
static int RG=getenv("RG")?atoi(getenv("RG")):0;
static char DEC_[4]="";static bool DEI=false;
// regle d'arret : A1 (l'etoile r passe la premiere), A2 (r deux fois, les autres au plus une), B1 (r absente, les autres une fois), B2 (r une fois, les autres deux), C (r absente, trois passages), T3 (chacune une fois), S (entree dans le bloc sans aucun passage)
static bool dec(const int*c){if(!DEI){DEI=true;const char*e=getenv("DEC");if(e){strncpy(DEC_,e,3);DEC_[3]=0;}else{fprintf(stderr,"DEC ?\n");exit(2);}}char t=DEC_[0],u=DEC_[1];if(t=='S')return false;if(t=='T')return c[0]==1&&c[1]==1&&c[2]==1;int r=(t=='C'?u:DEC_[2])-'0',p=(r+1)%3,q=(r+2)%3;
 if(t=='A')return u=='1'?c[r]==1&&!c[p]&&!c[q]:c[r]==2&&c[p]<=1&&c[q]<=1;if(t=='B')return u=='1'?!c[r]&&c[p]==1&&c[q]==1:c[r]==1&&c[p]==2&&c[q]==2;return !c[r]&&c[p]+c[q]>=3;}
// ---------- bloc autour du point de Lagrange ----------
static const double BE=-4/sqrt(3.),LP=8*(sqrt(3.)+sqrt(39.)),LM=8*(sqrt(3.)-sqrt(39.)),op_=(LP+36*BE)/24,om_=(LM+36*BE)/24;
static double RHOB=.2,ZB=.05,ZAB=.007,EB=5e-3; // |y_k|<=RHOB, |zt_3|<=ZB, |zt_1-zt_2|<=ZAB, e<=EB ; zt : z redresse
static const double NFA=.064,NFB=-.975,NFC=2.013,NFD=-.145;
// ---------- etat ----------
struct Etat{TM P[6];TM E,w,Pi,V,T;double B[6][6];double rho[6];int n[3],s[3];int k2=0;};
struct Cert{vector<int> d1,d2;double h;double el1=0,el2=0;int N,NB,D,DL,D2;TM s;double Q[6][6];int k;};
struct Diag{double tA=0,tB=0,eA=0,ex=0;};
static void metr(const Etat&E,double&A,double&B){A=0;B=1.5;for(int k=0;k<3;k++){A=max(A,fabs(E.P[2*k].c[0]));B=max(B,fabs(E.P[2*k+1].c[0]));}}
static double err(const Etat&E){double A,B;metr(E,A,B);double m=0;for(int i=0;i<6;i++){double x=0;for(int j=0;j<6;j++)x+=fabs(E.B[i][j])*E.rho[j];m=max(m,x/(i%2?B:A));}return m;}
static void largeur(const Etat&E,double*w){double A,B;metr(E,A,B);E6 z;for(int q=0;q<6;q++)z[q]=E.P[q].c0();Tay T;tay(z,{E.E.c0(),E.w.c0(),E.Pi.c0()},T);double f[6],n2=0;for(int q=0;q<6;q++){f[q]=T.c[q][1]/(q%2?B:A);n2+=f[q]*f[q];}
 for(int dir=0;dir<NV;dir++){double g[6],s=0,hi=0;for(int q=0;q<6;q++){const TM&p=E.P[q];g[q]=(p.d>=1?p.c[1+dir]:0)/(q%2?B:A);s+=g[q]*f[q];double so=0;for(int i=NCO[2];i<nco(p.d);i++)so+=fabs(p.c[i])*EX[i][dir]/DEG[i];hi=max(hi,so/(q%2?B:A));}double m=0;for(int q=0;q<6;q++)m=max(m,fabs(g[q]-s/n2*f[q]));w[dir]=2*(m+hi);}}
// horloge : f.(x(s)-x0)=0
static int DE=3;static double VMAX=.1;
static TM horloge(const Seq&S,int N,double s0,int D){vector<TM> c[6];for(int q=0;q<6;q++)for(int n=0;n<=N;n++){TM t=tronq(S[NVB-1-q][n],min(D,DE));t.e=0;c[q].push_back(t);}double A=1e-300,B=1.5;for(int k=0;k<3;k++){A=max(A,fabs(c[2*k][0].c0()));B=max(B,fabs(c[2*k+1][0].c0()));}double f[6],ff=0;for(int q=0;q<6;q++){double d=0;for(int n=N;n>=1;n--)d=d*s0+n*c[q][n].c0();double W=q%2?B:A;f[q]=d/(W*W);ff+=d*d/(W*W);}
 int de=min(D,DE);TM s;s.d=max(0,de);for(int i=0;i<nco(s.d);i++)s.c[i]=0;s.c[0]=s0;s.fin();if(de<=0)return s;for(int it=0;it<4;it++){TM g;for(int q=0;q<6;q++)g=add(g,horS(c[q],0,N,s,de),f[q]);for(int i=1;i<nco(min(g.d,de));i++)s.c[i]-=g.c[i]/ff;s.e=0;s.fin();}return s;}
static const int MS=8;
struct Bo{double m,e;};static Bo bmul(Bo a,Bo b){return {a.m*b.m,fabs(a.m)*b.e+fabs(b.m)*a.e+2*a.e*b.e+2*ULP};}// le terme croise compte deux fois, comme dans Num.v
static void plage(const vector<TM>&s,double w,int N,double a,double b,Bo&f,Bo&d){Bo S={(a+b)/2,(b-a)/2+ULP};f={0,0};d={0,0};for(int n=N;n>=0;n--){double c=s[n].c0(),r=s[n].maj()-fabs(c);f=bmul(f,S);f.m+=c;f.e+=r;if(n>=1){d=bmul(d,S);d.m+=n*c;d.e+=n*r;}}f.e+=w;d.e+=w/(1-b)+ULP;}
static const double MG=getenv("MG")?atof(getenv("MG")):1.015;// marge : les erreurs calculees par Coq sont un peu plus grandes
static int CAUSE=0;static double MB_=0,MP_=0;
// un pas ; Q orthonormal approche (choisi si nul)
static bool pas(const Etat&E0,Etat&F,Cert&C,Diag*Dg=nullptr){Etat E=E0;Seq S;vector<double> w;vector<TM> X(NVB);for(int i=0;i<6;i++)X[i]=E.P[i];X[6]=tronq(E.E,C.D);X[7]=tronq(E.w,C.D);X[8]=tronq(E.Pi,C.D);CAUSE=1;bool okm;if(C.el1>0){C.d1.assign(C.N+1,C.D);vector<int> be(C.N+1,0);okm=moteur(NVB,NP_base,OP_base,OU_base,C.N,C.h,X,C.d1,S,w,&be,C.el1);if(!okm)return false;for(int n=C.N-1;n>=0;n--)be[n]=max(be[n],be[n+1]);C.d1=be;}else C.d1.assign(C.N+1,C.D);MULC=&MB_;okm=moteur(NVB,NP_base,OP_base,OU_base,C.N,C.h,X,C.d1,S,w);MULC=&MUL1;if(!okm)return false;
 TM s=horloge(S,C.N,.85,C.D);double var=s.s-fabs(s.c[0]);double s0=.97-min(var,VMAX);s=horloge(S,C.N,s0,C.D);var=s.s-fabs(s.c[0]);if(var>VMAX){for(int i=1;i<nco(s.d);i++)s.c[i]*=VMAX/var;}for(int i=0;i<nco(s.d);i++)s.c[i]=ldexp(round(ldexp(s.c[i],24)),-24);while(s.d>0){double z=0;for(int j=NCO[s.d];j<NCO[s.d+1];j++)z+=fabs(s.c[j]);if(z>1e-5)break;s.d--;}s.e=0;s.fin();var=s.s-fabs(s.c[0]);double slo=s.c[0]-var,shi=s.c[0]+var;CAUSE=2;if(!(slo>.01&&shi<.985))return false;C.s=s;
 TM A[6];for(int i=0;i<6;i++)A[i]=horS(S[NVB-1-i],w[i],C.N,s,C.D);
 vector<TM> Y(NVP);for(int i=0;i<9;i++){Y[i]=tronq(X[i],C.DL);if(i<6){double r=0;for(int j=0;j<6;j++)r+=fabs(E.B[i][j])*E.rho[j];Y[i].e+=r;}}for(int j=0;j<6;j++)for(int i=0;i<6;i++)Y[9+6*j+i]=cst(E.B[i][j]);
 Seq T;vector<double> wb;CAUSE=3;if(C.el2>0){C.d2.assign(C.NB+1,C.DL);vector<int> be(C.NB+1,0);okm=moteur(NVP,NP_plein,OP_plein,OU_plein,C.NB,C.h,Y,C.d2,T,wb,&be,C.el2);if(!okm)return false;for(int n=C.NB-1;n>=0;n--)be[n]=max(be[n],be[n+1]);C.d2=be;}else C.d2.assign(C.NB+1,C.DL);MULC=&MP_;okm=moteur(NVP,NP_plein,OP_plein,OU_plein,C.NB,C.h,Y,C.d2,T,wb);MULC=&MUL1;if(!okm)return false;
 CAUSE=4;{double pas_=slo/MS;for(int k=0;k<3;k++){Bo f[MS+1],d[MS+1];for(int j=0;j<=MS;j++){double a=j*pas_,b=j<MS-1?(j+1)*pas_:j==MS-1?slo:shi;if(j==MS)a=slo;plage(T[NVP-1-2*k],wb[2*k],C.NB,a,b,f[j],d[j]);}
  // Coq calcule des erreurs un peu differentes : le comptage doit donner le meme resultat avec trois marges
  int rn[3],rs[3];for(int v=0;v<3;v++){double mg=v==0?1.:v==1?MG:2-MG;int n=E.n[k],s_=E.s[k];for(int j=0;j<=MS;j++){int sg=f[j].m>mg*f[j].e?1:f[j].m<-mg*f[j].e?-1:0;if(sg){if(sg!=s_){n++;s_=sg;}}else{int ds=d[j].m>MG*d[j].e?1:d[j].m<-MG*d[j].e?-1:0;if(ds!=-s_)return false;}}rn[v]=n;rs[v]=s_;}
  if(rn[1]!=rn[0]||rn[2]!=rn[0]||rs[1]!=rs[0]||rs[2]!=rs[0])return false;E.n[k]=rn[0];E.s[k]=rs[0];}}
 TM M[6][6];double e[6];for(int i=0;i<6;i++)e[i]=A[i].e;TM sl=tronq(s,C.DL);for(int j=0;j<6;j++)for(int i=0;i<6;i++){M[i][j]=horS(T[NVP-1-(9+6*j+i)],wb[9+6*j+i],C.NB,sl,C.DL);e[i]+=M[i][j].e*E.rho[j];M[i][j].e=0;}
 // troncature pour le pas suivant
 for(int i=0;i<6;i++){A[i].e=0;TM t=tronq(A[i],C.D2);e[i]+=t.e;t.e=0;A[i]=t;}
 double A_,B_;metr(E,A_,B_);if(Dg){for(int i=0;i<6;i++){Dg->tA=max(Dg->tA,w[i]/(i%2?B_:A_));Dg->eA=max(Dg->eA,e[i]/(i%2?B_:A_));}for(double x:wb)Dg->tB=max(Dg->tB,x);}
 // repere : orthogonalisation des colonnes du centre, metrique A,B
 double W[6];for(int i=0;i<6;i++)W[i]=i%2?1/B_:1/A_;int o[6];double tt[6];for(int j=0;j<6;j++){o[j]=j;tt[j]=0;for(int i=0;i<6;i++){double x=M[i][j].c0()*E.rho[j];tt[j]+=x*x;}}stable_sort(o,o+6,[&](int a,int b){return tt[a]>tt[b];});double Q[6][6];for(int a=0;a<6;a++){double v[6];for(int i=0;i<6;i++)v[i]=M[i][o[a]].c0();for(int r=0;r<2;r++)for(int b=0;b<a;b++){double z=0;for(int i=0;i<6;i++)z+=v[i]*Q[i][b];for(int i=0;i<6;i++)v[i]-=z*Q[i][b];}double n=0;for(int i=0;i<6;i++)n+=v[i]*v[i];n=sqrt(n);CAUSE=5;if(!(n>1e-200))return false;for(int i=0;i<6;i++)Q[i][a]=v[i]/n;}
 for(int i=0;i<6;i++)for(int a=0;a<6;a++){C.Q[i][a]=Q[i][a];}
 double rho[6],mx=0,cen=0,mr=0;for(int a=0;a<6;a++){double r=0,rc=0;for(int j=0;j<6;j++){TM t;for(int k=0;k<6;k++)t=add(t,M[k][j],Q[k][a]);r+=t.s*E.rho[j];rc+=fabs(t.c0())*E.rho[j];}for(int k=0;k<6;k++)r+=fabs(Q[k][a])*e[k];rho[a]=r;mx=max(mx,r);cen=max(cen,rc);}for(int a=0;a<6;a++)rho[a]+=mx*ldexp(1.,-40)+4*ULP;if(Dg)Dg->ex=cen>0?mx/cen:1;
 F=E;for(int i=0;i<6;i++){F.P[i]=A[i];F.rho[i]=rho[i];for(int a=0;a<6;a++)F.B[i][a]=Q[i][a];}
 // echelle : puissance de 2
 double am=0;for(int k=0;k<3;k++)am=max(am,fabs(F.P[2*k].c0()));C.k=0;while(am<.5&&C.k<6){am*=2;C.k++;}if(C.k){double f=ldexp(1.,C.k);for(int k=0;k<3;k++){F.P[2*k]=sca(F.P[2*k],f);for(int a=0;a<6;a++)F.B[2*k][a]*=f;}F.Pi=sca(F.Pi,1/(f*f));F.Pi.e+=ULP*nco(max(0,F.Pi.d));F.k2+=C.k;}
 return true;}
// fin de pas : signes certains ?
static bool regle(const Etat&E,int*c){for(int k=0;k<3;k++){double r=0;for(int j=0;j<6;j++)r+=fabs(E.B[2*k][j])*E.rho[j];double sp=MG*(E.P[2*k].s-fabs(E.P[2*k].c0())+r),lo=E.P[2*k].c0()-sp,hi=E.P[2*k].c0()+sp;int sg=lo>0?1:hi<0?-1:0;if(!sg)return false;c[k]=E.n[k]+(sg!=E.s[k]);}return true;}
static bool acquis(const Etat&E){int c[3];return regle(E,c)&&dec(c);}
