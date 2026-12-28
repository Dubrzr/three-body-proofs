// Copie exacte, en C++, du calcul de Coq (Num, Gen3, Gen4, Pas2, Pas3, Fin3) : memes entiers, memes arrondis.
#include <gmpxx.h>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <array>
#include <functional>
typedef mpz_class Z; typedef std::vector<Z> VZ; typedef std::vector<VZ> MZ;
struct Op{int k,i,j;};
#include "prog.h"
static int P=200,S=176; static Z Un;
static void prec(int p){P=p;S=p-24;Un=1;Un<<=P;}
static inline Z sr(const Z&a,int n){Z r;mpz_fdiv_q_2exp(r.get_mpz_t(),a.get_mpz_t(),n);return r;}
static inline Z sl(const Z&a,int n){Z r;mpz_mul_2exp(r.get_mpz_t(),a.get_mpz_t(),n);return r;}
static inline Z fd(const Z&a,const Z&b){Z r;mpz_fdiv_q(r.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return r;}
struct bo{Z m,e,a;}; typedef std::vector<bo> VB; typedef std::vector<VB> MB;
static inline bo mk(const Z&m,const Z&e){bo r;r.m=m;r.e=e;r.a=sr(abs(m)+e,S)+1;return r;}
static inline bo finir(const Z&M,const Z&E){return mk(sr(M,P),sr(E,24)+2);}
static const bo b0={0,0,0};
static inline void acc(Z&M,Z&E,const bo&x,const bo&y){mpz_addmul(M.get_mpz_t(),x.m.get_mpz_t(),y.m.get_mpz_t());mpz_addmul(E.get_mpz_t(),x.a.get_mpz_t(),y.e.get_mpz_t());mpz_addmul(E.get_mpz_t(),x.e.get_mpz_t(),y.a.get_mpz_t());}
static bo dot(const VB&A,const VB&B){Z M=0,E=0;size_t n=std::min(A.size(),B.size());for(size_t i=0;i<n;i++)acc(M,E,A[i],B[i]);return finir(M,E);}
static bo mul(const bo&x,const bo&y){Z M=0,E=0;acc(M,E,x,y);return finir(M,E);}
static bo plus(const bo&x,const bo&y){return mk(x.m+y.m,x.e+y.e);}
static bo moins(const bo&x,const bo&y){return mk(x.m-y.m,x.e+y.e);}
static bo opp(const bo&x){bo r=x;r.m=-r.m;return r;}
static bo lin(const Z&a,int b1,const Z&c,const bo&x,const Z&k){Z d=sl(k,b1);return mk(fd(a*(c*x.m),d),fd(a*(abs(c)*x.e),d)+2);}
static bo fab(long c,const bo&x){return mk(Z(c)*x.m,Z(labs(c))*x.e);}
static bo elarg(const bo&x,const Z&r){return mk(x.m,x.e+r);}
static Z nor(const bo&x){return abs(x.m)+x.e;}
static bo ex(const Z&m){return mk(m,0);}
static Z umu(const Z&a,const Z&b){return sr(a*b,P)+1;}
#define mulu umu
static bool runb(const Op*p,int np,const int*outs,int no,int N,int K,const Z&a,int b,const VB&X,VB&R){
 int nx=X.size();int T=nx+np;std::vector<VB> C(T);/* C[k] : coefficients de la case k (0..nx-1 : V dans l'ordre inverse de l'indice) */
 // indice i depuis la tete au moment ou l'environnement a L cases : case numero ... ; V : tete = V[0]
 // on range V[i] en C[i], la case du programme numero q en C[nx+q] ; a l'instruction q, l'indice i<q designe la case q-1-i, sinon V[i-q]
 auto id=[&](int q,int i){return i<q?nx+q-1-i:i-q;};
 for(int i=0;i<nx;i++){C[i].reserve(N+2);C[i].push_back(X[i]);}for(int q=0;q<np;q++)C[nx+q].reserve(N+2);
 Z M,E;
 for(int n=0;n<=N;n++){
  for(int q=0;q<np;q++){const Op&o=p[q];int i=id(q,o.i),j=id(q,o.j);VB&D=C[nx+q];
   switch(o.k){case 0:D.push_back(plus(C[i][n],C[j][n]));break;case 1:D.push_back(moins(C[i][n],C[j][n]));break;case 3:{int jj=id(q,o.j);D.push_back(fab(o.i,C[jj][n]));}break;
    case 2:{M=0;E=0;const bo*u=C[i].data(),*v=C[j].data();for(int k=0;k<=n;k++)acc(M,E,v[n-k],u[k]);D.push_back(finir(M,E));}}}
  if(n<N)for(int i=0;i<no&&i<nx;i++){int c=id(np,outs[i]);C[i].push_back(lin(a,b,1,C[c][n],Z(n+1)));}
 }
 // queues
 std::vector<VZ> nf(T);VZ nh(T);for(int c=0;c<T;c++){nf[c].resize(N+1);nh[c]=0;for(int k=0;k<=N;k++){nf[c][k]=nor(C[c][k]);nh[c]+=nf[c][k];}}
 VZ Q(np);for(int q=0;q<np;q++)if(p[q].k==2){int i=id(q,p[q].i),j=id(q,p[q].j);Z s=0,t=0;for(int k=1;k<=N;k++){s+=nf[j][N-k+1];t+=umu(nf[i][k],s);}Q[q]=t;}
 VZ la(no);for(int i=0;i<no;i++)la[i]=nor(C[id(np,outs[i])][N]);Z den=sl(Z(N+1),b);
 auto G=[&](const VZ&w){VZ W(T);for(int i=0;i<nx;i++)W[i]=w[i];for(int q=0;q<np;q++){const Op&o=p[q];int i=id(q,o.i),j=id(q,o.j);if(o.k<2)W[nx+q]=W[i]+W[j];else if(o.k==3)W[nx+q]=Z(labs(o.i))*W[j];else W[nx+q]=Q[q]+(umu(W[i],nh[j]+W[j])+umu(nh[i],W[j]));}
  VZ g(no);for(int i=0;i<no;i++)g[i]=fd((la[i]+W[id(np,outs[i])])*a,den)+1;return g;};
 VZ w(nx,Z(0));w=G(w);for(auto&x:w)x=x+x;bool ok=false;for(int k=K;;k--){VZ g=G(w);bool t=g.size()==w.size();for(size_t i=0;t&&i<w.size();i++)if(g[i]>w[i])t=false;if(t){ok=true;break;}if(k==0)break;for(auto&x:g)x=x+x;w=g;}
 if(!ok)return false;R.resize(no);
 for(int i=0;i<no;i++){bo r=b0;for(int k=N;k>=0;k--)r=mk(sr(r.m*31,5)+C[i][k].m,sr(r.e*31,5)+2+C[i][k].e);R[i]=mk(r.m,r.e+w[i]);}
 return true;}
static bool divb(const bo&a,const bo&b,bo&r){Z lo=b.m-b.e;if(lo<=0)return false;Z c=fd(sl(a.m,P),b.m);bo t=moins(a,mul(ex(c),b));r=mk(c,fd(sl(abs(t.m)+t.e,P),lo)+1);return true;}
static bool racb(const bo&a,bo&r){Z c;if(a.m<=0)return false;c=sqrt(sl(a.m,P));if(c<=0)return false;bo t=moins(a,mul(ex(c),ex(c)));r=mk(c,fd(sl(abs(t.m)+t.e,P),c)+1);return true;}
static bool invr(const bo&x,const bo&y,bo&r){bo t;if(!racb(plus(mul(x,x),mul(y,y)),t))return false;return divb(ex(Un),t,r);}
static bool complet(const VB&s,VB&X){bo g3,g2,g1;if(!invr(s[0],s[1],g3)||!invr(s[2],s[3],g2)||!invr(plus(s[0],s[2]),plus(s[1],s[3]),g1))return false;X=s;X.push_back(g3);X.push_back(g2);X.push_back(g1);return true;}
static bool pente(const bo&g,const bo&x,const bo&y,bo&a,bo&b){bo g2=mul(g,g),k;if(!divb(mul(g2,g2),plus(g,g),k))return false;a=opp(mul(k,plus(x,x)));b=opp(mul(k,plus(y,y)));return true;}
static bool bases(const VB&s,const bo*g,VB&D){bo a3,b3,a2,b2,a1,b1;if(!pente(g[0],s[0],s[1],a3,b3)||!pente(g[1],s[2],s[3],a2,b2)||!pente(g[2],plus(s[0],s[2]),plus(s[1],s[3]),a1,b1))return false;
 D.clear();auto e8=[&](int j,const bo&u,const bo&v,const bo&w){for(int i=0;i<8;i++)D.push_back(i==j?ex(Un):b0);D.push_back(u);D.push_back(v);D.push_back(w);};
 e8(0,a3,b0,a1);e8(1,b3,b0,b1);e8(2,b0,a2,a1);e8(3,b0,b2,b1);for(int j=4;j<8;j++)e8(j,b0,b0,b0);return true;}
static MB tr(const MB&M){MB R(8,VB(M.size()));for(int j=0;j<8;j++)for(size_t i=0;i<M.size();i++)R[j][i]=M[i][j];return R;}
static MB mm(const MB&A,const MB&Bt){MB R(A.size());for(size_t i=0;i<A.size();i++)for(auto&c:Bt)R[i].push_back(dot(A[i],c));return R;}
static MB exm(const MZ&M){MB R(M.size());for(size_t i=0;i<M.size();i++)for(auto&x:M[i])R[i].push_back(ex(x));return R;}
static Z ma(const bo&x){return abs(x.m)+x.e;}
static Z norme(const MB&M){Z s=0;for(auto&l:M){Z t=0;for(auto&x:l)t+=ma(x);if(t>s)s=t;}return s;}
static MB moinsI(const MB&M){MB R=M;for(int i=0;i<8;i++)R[i][i]=moins(M[i][i],ex(Un));return R;}
static MZ mid(const MB&M){MZ R(M.size());for(size_t i=0;i<M.size();i++)for(auto&x:M[i])R[i].push_back(x.m);return R;}
struct etat{VZ c;MZ B,C;Z e,n,X,Y,z;};
static MZ invs(const MZ&B){static const int Mm[2][2]={{25,15},{15,23}},Mi[2][2]={{23,-15},{-15,25}};
 auto bl=[&](int sg,int oi,int oj,int i,int j){int a=i%2,b=j%2;i/=2;j/=2;Z t=0;for(int k=0;k<2;k++)for(int l=0;l<2;l++)t+=Z(Mi[i][k]*Mm[l][j])*B[oi+2*l+b][oj+2*k+a];return fd(sg*t,Z(350));};
 MZ R(8,VZ(8));for(int i=0;i<8;i++)for(int j=0;j<8;j++)R[i][j]=i<4?(j<4?bl(1,4,4,i,j):bl(-1,0,4,i,j-4)):(j<4?bl(-1,4,0,i-4,j):bl(1,0,0,i-4,j-4));return R;}
static MZ affine(const MZ&B,const MZ&C){MZ Ec=mid(moinsI(mm(exm(B),tr(exm(C)))));for(auto&l:Ec)for(auto&x:l)x=-x;MZ T=mid(mm(exm(C),tr(exm(Ec))));for(int i=0;i<8;i++)for(int j=0;j<8;j++)T[i][j]+=C[i][j];return T;}
static etat prepare(const VZ&c,const MZ&B,const Z&X,const Z&Y,const Z&z){etat s;s.c=c;s.B=B;s.C=affine(B,affine(B,invs(B)));s.e=norme(moinsI(mm(exm(B),tr(exm(s.C)))));s.n=norme(exm(B));s.X=X;s.Y=Y;s.z=z;return s;}
static VB boite(const etat&s){Z r=2*mulu(mulu(s.e,s.n),s.Y);VB R;for(int i=0;i<8;i++){Z a=r;for(auto&x:s.B[i])a+=mulu(abs(x),s.Y);R.push_back(mk(s.c[i],a));}return R;}
static etat finpas(const etat&s,const VB&V0,const VB&V1){MB M(8,VB(8));for(int i=0;i<8;i++)for(int j=0;j<8;j++)M[i][j]=V1[11+11*j+i];MB Bt=tr(exm(s.B));MZ B1=mid(mm(M,Bt));VB p(V0.begin(),V0.begin()+8);VZ c1;for(auto&x:p)c1.push_back(x.m);
 etat t=prepare(c1,B1,0,0,0);MB C1=exm(t.C),CM=mm(C1,tr(M));Z r=norme(moinsI(mm(CM,Bt))),k=mulu(norme(CM),s.e);Z g=0;{VB d;for(int i=0;i<8;i++)d.push_back(moins(p[i],ex(c1[i])));for(auto&l:C1){Z v=ma(dot(l,d));if(v>g)g=v;}}
 auto av=[&](const Z&Y){return Z(Y+mulu(r,Y)+mulu(k,2*mulu(s.n,Y))+g);};Z th=2*mulu(s.n,Un+s.z);t.X=av(s.X);t.Y=av(s.Y);t.z=s.z+mulu(r,Un+s.z)+mulu(k,th);return t;}
static bool bonne(const etat&s){return 2*s.e<=Un&&s.X>=0&&s.X<=s.Y&&s.z>=0;}
static bool pas2n(int N0,int N1,int K,const etat&s,const Z&a,etat&t){VB c;for(auto&x:s.c)c.push_back(ex(x));VB X0,V0,X1,D,V1;if(!complet(c,X0)||!runb(p_base,np_base,o_base,no_base,N0,K,a,48,X0,V0))return false;
 if(!complet(boite(s),X1)||!bases(X1,&X1[8],D))return false;VB Y=X1;Y.insert(Y.end(),D.begin(),D.end());if(!runb(p_plein,np_plein,o_plein,no_plein,N1,K,a,48,Y,V1))return false;t=finpas(s,V0,V1);return a>0&&bonne(t);}
static Z rD(const etat&s){return 4*mulu(s.e,s.n)+mulu(s.n,s.z);}
struct dirv{VB w1;Z n1;VB w2;Z n2;VB w3;Z n3;};
static bo half(long c,const bo&x){return lin(1,0,c,x,2);}
static void gj(const bo&g,const bo&a0,const bo&b0_,const bo&a1,const bo&b1,const bo&a2,const bo&b2,const bo&a3,const bo&b3,bo&u,bo&v,bo&w){bo g2=mul(g,g);bo a=mul(g2,dot({a0,b0_},{a1,b1}));bo b=mul(g2,plus(fab(2,dot({a0,b0_},{a2,b2})),dot({a1,b1},{a1,b1})));bo c=mul(g2,dot({a0,b0_,a1,b1},{a3,b3,a2,b2}));bo aa=mul(a,a);
 u=opp(mul(g,a));v=mul(g,half(1,moins(fab(3,aa),b)));w=mul(g,half(1,moins(fab(3,mul(a,b)),plus(fab(2,c),fab(5,mul(a,aa))))));}
static void compl3(const VB&X0,const VB&X1,const VB&X2,const VB&X3,VB&A,VB&B,VB&C){A=X1;B=X2;C=X3;bo u,v,w;auto f=[&](const bo&g,const bo&a0,const bo&b0_,const bo&a1,const bo&b1,const bo&a2,const bo&b2,const bo&a3,const bo&b3){gj(g,a0,b0_,a1,b1,a2,b2,a3,b3,u,v,w);A.push_back(u);B.push_back(v);C.push_back(w);};
 f(X0[8],X0[0],X0[1],X1[0],X1[1],X2[0],X2[1],X3[0],X3[1]);f(X0[9],X0[2],X0[3],X1[2],X1[3],X2[2],X2[3],X3[2],X3[3]);
 f(X0[10],plus(X0[0],X0[2]),plus(X0[1],X0[3]),plus(X1[0],X1[2]),plus(X1[1],X1[3]),plus(X2[0],X2[2]),plus(X2[1],X2[3]),plus(X3[0],X3[2]),plus(X3[1],X3[3]));}
static VB xb(const etat&s,const VB&V,const Z&m){Z r=mulu(rD(s),m);VB R;for(auto&l:exm(s.B))R.push_back(elarg(dot(l,V),r));return R;}
static Z maxv(const VB&l){Z a=0;for(auto&x:l){Z v=ma(x);if(v>a)a=v;}return a;}
static VB cat(std::initializer_list<const VB*> L){VB R;for(auto p:L)R.insert(R.end(),p->begin(),p->end());return R;}
static bool pas3(int N,int K,const etat&s,const Z&a,const etat&t,const VB&X0,const dirv&D,dirv&R,int N2=0){MB C=exm(t.C);VB X1=xb(s,D.w1,D.n1),X2=xb(s,D.w2,D.n2),z8(8,b0);VB A1,A2,A3,B1,B2,B3;compl3(X0,X1,z8,z8,A1,A2,A3);compl3(X0,X1,X2,z8,B1,B2,B3);VB VA,VBB;
 if(!runb(p_j2,np_j2,o_j2,no_j2,N2?N2:N,K,a,48,cat({&X0,&A1,&A2}),VA)||!runb(p_j3,np_j3,o_j3,no_j3,N,K,a,48,cat({&X0,&B1,&B2,&B3}),VBB))return false;VB q,r,va(VA.begin()+22,VA.begin()+30),vb(VBB.begin()+33,VBB.begin()+41);for(auto&l:C){q.push_back(dot(l,va));r.push_back(dot(l,vb));}
 if(s.z>Un)return false;R=D;for(int i=0;i<8;i++){R.w2[i]=plus(D.w2[i],q[i]);R.w3[i]=plus(D.w3[i],r[i]);}R.n2=D.n2+maxv(q);R.n3=D.n3+maxv(r);return true;}
// arrivee
struct bj{bo c[4];};
static bj adb(const bj&a,const bj&b){bj r;for(int i=0;i<4;i++)r.c[i]=plus(a.c[i],b.c[i]);return r;}
static bj sub(const bj&a,const bj&b){bj r;for(int i=0;i<4;i++)r.c[i]=moins(a.c[i],b.c[i]);return r;}
static bj mub(const bj&a,const bj&b){bj r;for(int k=0;k<4;k++){Z M=0,E=0;for(int i=0;i<=k;i++)acc(M,E,a.c[i],b.c[k-i]);r.c[k]=finir(M,E);}return r;}
static bj fb3(long c,const bj&a){bj r;for(int i=0;i<4;i++)r.c[i]=fab(c,a.c[i]);return r;}
static bo fr(long c,long d,const bo&x){return lin(1,0,c,x,Z(d));}
static bj frb(long c,long d,const bj&a){bj r;for(int i=0;i<4;i++)r.c[i]=fr(c,d,a.c[i]);return r;}
static bj isb(const bo&g,const bj&r){bo g2=mul(g,g),a=fr(1,2,mul(g2,r.c[1])),b=fr(1,2,mul(g2,r.c[2])),c=fr(1,2,mul(g2,r.c[3])),aa=mul(a,a);bj R;R.c[0]=g;R.c[1]=opp(mul(g,a));R.c[2]=mul(g,moins(fr(3,2,aa),b));R.c[3]=mul(g,moins(moins(fab(3,mul(a,b)),c),fr(5,2,mul(a,aa))));return R;}
static bool isq(const bj&r,bj&R){if(r.c[0].m-r.c[0].e<=0)return false;bo h,g;if(!racb(r.c[0],h)||!divb(ex(Un),h,g))return false;R=isb(g,r);return true;}
static bool fin3(int N,int K,const etat&s,const dirv&D,VB&F){if(s.z>Un)return false;VB X0,A,B,C;if(!complet(boite(s),X0))return false;compl3(X0,xb(s,D.w1,D.n1),xb(s,D.w2,D.n2),xb(s,D.w3,D.n3),A,B,C);std::vector<bj> x(11);for(int i=0;i<11;i++){x[i].c[0]=X0[i];x[i].c[1]=A[i];x[i].c[2]=B[i];x[i].c[3]=C[i];}
 std::vector<bj> e(x.rbegin(),x.rend());/* environnement : tete en fin */for(int q=0;q<np_base;q++){const Op&o=p_base[q];int L=e.size();if(o.k==0)e.push_back(adb(e[L-1-o.i],e[L-1-o.j]));else if(o.k==1)e.push_back(sub(e[L-1-o.i],e[L-1-o.j]));else if(o.k==2)e.push_back(mub(e[L-1-o.i],e[L-1-o.j]));else e.push_back(fb3(o.i,e[L-1-o.j]));}
 auto E=[&](int i){return e[e.size()-1-i];};bj a1=adb(adb(mub(x[6],x[6]),mub(x[7],x[7])),adb(mub(x[2],E(o_base[6])),mub(x[3],E(o_base[7]))));bj a0=frb(32,31,adb(mub(x[2],x[6]),mub(x[3],x[7])));bj h;if(!isq(a1,h))return false;bj k=mub(h,h);
 VB W;for(int c=0;c<4;c++){for(int i=0;i<11;i++)W.push_back(x[i].c[c]);W.push_back(k.c[c]);W.push_back(a0.c[c]);}VB Q;Z aT=1;aT<<=48;if(!runb(p_jf,np_jf,o_jf,no_jf,N,K,aT,48,W,Q))return false;
 auto y=[&](int i){bj r;for(int c=0;c<4;c++)r.c[c]=Q[13*c+i];return r;};bj q2=mub(y(9),y(9)),g;if(!isq(mub(adb(mub(y(2),y(2)),mub(y(3),y(3))),y(9)),g))return false;
 auto pr=[&](int a,int b,int c,int d){return adb(mub(y(a),y(b)),mub(y(c),y(d)));};auto di=[&](int a,int b,int c,int d){return sub(mub(y(a),y(b)),mub(y(c),y(d)));};
 bj f[4]={fb3(-1,mub(pr(0,2,1,3),q2)),fb3(-1,mub(di(1,2,0,3),q2)),fb3(-1,mub(pr(4,2,5,3),g)),fb3(-1,mub(di(5,2,4,3),g))};F.clear();for(int c=1;c<4;c++)for(int i=0;i<4;i++)F.push_back(f[i].c[c]);return true;}
static dirv ini(const etat&s,const VZ&E){VB p=boite(s);auto e=[&](int i){return ex(E[i]);};bo c=plus(fab(15,p[0]),fab(23,p[2]));VB X1={e(0),e(1),b0,b0,mul(c,e(2)),mul(c,e(3)),b0,moins(mul(fab(25,p[1]),e(2)),mul(plus(fab(25,p[0]),fab(15,p[2])),e(3)))};
 VB X2={b0,b0,b0,b0,fab(15,mul(e(0),e(2))),fab(15,mul(e(0),e(3))),b0,fab(25,moins(mul(e(1),e(2)),mul(e(0),e(3))))};dirv D;for(auto&l:exm(s.C)){D.w1.push_back(dot(l,X1));D.w2.push_back(dot(l,X2));}D.n1=maxv(D.w1);D.n2=maxv(D.w2);D.w3=VB(8,b0);D.n3=0;return D;}
static const long M0[4][4]={{-790632625,-1203861676,0,0},{-2684885344,-13015282868,0,0},{0,0,32968477636,65988138423},{0,0,12542476659,25798886261}};
static const int dirs[20][4]={{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1},{1,1,0,0},{1,0,1,0},{1,0,0,1},{0,1,1,0},{0,1,0,1},{0,0,1,1},{1,-1,0,0},{1,0,-1,0},{1,0,0,-1},{0,1,-1,0},{0,1,0,-1},{0,0,1,-1},{1,1,1,0},{1,1,0,1},{1,0,1,1},{0,1,1,1}};
static VZ vect(const int*d){VZ r;for(int i=0;i<4;i++){Z t=0;for(int j=0;j<4;j++)t+=Z(M0[i][j])*d[j];r.push_back(sl(t,P-50));}return r;}
static VZ lire(const char*f){VZ r;FILE*g=fopen(f,"r");char b[2000];while(fscanf(g,"%1999s",b)==1)r.push_back(Z(b));fclose(g);return r;}
static long lg(const Z&z){if(z==0)return -9999;return (long)mpz_sizeinbase(z.get_mpz_t(),2)-1-P;}
static Z mxc(const VB&l){Z a=0;for(auto&x:l)if(abs(x.m)>a)a=abs(x.m);return a;} static Z mxe(const VB&l){Z a=0;for(auto&x:l)if(x.e>a)a=x.e;return a;}
