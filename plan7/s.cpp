// exact copy, operation by operation, of the Coq program (Lp.v, Heur.v, Low.v, Prog.v) : same roundings, same choices.
// used only to plan the work (sizes of the parts) ; the proofs are done by Coq. compile with -O2 -ffp-contract=off
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <string>
#include <cstring>
#include <algorithm>
using namespace std; typedef double D; typedef vector<D> V;
static inline D up(D x){return nextafter(x,INFINITY);} static inline D dn(D x){return nextafter(x,-INFINITY);}
static inline D fmx(D a,D b){return a<b?b:a;} static inline D fmn(D a,D b){return a<b?a:b;}
static inline D Fmin(D x,D y){ if(x>y)return y; if(x!=x||y!=y)return NAN; return x;} static inline D Fmax(D x,D y){ if(x<y)return y; if(x!=x||y!=y)return NAN; return x;}
static inline bool rl(D x){return isfinite(x);}
struct I{D a,b;bool n;}; // n : Inan
static const I INAN={0,0,true}; static inline I B(D a,D b){return {a,b,false};}
enum{Eq,Lt,Gt,Un};
static inline int sl(D l,D u){ if(l==0){ if(u==0)return Eq; if(u<0)return Lt; return Gt;} if(l>0){ if(u==0||u<0)return Lt; return Gt;} if(u==0||u<0)return Lt; return Un; }
static inline int ss(D l,D u){ if(l==0){ if(u==0)return Eq; if(u<0)return Lt; return Un;} if(l>0){ if(u<0)return Lt; return Gt;} if(u<0)return Lt; return Un; }
static inline I add(I x,I y){ if(x.n||y.n)return INAN; return B(dn(x.a+y.a),up(x.b+y.b)); }
static inline I sub(I x,I y){ if(x.n||y.n)return INAN; return B(dn(x.a-y.b),up(x.b-y.a)); }
static inline I mul(I x,I y){ if(x.n||y.n)return INAN; int s=sl(x.a,x.b),t=sl(y.a,y.b); D xl=x.a,xu=x.b,yl=y.a,yu=y.b; if(s==Eq)return B(0,0); if(t==Eq)return B(0,0);
  if(s==Lt){ if(t==Lt)return B(dn(xu*yu),up(xl*yl)); if(t==Gt)return B(dn(xl*yu),up(xu*yl)); return B(dn(xl*yu),up(xl*yl)); }
  if(s==Gt){ if(t==Lt)return B(dn(xu*yl),up(xl*yu)); if(t==Gt)return B(dn(xl*yl),up(xu*yu)); return B(dn(xu*yl),up(xu*yu)); }
  if(t==Lt)return B(dn(xu*yl),up(xl*yl)); if(t==Gt)return B(dn(xl*yu),up(xu*yu)); return B(Fmin(dn(xl*yu),dn(xu*yl)),Fmax(up(xl*yl),up(xu*yu))); }
static inline I neg(I x){ if(x.n)return INAN; return B(-x.b,-x.a);} 
static inline I iabs(I x){ if(x.n)return INAN; int s=sl(x.a,x.b); if(s==Eq)return B(0,0); if(s==Lt)return B(-x.b,-x.a); if(s==Gt)return x; return B(0,Fmax(-x.a,x.b)); }
static inline I sq(I x){ if(x.n)return INAN; int s=sl(x.a,x.b); if(s==Eq)return B(0,0); if(s==Lt){D l=dn(x.b*x.b); return l>0?B(l,up(x.a*x.a)):B(0,up(x.a*x.a));} if(s==Gt){D l=dn(x.a*x.a); return l>0?B(l,up(x.b*x.b)):B(0,up(x.b*x.b));} D m=Fmax(fabs(x.a),x.b); return B(0,up(m*m)); }
static inline I sqr_(I x){ if(x.n)return INAN; if(x.a>0) return B(dn(sqrt(x.a)),up(sqrt(x.b))); return B(0,up(sqrt(x.b))); }
static inline I inv(I x){ if(x.n)return INAN; int s=ss(x.a,x.b); if(s==Lt||s==Gt) return B(rl(x.b)?dn(1/x.b):0,rl(x.a)?up(1/x.a):0); return INAN; }
static inline I one(D b){ if(b!=INFINITY&&b!=-INFINITY) return B(b,b); return INAN; }
static inline bool emp(I x){ return !x.n&&x.a>x.b; }
static inline I join(I x,I y){ if(emp(x))return y; if(emp(y))return x; if(x.n||y.n)return INAN; return B(Fmin(x.a,y.a),Fmax(x.b,y.b)); }
static inline I meet(I x,I y){ if(emp(x))return x; if(emp(y))return y; if(x.n)return y; if(y.n)return x; D l=x.a!=x.a?y.a:(y.a!=y.a?x.a:Fmax(x.a,y.a)),u=x.b!=x.b?y.b:(y.b!=y.b?x.b:Fmin(x.b,y.b)); return B(l,u); }
static inline I loe(I x){ if(x.n)return INAN; return B(NAN,x.b);} static inline I hie(I x){ if(x.n)return INAN; return B(x.a,NAN);} 
static const I WH={NAN,NAN,false};
static inline D low_(I x){return x.n?NAN:x.a;} static inline D upp_(I x){return x.n?NAN:x.b;}
static inline D Mid(I x){ if(x.n)return 0; if(rl(x.a)){ if(rl(x.b)){ D z=(x.a+x.b)/2; if(isinf(z)) return x.a/2+x.b/2; return z;} if(x.a==0)return 1; if(x.a>0){D m=up(x.a*2);return rl(m)?m:x.a;} return 0; } if(rl(x.b)){ if(x.b==0)return -1; if(x.b<0){D m=dn(x.b*2);return rl(m)?m:x.b;} return 0;} return 0; }
static inline bool ipos(I x){ return !x.n&&ss(x.a,x.b)==Gt; }
static inline I ub(I i){ D u=upp_(i); return rl(u)?one(u):i;} static inline I lbi(I i){ D u=low_(i); return rl(u)?one(u):i;}
static inline I Zc(int z){ return B((D)z,(D)z); }
static inline D lo(I x){return low_(x);} static inline D hi(I x){return upp_(x);} static inline D mid(I x){return (lo(x)+hi(x))/2;} static inline D rad(I x){return (hi(x)-lo(x))/2;}
static I HALF,U1=Zc(1),U2=Zc(2),U3=Zc(3),U6=Zc(6),U5=Zc(5),U9=Zc(9),Z0=B(0,0);
int n; I P,inn; D nf; vector<pair<int,int>> pl;
typedef vector<pair<I,I>> Box; static inline I pick2(bool ax,const pair<I,I>&p){return ax?p.second:p.first;}
// ---------------- Lp.v
struct Col{int id;D sg,U,d;V a;}; struct Bas{D be;int id;D sg,U;}; const int ART=1000;
struct Tab{vector<Col> c;vector<Bas> b;};
static void simplex(Tab&T){ for(int fuel=0;fuel<300;fuel++){ int e=-1;D m=-1e-9; for(size_t j=0;j<T.c.size();j++) if(T.c[j].d<m&&0<T.c[j].U){m=T.c[j].d;e=j;} if(e<0)return; Col&E=T.c[e];
    D t=E.U,pv=0;int r=-1;bool u=false; size_t M=min(E.a.size(),T.b.size()); for(size_t i=0;i<M;i++){ D x=E.a[i]; const Bas&b=T.b[i]; if(1e-9<x){ D q=b.be/x; if(q<t-1e-13||(q<=t+1e-13&&fabs(pv)<x&&r>=0)){t=q;r=i;u=false;pv=x;} } else if(x<-1e-9&&b.U<1e29){ D q=(b.be-b.U)/x; if(q<t-1e-13||(q<=t+1e-13&&fabs(pv)<-x&&r>=0)){t=q;r=i;u=true;pv=x;} } }
    D t0=t; t=fmx(t0,0); if(r<0){ for(size_t i=0;i<M;i++) T.b[i].be=T.b[i].be-E.a[i]*E.U; for(D&x:E.a)x=-x; E.sg=-E.sg;E.d=-E.d; continue; }
    Bas b=T.b[r]; D p=pv; V al=E.a,al2=E.a; al2[r]=p-1; D s=u?-1:1; D de=E.d; Col N; N.id=b.id;N.sg=s*b.sg;N.U=b.U;N.d=(-s)*de/p; N.a=al; for(D&x:N.a)x=(-s)*x/p; N.a[r]=s/p; Bas nb={t,E.id,E.sg,E.U};
    for(size_t j=0;j<T.c.size();j++) if((int)j!=e){ Col&c=T.c[j]; D f=c.a[r]/p; if(f==0) continue; c.d=c.d-de*f; for(size_t i=0;i<c.a.size();i++) c.a[i]=c.a[i]-f*al2[i]; }
    for(size_t i=0;i<M;i++) T.b[i].be=T.b[i].be-al[i]*t; T.b[r]=nb; T.c[e]=N; } }
static V ys; static Tab phase1(const vector<V>&A,const V&b){ V res=b,st(A.size()); for(size_t j=0;j<A.size();j++){ D d=0; for(int i=(int)b.size()-1;i>=0;i--) d=A[j][i]*res[i]+d; D s=0<d?1:-1; st[j]=s; for(size_t i=0;i<b.size();i++) res[i]=res[i]-s*A[j][i]; }
  ys=V(b.size()); for(size_t i=0;i<b.size();i++) ys[i]=res[i]<0?-1:1; Tab T; for(size_t j=0;j<A.size();j++){ Col c; c.id=j;c.sg=-st[j];c.U=2; c.a=V(b.size()); D sum=0; for(size_t i=0;i<b.size();i++){ c.a[i]=(-st[j])*(A[j][i]*ys[i]); sum=sum+c.a[i]; } c.d=-sum; T.c.push_back(c); } for(size_t i=0;i<b.size();i++) T.b.push_back({fabs(res[i]),ART+(int)i,1,1e30}); simplex(T); return T; }
static D infeas(const Tab&T){ D s=0; for(auto&b:T.b) if(b.id>=ART) s=s+b.be; return s; }
static void after1(Tab&T){ for(auto&c:T.c) if(c.id>=ART)c.U=0; for(auto&b:T.b) if(b.id>=ART) b.U=0; }
static void phase2(int k,D s,Tab&T){ int i=-1; for(size_t j=0;j<T.b.size();j++) if(T.b[j].id==k){i=j;break;} if(i>=0){ D g=(-s)*T.b[i].sg; for(auto&c:T.c) c.d=g*c.a[i]; } else for(auto&c:T.c) c.d=c.id==k?s*c.sg:0; simplex(T); }
static D value(int k,const Tab&T){ for(auto&c:T.c) if(c.id==k) return -c.sg; for(auto&b:T.b) if(b.id==k) return b.sg*(b.be-1); return 0; }
static V duals(D ph,const Tab&T){ V y(ys.size()); for(size_t i=0;i<ys.size();i++){ const Col*f=0; for(auto&c:T.c) if(c.id==ART+(int)i){f=&c;break;} y[i]=f?ys[i]*(ph-f->d):ys[i]*ph; } return y; }
// ---------------- Heur.v
struct Fn{D g0,gx,gy,er,cw;}; struct Pd{int i,j;I dx,dy,cap;D cx,cy,hx,hy,ex,ey;Fn fr,ft,fw,fu;};
struct Sp{D x,y,s[4];};
static void model(Pd&p,D pc){ D cx=p.cx=mid(p.dx),cy=p.cy=mid(p.dy),hx=p.hx=rad(p.dx),hy=p.hy=rad(p.dy); D r2=cx*cx+cy*cy,r=sqrt(r2); D ex,ey; if(1e-9<r){ex=cx/r;ey=cy/r;} else {ex=1;ey=0;} p.ex=ex;p.ey=ey; D smin=1/(pc*pc),lx=fmx(0,fabs(cx)-hx),ly=fmx(0,fabs(cy)-hy),slo=fmx(smin,lx*lx+ly*ly),ux=fabs(cx)+hx,uy=fabs(cy)+hy,shi=ux*ux+uy*uy;
  static vector<pair<D,D>> pts; pts.clear(); for(int a=-1;a<=1;a++)for(int b=-1;b<=1;b++) pts.push_back({a,b}); const D c=0.70710678118654752; static const D an[8][2]={{1,0},{c,c},{0,1},{-c,c},{-1,0},{-c,-c},{0,-1},{c,-c}};
  if(4*slo<shi){ D q=sqrt(slo); for(int f=0;f<14&&q*q<shi;f++,q=q*1.7) for(int k=0;k<8;k++){ D x=q*an[k][0]-cx,y=q*an[k][1]-cy; if(fabs(x)<=hx&&fabs(y)<=hy) pts.push_back({0<hx?x/hx:0,0<hy?y/hy:0}); } }
  static vector<Sp> l; l.clear(); for(auto&u:pts){ D dx=cx+u.first*hx,dy=cy+u.second*hy,q=dx*dx+dy*dy,x=u.first,y=u.second; if(q<smin){ if(1e-12<q){D f=sqrt(smin/q);dx=dx*f;dy=dy*f;} else {dx=sqrt(smin);dy=0;} x=0<hx?(dx-cx)/hx:0;y=0<hy?(dy-cy)/hy:0; q=smin; } D P_=1/sqrt(q),w=P_*P_*P_; l.push_back({x,y,{w*(dx*ex+dy*ey),w*(dy*ex-dx*ey),w,P_-q/nf}}); }
  auto fs=[&](auto f){ D s=0; for(auto&e:l) s=s+f(e); return s; }; D k=fs([](Sp&){return 1.;}); D mx=fs([](Sp&s){return s.x;})/k,my=fs([](Sp&s){return s.y;})/k,xx=fs([](Sp&s){return s.x*s.x;})/k-mx*mx,yy=fs([](Sp&s){return s.y*s.y;})/k-my*my,xy=fs([](Sp&s){return s.x*s.y;})/k-mx*my; D det=xx*yy-xy*xy;
  auto slope=[&](int t,D&a,D&b){ D m=fs([t](Sp&s){return s.s[t];})/k,ax=fs([t](Sp&s){return s.s[t]*s.x;})/k-m*mx,ay=fs([t](Sp&s){return s.s[t]*s.y;})/k-m*my; a=b=0; if(0<hx&&0<hy){ if(1e-9<det){a=(ax*yy-ay*xy)/det;b=(ay*xx-ax*xy)/det;} } else if(0<hx&&1e-9<xx) a=ax/xx; else if(0<hy&&1e-9<yy) b=ay/yy; };
  D inf=1.05*(1+0.3*fmx(0,fmn(1,sqrt((hx*hx+hy*hy)/(r2+1e-9)))-0.2)); D wa,wb; slope(2,wa,wb); auto ew=[&](Sp&s){return s.s[2]-wa*s.x-wb*s.y;}; D wl=1e30,wh=-1e30; for(auto&s:l){D v=ew(s);wl=fmn(wl,v);wh=fmx(wh,v);} D w0=(wl+wh)/2,wr=(wh-wl)/2*inf+1e-13; D mw=fs(ew)/k,sw=fs([&](Sp&s){D e=ew(s)-mw;return e*e;});
  auto other=[&](int t)->Fn{ D a,b; slope(t,a,b); auto e=[&](Sp&s){return s.s[t]-a*s.x-b*s.y;}; D c=1e-290<sw?fs([&](Sp&s){return e(s)*(ew(s)-mw);})/sw:0; D l0=1e30,h0=-1e30; for(auto&s:l){D v=e(s)-c*ew(s);l0=fmn(l0,v);h0=fmx(h0,v);} return {(l0+h0)/2+c*w0,a,b,(h0-l0)/2*inf+1e-13,c}; };
  p.fr=other(0);p.ft=other(1);p.fw={w0,wa,wb,wr,1};p.fu=other(3); }
struct Oc{int k,i;D u,v;}; // 0 OY, 1 OZ, 2 OR
static pair<D,D> ocoef(const Oc&c,int b){ if(c.k==0) return b==c.i+1?make_pair(0.,1.):b==c.i?make_pair(0.,-1.):make_pair(0.,0.); if(c.k==1) return b==1||b==c.i?make_pair(0.,-1.):make_pair(0.,0.); return b==0?make_pair(-1.,0.):b==c.i?make_pair(c.u,c.v):make_pair(0.,0.); }
static vector<Oc> cons_(const Box&z){ vector<Oc> o; for(int i=1;i<n-1;i++) if(lo(z[i].second)<hi(z[i+1].second)) o.push_back({0,i,0,0}); if(lo(z[1].second)+lo(z[n-1].second)<0) o.push_back({1,n-1,0,0}); D x0=lo(z[0].first); for(int i=1;i<n;i++){ D ax=fmx(fabs(lo(z[i].first)),fabs(hi(z[i].first))),ay=fmx(fabs(lo(z[i].second)),fabs(hi(z[i].second))); if(x0*x0<ax*ax+ay*ay){ D cx=mid(z[i].first),cy=mid(z[i].second),q=sqrt(cx*cx+cy*cy)*1.000000000001; if(1e-9<q)o.push_back({2,i,cx/q,cy/q}); else o.push_back({2,i,1,0}); } } return o; }
static void build(const Box&z,const vector<Pd>&ps,const vector<Oc>&os,vector<V>&A,V&b,vector<pair<int,bool>>&co){ int no=os.size(),m=2*n+2+no; A.clear();co.clear(); struct J{int i,j;D xx,xy,yx,yy,wx,wy,ux,uy;}; vector<J> js; for(auto&p:ps){ D ix=0<p.hx?1/p.hx:0,iy=0<p.hy?1/p.hy:0; D rx=p.fr.gx*ix,ry=p.fr.gy*iy,tx=p.ft.gx*ix,ty=p.ft.gy*iy; js.push_back({p.i,p.j,p.ex*rx-p.ey*tx,p.ex*ry-p.ey*ty,p.ey*rx+p.ex*tx,p.ey*ry+p.ex*ty,0<p.hx?p.fw.gx/p.hx:0,0<p.hy?p.fw.gy/p.hy:0,0<p.hx?p.fu.gx/p.hx:0,0<p.hy?p.fu.gy/p.hy:0}); }
  for(int q=0;q<n;q++)for(int a=0;a<2;a++){ D h=rad(pick2(a,z[q])); if(!(0<h)) continue; co.push_back({q,a}); V l(m,0.); l[2*q+a]=1; D w=0,u=0; for(auto&j:js){ int c=-1;bool s=false; if(j.i==q){c=j.j;s=true;} else if(j.j==q){c=j.i;s=false;} if(c<0)continue; D p1=a?j.xy:j.xx,q1=a?j.yy:j.yx,w1=a?j.wy:j.wx,u1=a?j.uy:j.ux; l[2*q]=l[2*q]+-p1;l[2*q+1]=l[2*q+1]+-q1; l[2*c]=l[2*c]+p1;l[2*c+1]=l[2*c+1]+q1; w=w+(s?-w1:w1);u=u+(s?-u1:u1); } l[2*n]=w;l[2*n+1]=u; for(int i=0;i<no;i++){ auto c=ocoef(os[i],q); l[2*n+2+i]=a?c.second:c.first; } for(D&x:l)x=h*x; A.push_back(l); }
  auto two=[&](const Pd&p,D u,D v,D w,D t){ V l(m,0.); l[2*p.j]=0+-u;l[2*p.j+1]=0+-v;l[2*p.i]=0+u;l[2*p.i+1]=0+v; l[2*n]=w;l[2*n+1]=t; A.push_back(l); };
  for(auto&p:ps){ D r=p.fr.er,q=p.ft.er,w=p.fw.er,cr=p.fr.cw,ct=p.ft.cw; two(p,p.ex*r,p.ey*r,0,0); two(p,-p.ey*q,p.ex*q,0,0); two(p,(p.ex*cr-p.ey*ct)*w,(p.ey*cr+p.ex*ct)*w,w,p.fu.cw*w); }
  { V l(m,0.); D s=0; for(auto&p:ps)s=s+p.fu.er; l[2*n+1]=s; A.push_back(l); }
  b=V(m,0.); for(int q=0;q<n;q++){b[2*q]=-mid(z[q].first);b[2*q+1]=-mid(z[q].second);} D sw=0,su=0; for(auto&p:ps){ D u=p.ex*p.fr.g0-p.ey*p.ft.g0,v=p.ey*p.fr.g0+p.ex*p.ft.g0; b[2*p.j]=b[2*p.j]+u;b[2*p.j+1]=b[2*p.j+1]+v; b[2*p.i]=b[2*p.i]+-u;b[2*p.i+1]=b[2*p.i+1]+-v; sw=sw+p.fw.g0; su=su+p.fu.g0; } b[2*n]=hi(P)-sw;b[2*n+1]=-su;
  for(int i=0;i<no;i++){ D s=0; for(int q=0;q<n;q++){ auto c=ocoef(os[i],q); s=s-c.first*mid(z[q].first)-c.second*mid(z[q].second); } b[2*n+2+i]=s; }
  V S=b; for(auto&c:A) for(int i=0;i<m;i++) S[i]=S[i]+fabs(c[i]); vector<V> sl; for(int k=0;k<=no;k++){ int r=k==0?2*n:2*n+1+k; D s=fmx(0,S[r])/2; V l(m,0.); l[r]=s; sl.push_back(l); b[r]=b[r]-s; } for(int k=(int)sl.size()-1;k>=0;k--) A.push_back(sl[k]); }
// ---------------- Low.v
struct Par{I ax,ay,mu,nu,bx,by,an,nn,cp;};
static I qm(I g,I H,I x){ if(ipos(H)){ I j=mul(g,x),k=neg(mul(sq(g),inv(add(H,H)))); return lo(j)<lo(k)?k:j; } return add(mul(g,x),mul(HALF,mul(H,sq(x)))); }
static I taylor(const Par&q,I x,I y,I cx,I cy){ I dx=sub(x,cx),dy=sub(y,cy),s0=add(sq(cx),sq(cy)),p=inv(sqr_(s0)),rho=ub(mul(sqr_(add(sq(dx),sq(dy))),p)); if(!(ipos(s0)&&ipos(sub(U1,rho)))) return WH;
  I p2=mul(p,p),p3=mul(p2,p),A=add(add(mul(q.ax,cx),mul(q.ay,cy)),q.mu),Q=mul(A,p2),Q3=add(add(Q,Q),Q),r0=add(Q3,q.nu),R=add(mul(p3,r0),q.nn),T=sub(add(mul(p3,A),mul(q.nu,p)),mul(HALF,mul(q.nn,s0)));
  I gx=sub(sub(mul(q.ax,p3),mul(R,cx)),q.bx),gy=sub(sub(mul(q.ay,p3),mul(R,cy)),q.by),X=mul(cx,p),Y=mul(cy,p),K=add(add(add(add(r0,r0),r0),Q3),Q3),px=mul(p,q.ax),py=mul(p,q.ay),px3=add(add(px,px),px),py3=add(add(py,py),py);
  I Hxx=sub(mul(p3,sub(mul(X,sub(mul(K,X),add(px3,px3))),r0)),q.nn),Hyy=sub(mul(p3,sub(mul(Y,sub(mul(K,Y),add(py3,py3))),r0)),q.nn),Hxy=mul(p3,sub(mul(K,mul(X,Y)),add(mul(px3,Y),mul(py3,X))));
  I o=inv(sub(U1,rho)),o3=add(o,U3),rem=mul(mul(mul(rho,sq(rho)),mul(p,o)),add(iabs(q.nu),mul(p,add(mul(q.an,o3),mul(iabs(q.mu),mul(p,add(mul(o,o3),U6)))))));
  return sub(add(add(add(sub(T,add(mul(q.bx,cx),mul(q.by,cy))),qm(gx,Hxx,dx)),qm(gy,Hyy,dy)),mul(Hxy,mul(dx,dy))),rem); }
static I plain(const Par&q,I x,I y,I s){ I p0=inv(sqr_(ub(s))),c=inv(sqr_(lbi(s))),p1=hi(c)<hi(q.cp)?c:q.cp,p=join(p0,p1); return sub(sub(add(mul(mul(p,sq(p)),add(add(mul(q.ax,x),mul(q.ay,y)),q.mu)),mul(q.nu,p)),mul(HALF,mul(q.nn,s))),add(mul(q.bx,x),mul(q.by,y))); }
static I low(int depth,const Par&q,D gam,I x,I y){ I s=add(sq(x),sq(y)); if(ipos(sub(U1,mul(ub(s),sq(q.cp))))) return one(gam); D m=Mid(x),m1=Mid(y); I cx=one(m),cy=one(m1); D w=rad(x),h=rad(y),rho2=(w*w+h*h)/(m*m+m1*m1); I j=rho2<0.36?taylor(q,x,y,cx,cy):WH; D a=lo(j); if(a<gam||a!=a){ if(0.04<rho2){ I k=plain(q,x,y,s); if(a<lo(k)||a!=a) j=k; } } if(gam<=lo(j)) return j; if(depth==0) return j;
  if(h<=w){ I u=low(depth-1,q,gam,meet(x,loe(cx)),y); return join(u,low(depth-1,q,gam,meet(x,hie(cx)),y)); } I u=low(depth-1,q,gam,x,meet(y,loe(cy))); return join(u,low(depth-1,q,gam,x,meet(y,hie(cy)))); }
// ---------------- Prog.v
static inline I body(const Box&z,int i,bool a){return a?z[i].second:z[i].first;}
struct Comb{vector<pair<D,D>> ev;D mu,nu;vector<pair<Oc,D>> eo;bool ok;};
static inline bool nneg(D x){ I o=one(x); if(o.n) return false; int s=sl(x,x); return s==Gt||s==Eq; }
static Comb mkcomb(const vector<Oc>&os,const V&y){ Comb c; for(int i=0;i<n;i++)c.ev.push_back({-y[2*i],-y[2*i+1]}); c.mu=fmx(0,-y[2*n]);c.nu=-y[2*n+1]; for(size_t i=0;i<os.size();i++)c.eo.push_back({os[i],fmx(0,-y[2*n+2+i])}); return c; }
static bool okcomb(const Comb&c){ if(!nneg(c.mu))return false; for(auto&o:c.eo){ if(!nneg(o.second))return false; if(o.first.k==2&&!ipos(sub(U1,add(sq(one(o.first.u)),sq(one(o.first.v))))))return false; } return true; }
static I affine(const vector<Pd>&ps,const Comb&c,Box&Bv){ I C=neg(mul(one(c.mu),P)); Bv.clear(); for(auto&v:c.ev)Bv.push_back({one(v.first),one(v.second)}); 
  for(auto&p:ps){ auto vi=c.ev[p.i],vj=c.ev[p.j]; I a1=sub(one(vi.first),one(vj.first)),a2=sub(one(vi.second),one(vj.second)),v=one(c.nu); D axf=vi.first-vj.first,ayf=vi.second-vj.second,c0=axf*p.ex+ayf*p.ey,c1=ayf*p.ex-axf*p.ey,mf=c.mu,vf=c.nu; D sx=0<p.hx?(c0*p.fr.gx+c1*p.ft.gx+mf*p.fw.gx+vf*p.fu.gx)/p.hx:0,sy=0<p.hy?(c0*p.fr.gy+c1*p.ft.gy+mf*p.fw.gy+vf*p.fu.gy)/p.hy:0;
    D md=c0*p.fr.g0+c1*p.ft.g0+mf*p.fw.g0+vf*p.fu.g0-sx*p.cx-sy*p.cy,er=fabs(c0)*p.fr.er+fabs(c1)*p.ft.er+fabs(vf)*p.fu.er+fabs(mf+c0*p.fr.cw+c1*p.ft.cw+vf*p.fu.cw)*p.fw.er,gam=md-1.05*er-1e-13; I s1=one(sx),s2=one(sy); Par q={a1,a2,one(c.mu),v,s1,s2,ub(sqr_(add(sq(a1),sq(a2)))),mul(add(v,v),inn),p.cap};
    C=add(C,low(8,q,gam,p.dx,p.dy)); Bv[p.i]={add(Bv[p.i].first,neg(s1)),add(Bv[p.i].second,neg(s2))}; Bv[p.j]={add(Bv[p.j].first,s1),add(Bv[p.j].second,s2)}; }
  auto ad=[&](int b,I u,I v){Bv[b]={add(Bv[b].first,u),add(Bv[b].second,v)};}; for(auto&o:c.eo){ I w=one(o.second); if(o.first.k==0){ad(o.first.i,Z0,neg(w));ad(o.first.i+1,Z0,w);} else if(o.first.k==1){ad(o.first.i,Z0,neg(w));ad(1,Z0,neg(w));} else {ad(o.first.i,mul(w,one(o.first.u)),mul(w,one(o.first.v)));ad(0,neg(w),Z0);} } return C; }
static bool excluded(const Box&z,const vector<Pd>&ps,const Comb&c){ if(!okcomb(c))return false; Box Bv; I s=affine(ps,c,Bv); for(int i=0;i<n;i++) s=add(s,add(mul(Bv[i].first,z[i].first),mul(Bv[i].second,z[i].second))); return ipos(s); }
static void cut(Box&z,const vector<Pd>&ps,const Comb&c,int b,bool ax){ if(!okcomb(c))return; Box Bv; I s=affine(ps,c,Bv); for(int i=0;i<n;i++){ I t1=mul(Bv[i].first,z[i].first),t2=mul(Bv[i].second,z[i].second); if(i==b){ if(ax)t2=Z0; else t1=Z0; } s=add(s,add(t1,t2)); } I r=neg(s),k=pick2(ax,Bv[b]); I&i=ax?z[b].second:z[b].first; if(ipos(k)) i=meet(i,loe(mul(r,inv(k)))); else if(ipos(neg(k))) i=meet(i,hie(mul(r,inv(k)))); }
static bool ordered(const Box&z){ I r0=sq(ub(z[0].first)); for(int i=1;i<n;i++) if(ipos(sub(add(sq(z[i].first),sq(z[i].second)),r0))) return false; for(int i=1;i<n-1;i++) if(ipos(sub(z[i+1].second,z[i].second))) return false; return !ipos(neg(add(z[1].second,z[n-1].second))); }
static bool small(const Box&z){ I s1=Z0,s2=Z0; for(int b=0;b<n;b++){ I a1=Z0,a2=Z0,a3=Z0,a4=Z0; for(int j=0;j<n;j++) if(j!=b){ I dx=sub(z[j].first,z[b].first),dy=sub(z[j].second,z[b].second),p=inv(sqr_(add(sq(dx),sq(dy)))),w=mul(p,sq(p)),x=mul(dx,p),y=mul(dy,p); a1=add(a1,w);a2=add(a2,mul(w,sub(sq(x),sq(y))));a3=add(a3,mul(add(w,w),mul(x,y)));a4=add(a4,sq(w)); } s1=add(s1,a1); s2=add(s2,add(mul(U5,a4),mul(HALF,add(sq(a1),mul(U9,add(sq(a2),sq(a3))))))); }
  I k=Zc(2*n-3),p1=sub(k,s1),p2=add(sub(k,mul(U6,s1)),s2),t=add(p1,p1); return ipos(neg(p2))||ipos(neg(p1))||ipos(sub(p2,mul(t,p1))); }
static D cbrt_(D x){ D p=2; for(int i=0;i<40;i++) p=(p+p+x/(p*p))/3; return p*1.0000000001; }
struct Sl{int b;bool ax;D t;}; // returns 0 done, 1 continue, 2 split
static int step(Box&z,Sl&sp){ if(!ordered(z))return 0; vector<Pd> ps(pl.size()); vector<I> rw(pl.size()); I S=Z0; for(size_t q=0;q<pl.size();q++){ Pd&p=ps[q]; p.i=pl[q].first;p.j=pl[q].second; p.dx=sub(z[p.j].first,z[p.i].first);p.dy=sub(z[p.j].second,z[p.i].second); I u=inv(sqr_(ub(add(sq(p.dx),sq(p.dy))))); rw[q]=mul(u,sq(u)); S=add(S,rw[q]); }
  if(ipos(sub(S,P)))return 0; D wd=0; for(auto&b:z) wd=fmx(wd,fmx(rad(b.first),rad(b.second))); if(wd<0.25&&small(z))return 0;
  for(size_t q=0;q<pl.size();q++){ I u=sub(P,sub(S,rw[q])); I c=one(cbrt_(hi(u))); if(!ipos(sub(mul(c,sq(c)),u))) c=WH; ps[q].cap=c; model(ps[q],hi(c)); }
  vector<Oc> os=cons_(z); vector<V> A; V b; vector<pair<int,bool>> co; build(z,ps,os,A,b,co); Tab T=phase1(A,b);
  int k=0;D bm=-1;int bo=0;bool ax=false; for(size_t c=0;c<co.size();c++){ D h=rad(pick2(co[c].second,z[co[c].first])),s=0; for(auto&p:ps) if(p.i==co[c].first||p.j==co[c].first) s=s+((p.fr.er+p.ft.er+p.fw.er*(1+fabs(p.fr.cw)+fabs(p.ft.cw)+2*fabs(p.fu.cw))+2*p.fu.er)*h/(p.hx+p.hy+1e-300)); if(bm<s){bm=s;k=c;bo=co[c].first;ax=co[c].second;} }
  I i0=pick2(ax,z[bo]); if(1e-7<infeas(T)){ if(excluded(z,ps,mkcomb(os,duals(1,T)))) return 0; sp={bo,ax,mid(i0)}; return 2; }
  after1(T); phase2(k,1,T); D v1=value(k,T); V y1=duals(0,T); phase2(k,-1,T); D v2=value(k,T); V y2=duals(0,T); if(-0.9<v1) cut(z,ps,mkcomb(os,y1),bo,ax); if(v2<0.9) cut(z,ps,mkcomb(os,y2),bo,ax); I i=pick2(ax,z[bo]); if(emp(i))return 0; if(rad(i)<0.75*rad(i0))return 1; sp={bo,ax,mid(i)}; return 2; }
long steps=0,fails=0,lim=4e18; 
static void setc(Box&z,const Sl&s,bool right){ I&i=s.ax?z[s.b].second:z[s.b].first; i=meet(i,right?hie(one(s.t)):loe(one(s.t))); }
static void count(int fuel,Box z){ Sl s; for(;;){ if(fuel==0){fails++;return;} if(steps>=lim)return; steps++; fuel--; int t=step(z,s); if(t==0)return; if(t==1)continue; Box l=z; setc(l,s,false); count(fuel,l); setc(z,s,true); } }
// planning : list of the paths whose work is at most W
static void plan(int fuel,Box z,string path,long W,FILE*f){ steps=0;lim=W; long f0=fails; count(fuel,z); long got=steps; lim=4e18; if(got<W){ fprintf(f,"%s %ld %ld\n",path.empty()?"-":path.c_str(),got,fails-f0); fflush(f); return; }
  Sl s; for(;;){ fuel--; int t=step(z,s); if(t==0){ fprintf(f,"%s 1 0\n",path.empty()?"-":path.c_str()); return; } if(t==1)continue; Box l=z; setc(l,s,false); plan(fuel,l,path+"0",W,f); setc(z,s,true); plan(fuel,z,path+"1",W,f); return; } }
// one pass : sizes of the subtrees ; prints the maximal subtrees of at most W steps
static long plan2(int fuel,Box z,string path,long W,FILE*f){ long me=0; Sl s; string P0=path.empty()?"-":path; for(;;){ if(fuel==0){fails++; fprintf(f,"ECHEC %s\n",P0.c_str()); return me;} fuel--; me++; int t=step(z,s); if(t==0) return me; if(t==1)continue; break; }
  Box l=z; setc(l,s,false); long a=plan2(fuel,l,path+"0",W,f); setc(z,s,true); long b=plan2(fuel,z,path+"1",W,f); if(me+a+b>W){ if(a<=W) fprintf(f,"%s %ld\n",(path+"0").c_str(),a); if(b<=W) fprintf(f,"%s %ld\n",(path+"1").c_str(),b); fflush(f); } return me+a+b; }
static Box follow(string path,int&fuel,bool&done){ Box z(n); int R=n-1; z[0]={join(Z0,Zc(R)),Z0}; for(int i=1;i<n;i++)z[i]={join(Zc(-R),Zc(R)),join(Zc(-R),Zc(R))}; done=false; size_t k=0; Sl s; while(k<path.size()){ fuel--; int t=step(z,s); if(t==0){done=true;return z;} if(t==1)continue; setc(z,s,path[k]=='1'); k++; } return z; }
int main(int ac,char**v){ n=atoi(v[1]); HALF=inv(U2); P=mul(Zc(2*n-3),HALF); inn=inv(Zc(n)); nf=1/hi(inn); for(int m=0;m<n;m++)for(int i=0;i<m;i++)pl.push_back({i,m}); string mode=v[2]; string path=ac>3?v[3]:"-"; if(path=="-")path=""; int fuel=ac>5?atoi(v[5]):400; bool done; Box z=follow(path,fuel,done); if(done){printf("%s 0 0\n",v[3]);return 0;}
  if(mode=="count"){ if(ac>4)lim=atol(v[4]); count(fuel,z); printf("n %d chemin %s : etapes %ld echecs %ld\n",n,path.c_str(),steps,fails); } else if(mode=="plan2"){ long W=atol(v[4]); long t=plan2(fuel,z,path,W,stdout); if(t<=W) printf("%s %ld\n",v[3],t); printf("TOTAL %s %ld echecs %ld\n",v[3],t,fails); } else { long W=atol(v[4]); FILE*f=stdout; plan(fuel,z,path,W,f); } }
