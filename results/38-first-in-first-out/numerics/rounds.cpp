// departs [321...] : les trois « rondes » L1,L2,L3 changent-elles de sens avant la cinquieme lettre ? et avant le retour de la lettre 1 ?
#include "sys.h"
#include <random>
static double sig(const Z&z){return z.a[0]*z.a[0]+z.a[1]*z.a[1]+z.a[2]*z.a[2];}
static void LL(const Z&z,double*L){const double*a=z.a,*b=z.b;L[0]=a[1]*b[2]-a[2]*b[1];L[1]=a[2]*b[0]-a[0]*b[2];L[2]=a[0]*b[1]-a[1]*b[0];}
int main(int n,char**v){long N=atol(v[1]);double Vm=n>2?atof(v[2]):0;mt19937_64 g(n>3?atoi(v[3]):1);uniform_real_distribution<double>U(0,1);
 long c4[2]={0,0},ch[2][3]={{0}},ap[2][3]={{0}},r1[3]={0},nr=0,dist=0,tot=0;double mn[2][3];for(auto&x:mn)for(double&y:x)y=1e9;
 while(tot<N){double V=Vm+(1-Vm)*U(g),T=U(g);tot++;Z z;depart(V,T,z);string w;double h=.02;int it=0;int s0[3]={0,0,0};bool c5[3]={0},a5[3]={0},rr[3]={0};double m5[3]={1e9,1e9,1e9};bool ok=false,fin5=false;string w5;
  while(it++<20000){Z y;double hs;h=min(h,.05/(sig(z)*sig(z)));if(!pas78(z,h,y,1e-12,hs))break;int c=0;for(int k=0;k<3;k++)c+=(z.a[k]>0)!=(y.a[k]>0);if(c>1&&h>1e-7){h/=4;continue;}
   double L[3];LL(y,L);for(int k=0;k<3;k++){int s=L[k]>0?1:-1;if(s0[k]&&s!=s0[k]){rr[k]=1;if(!fin5){c5[k]=1;if(w.size()>=3)a5[k]=1;}}s0[k]=s;if(w.size()>=3&&!fin5)m5[k]=min(m5[k],fabs(L[k])/sqrt(sig(y)));}
   for(int k=0;k<3;k++)if((z.a[k]>0)!=(y.a[k]>0))w+=char('1'+k);
   if(w.size()>=3&&w.substr(0,3)!="321")break;if(w.size()>=5&&!fin5){fin5=true;w5=w.substr(0,5);}
   if(w.size()>3&&w.find('1',3)!=string::npos){ok=true;break;}if(w.size()>40){break;}z=y;h=hs;}
  if(w.size()<3||w.substr(0,3)!="321")continue;dist++;if(!fin5)continue;int q=w5=="32123"?0:w5=="32132"?1:-1;if(q<0){printf("EXCEPTION %s %.6f %.6f\n",w5.c_str(),V,T);continue;}c4[q]++;for(int k=0;k<3;k++){ch[q][k]+=c5[k];ap[q][k]+=a5[k];mn[q][k]=min(mn[q][k],m5[k]);}
  if(ok){nr++;for(int k=0;k<3;k++)r1[k]+=rr[k];}}
 printf("%ld departs, %ld commencent par 321 ; 32123 : %ld ; 32132 : %ld\n",tot,dist,c4[0],c4[1]);
 for(int q=0;q<2;q++){printf("%s : renversements avant la 5e lettre L1 %ld L2 %ld L3 %ld ; entre la 3e et la 5e : L1 %ld L2 %ld L3 %ld ; plus petit |L|/sqrt(s) entre la 3e et la 5e : %.4f %.4f %.4f\n",q?"32132":"32123",ch[q][0],ch[q][1],ch[q][2],ap[q][0],ap[q][1],ap[q][2],mn[q][0],mn[q][1],mn[q][2]);}
 printf("jusqu'au retour de la lettre 1 (%ld) : L1 %ld L2 %ld L3 %ld\n",nr,r1[0],r1[1],r1[2]);}
