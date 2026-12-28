// carte des croissances : pour chaque case de cote 2^-l, 9 points : astre evade et croissance G ; ./sonde l nmax j0 j1 (lignes j0 <= j < j1)
#include "arbrem.h"
#include "depxy.h"
int main(int nc,char**v){regl();MODE=1;int l=atoi(v[1]);NGMAX=nc>2?atoi(v[2]):120;double s=ldexp(1.,-l);int j0=nc>3?atoi(v[3]):0,j1=nc>4?atoi(v[4]):1<<30;for(int j=j0;j*s<1.75&&j<j1;j++)for(int i=0;i*s<1;i++){double x0=i*s,y0=j*s;if((x0+s+1)*(x0+s+1)+(y0+s)*(y0+s)>4)continue;int ks[3]={0,0,0},no=0;double gmin=1e300,gmax=0;for(int p=0;p<9;p++){double x=x0+s*(.15+.35*(p%3)),y=y0+s*(.15+.35*(p/3));Etat E;if(!departXY(x,0,y,0,E,2)){no++;continue;}E6 z;for(int q=0;q<6;q++)z[q]=E.P[q].c0();Par q={E.E.c0(),E.w.c0(),E.Pi.c0()};int n0[3]={0,0,0},s0[3]={1,1,1};
   // guide avec l'astre
   E6 zz=z;Gui g=guide1(z,q,1,1,n0,s0);if(!g.fini){no++;continue;}gmin=min(gmin,g.G);gmax=max(gmax,g.G);int k=-1;for(int n=0;n<NGMAX;n++){k=evD(zz,q);if(k>=0)break;Tay T;tay(zz,q,T);zz=av(T,pasde(T));}if(k>=0)ks[k]++;else no++;}
  printf("%d %d %d %d %d %d %d %.4g %.4g\n",l,i,j,ks[0],ks[1],ks[2],no,gmin,gmax);}}
