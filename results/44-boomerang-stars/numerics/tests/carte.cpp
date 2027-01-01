// Map of the starts (Sitnikov): number of returns before the escape. Disc (x,y)=(v cos t, v sin t), period 2pi.
#include "sit.h"
#include <cstdint>
static D uDe(D t){D u=t;for(int i=0;i<60;i++){D d=(u-e_*sin(u)-t)/(1-e_*cos(u));u-=d;if(fabs(d)<1e-14)break;}return u;}
int main(int c,char**a){e_=atof(a[1]);int N=atoi(a[2]),M=atoi(a[3]),part=atoi(a[4]),np=atoi(a[5]);D R=atof(a[6]);TOL=1e-10;FILE*f=fopen(a[7],"wb");
 for(int i=part;i<N;i+=np){vector<uint16_t>L(N);for(int j=0;j<N;j++){D x=R*(2*(j+.5)/N-1),y=R*(1-2*(i+.5)/N),v=hypot(x,y),t=atan2(y,x);int n=0;D u=uDe(t),w=v;if(v<1e-6)n=M;else while(n<M){D u1,v1;int r=suiv(u,w,u1,v1,2*M_PI*5000);if(r!=1)break;u=u1;w=v1;n++;}L[j]=n;}
  fwrite(&i,4,1,f);fwrite(L.data(),2,N,f);}
 fclose(f);}
