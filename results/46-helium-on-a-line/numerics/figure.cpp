// Number of hits before an electron leaves, for 1800 x 1200 starts (v horizontal, h vertical), Z = 2.   ./figure out.bin
#define FAST
#include "flow.h"
#include <vector>
int main(int c,char**av){EP=.5;R th=.3,Z=1-th*EP;int W=1800,H=1200,M=14;R v0=-3.2,v1=3.2,h0=-1.2,h1=.12;std::vector<unsigned char>im(W*H,255);
 for(int j=0;j<H;j++)for(int i=0;i<W;i++){R v=v0+(v1-v0)*(i+.5)/W,h=h1+(h0-h1)*(j+.5)/H;if(h>=v*v/2)continue;R y=Z/(v*v/2-h);T a=state(y,v);if(!(a.e[0]<0&&a.e[1]<0))continue;int no=1,k=0;char cc;for(;k<M;k++){int r=next_hit(a,no,cc);if(r)break;if((a.e[0]>=0&&a.w[0]*a.q[0]>=0)||(a.e[1]>=0&&a.w[1]*a.q[1]>=0))break;}im[j*W+i]=k;}
 FILE*f=fopen(av[1],"wb");for(int j=0;j<H;j++)fwrite(&im[j*W],1,W,f);fclose(f);}
