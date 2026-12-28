// How many pairs of triangles satisfy the condition "good_pair" of Mirror.v ?   gcc -O2 good_pairs.c -lm -o good_pairs ; ./good_pairs N seed
// Written from the definitions of Mirror.v only (M = 1, h = 1). "closed3" asks for a velocity w: it lies in two discs and two or three half-planes.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef struct{double x,y;}P;
static P A[3],B[3];
static double gauss(void){double u=(rand()+1.)/(RAND_MAX+2.),v=rand()/(RAND_MAX+1.);return sqrt(-2*log(u))*cos(2*M_PI*v);}
static P plus(P a,P b){P c={a.x+b.x,a.y+b.y};return c;} static P minus(P a,P b){P c={a.x-b.x,a.y-b.y};return c;}
static double det(P u,P v){return u.x*v.y-u.y*v.x;} static double sq(P a){return a.x*a.x+a.y*a.y;}
static double crossed(P u,P v){return (sq(u)+sq(v)+sq(plus(u,v)))/2;}
static void triangle(P*q){P s={0,0};for(int i=0;i<3;i++){q[i].x=gauss();q[i].y=gauss();s=plus(s,q[i]);}double n=0;for(int i=0;i<3;i++){q[i].x-=s.x/3;q[i].y-=s.y/3;n+=sq(q[i]);}n=sqrt(2/n);for(int i=0;i<3;i++){q[i].x*=n;q[i].y*=n;}}
static double area(const P*q){return det(minus(q[1],q[0]),minus(q[2],q[0]));}
static int closed2(int x,int y){return crossed(A[x],B[y])<1;}
// the margin of a velocity w: positive if w satisfies all the conditions of closed3
static double margin(int x,int y,int z,P w){double m=1-crossed(A[x],w),t=1-crossed(B[z],w);if(t<m)m=t;P dx=minus(B[x],A[x]),dy=minus(B[y],A[y]),dz=minus(B[z],A[z]),ny={-dy.x,-dy.y};
 t=det(dx,minus(A[y],w))*(det(dx,ny)>0?1:-1)/sqrt(sq(dx));if(t<m)m=t;t=det(dz,minus(w,B[y]))*(det(dz,ny)>0?1:-1)/sqrt(sq(dz));if(t<m)m=t;
 if(x!=z){P s=plus(A[x],plus(w,B[z])),r={-s.x,-s.y},nz={-dz.x,-dz.y};t=det(dy,r)*(det(dy,nz)>0?1:-1)/sqrt(sq(dy));if(t<m)m=t;}return m;}
// the margin is a concave function of w: a search by nested thirds finds its maximum
static double best_y(int x,int y,int z,double u){double a=-2,b=2;for(int k=0;k<42;k++){double p=a+(b-a)/3,q=b-(b-a)/3;P w1={u,p},w2={u,q};double f=margin(x,y,z,w1),g=margin(x,y,z,w2);if(f>1e-9||g>1e-9)return 1;if(f<g)a=p;else b=q;}P w={u,(a+b)/2};return margin(x,y,z,w);}
static int closed3(int x,int y,int z){double a=-2,b=2;for(int k=0;k<42;k++){double p=a+(b-a)/3,q=b-(b-a)/3,f=best_y(x,y,z,p),g=best_y(x,y,z,q);if(f>1e-9||g>1e-9)return 1;if(f<g)a=p;else b=q;}return best_y(x,y,z,(a+b)/2)>1e-9;}
int main(int c,char**v){long N=atol(v[1]);srand(atoi(v[2]));long n1=0,n2=0,n3=0,tot=0,same=0;for(long t=0;t<N;){triangle(A);triangle(B);int s=area(A)*area(B)>0;if(s){same++;continue;}t++;
  int a=0,b=1,d=1;for(int x=0;x<3;x++)for(int y=0;y<3;y++)if(x!=y&&closed2(x,y)&&closed2(y,x))a=1;
  for(int x=0;x<3&&b;x++)for(int y=0;y<3&&b;y++)if(x!=y&&!closed3(x,y,x))b=0;
  for(int x=0;x<3&&d;x++)for(int y=0;y<3&&d;y++)if(x!=y){int z=3-x-y;if(!(closed2(x,y)||closed2(y,z)||closed2(x,z)||closed3(x,y,z)))d=0;}
  n1+=a;n2+=a||b;n3+=a||b||d;tot++;}
 printf("pairs of opposite senses: %ld. First condition: %.2f %%. First or second: %.2f %%. One of the three (good_pair): %.2f %%.\n",tot,100.*n1/tot,100.*n2/tot,100.*n3/tot);}
