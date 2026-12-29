// une case dyadique : ./gen2 i a j b  ->  om dans [i,i+1]/2^a, t dans [j,j+1]/2^b ; ecrit l'arbre seul dans OUT
#include "arbre.h"
#include "ecrit.h"
int main(int nc,char**v){regl();double i=atof(v[1]),j=atof(v[3]);int a=atoi(v[2]),b=atoi(v[4]);double o0=ldexp(i,-a),o1=ldexp(i+1,-a),t0=ldexp(j,-b),t1=ldexp(j+1,-b);int cp=getenv("CP")?atoi(getenv("CP")):12;Etat E;if(!depart(1-o1,1-o0,t0,t1,E)){printf("{\"ok\":false,\"dir\":0,\"t\":0}\n");return 0;}
 double gn=0;int r=resout(E,.02,7,2,cp,0,gn);double t[7]={0};if(r>=0){compte(r,t);FO=fopen(getenv("OUT"),"w");ecrA(r);fclose(FO);}
 printf("{\"ok\":%s,\"dir\":%d,\"k\":%zu,\"pas\":%.0f,\"fi\":%.0f,\"bl\":%.0f,\"co\":%.0f,\"coq\":%.1f,\"t\":%.1f}\n",r>=0?"true":"false",ARB[0].fin==3?ARB[0].dir:-1,ARB[0].l.size(),t[0],t[4],t[5],t[6],t[3],chrono_());}
