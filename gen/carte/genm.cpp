// une case : ./genm xc hx yc hy  (centre, demi-cotes)  ->  arbre de pas jusqu'a l'evasion ; ecrit l'arbre dans OUT
#include "arbrem.h"
#include "ecrit.h"
#include "depxy.h"
int main(int nc,char**v){regl();MODE=1;if(getenv("DEV"))DEV=atoi(getenv("DEV"));double xc=strtod(v[1],0),hx=strtod(v[2],0),yc=strtod(v[3],0),hy=strtod(v[4],0);int cp=getenv("CP")?atoi(getenv("CP")):6;Etat E;if(!departXY(xc,hx,yc,hy,E)){printf("{\"ok\":false,\"cause\":\"depart\"}\n");return 0;}
 double gn=0;int r=resout(E,.02,7,2,cp,0,gn);double t[7]={0};if(r>=0){compte(r,t);if(getenv("OUT")){FO=fopen(getenv("OUT"),"w");ecrA(r);fclose(FO);}}
 int k=-1;if(r>=0){int i=r;while(ARB[i].fin==3)i=ARB[i].g;k=ARB[i].dir;}
 printf("{\"ok\":%s,\"k\":%d,\"pas\":%.0f,\"fi\":%.0f,\"co\":%.0f,\"coq\":%.1f,\"t\":%.1f}\n",r>=0?"true":"false",k,t[0],t[4],t[6],t[3],chrono_());}
