#pragma once
// ecriture des certificats pour Coq
static FILE*FO;static void ecrZ(long z){fprintf(FO,z<0?"(%ld)":"%ld",z);}
static int IDX(const int*e){int d=0;for(int v=0;v<NV;v++)d+=e[v];if(d>DM)return -1;for(int k=NCO[d];k<NCO[d+1];k++){bool ok=true;for(int v=0;v<NV;v++)ok&=EX[k][v]==e[v];if(ok)return k;}return -1;}
// polynome imbrique : liste selon les puissances de la derniere variable ; coefficients * 2^b
static void ecrP(const TM&p,int b,int v,int*e,int r){if(v<0){ecrZ(lround(ldexp(p.c[IDX(e)],b)));return;}fprintf(FO,"[");for(int a=0;a<=r;a++){if(a)fprintf(FO,";");e[v]=a;ecrP(p,b,v-1,e,r-a);}e[v]=0;fprintf(FO,"]");}
static void ecrC(const Cert&C){int ex;double m=frexp(C.h,&ex);long a=(long)ldexp(m,24);int b=24-ex;while(a%2==0&&b>0){a/=2;b--;}while(b<0){a*=2;b++;}fprintf(FO,"Ce%d %ld %d [",NV,a,b);for(size_t n=0;n<C.d1.size();n++)fprintf(FO,"%s%d%%nat",n?";":"",C.d1[n]);fprintf(FO,"] [");for(size_t n=0;n<C.d2.size();n++)fprintf(FO,"%s%d%%nat",n?";":"",C.d2[n]);fprintf(FO,"] %d %d %d %d ",C.D,C.DL,C.D2,C.k);int e[NV]={0};ecrP(C.s,24,NV-1,e,C.s.d);}
static void ecrA(int i){const Noeud&n=ARB[i];for(auto&c:n.l){fprintf(FO,"Pa (");ecrC(c);fprintf(FO,") (");}if(n.fin==1)fprintf(FO,"Fi");else if(n.fin==2)fprintf(FO,"Bl");else{fprintf(FO,"Co %d (",n.dir);ecrA(n.g);fprintf(FO,") (");ecrA(n.d);fprintf(FO,")");}for(size_t k=0;k<n.l.size();k++)fprintf(FO,")");}
static void ecrF(const char*nom,int r){FO=fopen(nom,"w");fprintf(FO,"From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas. Import ListNotations. Open Scope bigZ_scope.\nDefinition arb : arbre %d := ",NV);ecrA(r);fprintf(FO,".\n");fclose(FO);}
