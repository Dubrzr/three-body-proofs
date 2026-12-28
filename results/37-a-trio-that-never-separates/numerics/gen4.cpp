// gen4 : ecrit les etats intermediaires et les developpements aux coupures (memes entiers que Coq), P=400
#include "emul.h"
#include <thread>
#include <chrono>
static Z haut(const Z&x,int g=40){if(x==0)return x;int n=mpz_sizeinbase(x.get_mpz_t(),2);if(n<=g)return x;return sl(sr(x,n-g)+1,n-g);}
static std::string s_(const Z&x){return x<0?"("+x.get_str()+")":x.get_str();}
int main(int nc,char**v){prec(400);int N0=atoi(v[1]),N1=atoi(v[2]),N=atoi(v[3]),pas_=atoi(v[4]);VZ dep=lire("dep400.txt"),pas=lire("lpas.txt");int nd=20,nm=pas.size();
 MZ I(8,VZ(8,Z(0)));for(int i=0;i<8;i++)I[i][i]=Un;Z Y0=1;Y0<<=70;etat s=prepare(dep,I,0,Y0,0);std::vector<dirv> D;for(int i=0;i<nd;i++)D.push_back(ini(s,vect(dirs[i])));
 auto t0=std::chrono::steady_clock::now();FILE*fe=fopen("Etats4_suite.v","w"),*fd_=fopen("Dirs4.v","w");
 fprintf(fd_,"(* Developpements d'ordre 2 et 3 aux coupures, pour les vingt directions (certificat, recalcule par Coq). *)\nFrom Coq Require Import List ZArith. From Bignums Require Import BigZ. Require Import Num Pas2 Pas3 Dep2 Etats2 Fin3. Import ListNotations. Open Scope bigZ_scope.\nDefinition L_0 := map (fun d => ini etat_0 (vect d)) dirs.\nDefinition bx (l:list (BigZ.t*BigZ.t)) := map (fun p => mk Sc (fst p) (snd p)) l.\nDefinition suite (l:list (list (BigZ.t*BigZ.t)*BigZ.t*(list (BigZ.t*BigZ.t)*BigZ.t))) := map2 (fun D x => let '(a,na,(b,nb)) := x in Dv (dw1 D) (dn1 D) (bx a) na (bx b) nb) L_0 l.\n");
 int cp=0;for(int k=0;k<nm;k++){etat t;if(!pas2n(N0,N1,8,s,pas[k],t)){puts("echec");return 1;}VB X0;complet(boite(s),X0);std::vector<dirv> R(nd);bool ok=true;std::vector<std::thread> T;for(int h=0;h<2;h++)T.emplace_back([&,h]{for(int i=h;i<nd;i+=2)if(!pas3(N,12,s,pas[k],t,X0,D[i],R[i]))ok=false;});for(auto&x:T)x.join();if(!ok){puts("echec3");return 1;}s=t;D=R;
  if((k+1)%pas_==0||k+1==nm){cp++;s.X=haut(s.X);s.Y=haut(s.Y);s.z=haut(s.z);
   fprintf(fe,"Definition etat_%d := prepare [%s",cp,s_(s.c[0]).c_str());for(int i=1;i<8;i++)fprintf(fe,"; %s",s_(s.c[i]).c_str());fprintf(fe,"]\n [");for(int i=0;i<8;i++){fprintf(fe,"%s[",i?";\n  ":"");for(int j=0;j<8;j++)fprintf(fe,"%s%s",j?"; ":"",s_(s.B[i][j]).c_str());fprintf(fe,"]");}fprintf(fe,"]\n %s %s %s.\n",s.X.get_str().c_str(),s.Y.get_str().c_str(),s.z.get_str().c_str());fflush(fe);
   fprintf(fd_,"Definition L_%d := suite [",cp);long m2=-9999,m3=-9999;for(int q=0;q<nd;q++){dirv&d=D[q];for(auto w:{&d.w2,&d.w3})for(auto&b:*w){b=mk(b.m,haut(b.e));}d.n2=haut(d.n2);d.n3=haut(d.n3);m2=std::max(m2,lg(mxe(d.w2)));m3=std::max(m3,lg(mxe(d.w3)));
    auto ec=[&](const VB&w){fprintf(fd_,"[");for(int i=0;i<8;i++)fprintf(fd_,"%s(%s,%s)",i?";":"",w[i].m.get_str().c_str(),w[i].e.get_str().c_str());fprintf(fd_,"]");};
    fprintf(fd_,"%s(",q?";\n ":"");ec(d.w2);fprintf(fd_,",%s,(",d.n2.get_str().c_str());ec(d.w3);fprintf(fd_,",%s))",d.n3.get_str().c_str());}fprintf(fd_,"].\n");fflush(fd_);
   printf("coupure %d apres le pas %d (%.0f s) : z %ld rD %ld X %ld Y %ld ; w2 %ld w3 %ld\n",cp,k+1,std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count(),lg(s.z),lg(rD(s)),lg(s.X),lg(s.Y),m2,m3);fflush(stdout);}}
 fclose(fe);FILE*fb=fopen("boites.txt","w");
 for(int i=0;i<nd;i++){VB F;if(!fin3(12,8,s,D[i],F)){puts("echec fin");continue;}printf("direction %d :",i);for(auto&x:F)printf(" [%ld %ld]",lg(x.m),lg(x.e));puts("");for(auto&x:F)gmp_fprintf(fb,"%Zd %Zd\n",x.m.get_mpz_t(),x.e.get_mpz_t());}fclose(fb);fclose(fd_);}
