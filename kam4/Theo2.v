(* Le theoreme de stabilite, avec les proprietes des changements de variables. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Serie Alg Subst Subst2 Kam1 Kam2 An Germ Jets Jets2 Isq Norm NormB Mots Grando Etape Lineaire Base Forme Forme2 Dev Uni Fin4 Kamap Polar Juge JugeP Theo Reel. Import ListNotations. Open Scope R_scope.
Theorem kam_dir2 (P:vec->vec)(v:nat->nat->nat->R)(V:nat->nat->nat->ob) : AnV P -> (forall X, P (tr X) = P X) -> (forall i m, (i<4)%nat -> (m<20)%nat -> J3 (fun s => P (ray m s) i) (Jt 0 (v 1%nat i m) (v 2%nat i m) (v 3%nat i m))) ->
 (forall k i m, NormB.ro (v k i m) (V k i m)) -> juge V = true ->
 exists e rho, 0<rho /\ bili (Phie v e) /\ bili (Psie v e) /\ forall eps, 0<eps<=rho -> exists c, 0<c /\ forall (Cv:nat->R*R*R) t, recouvre Cv (reste (Pe v P e) eps) -> ser (fun n => snd (Cv n)*snd (Cv n)) t -> c<=t.
Proof. intros HA HT HJ HV T. destruct (kam_dir P v V HA HT HJ HV T) as [e [rho [r0 H]]]. destruct (juge_ok v V HV T) as [[a1 [a2 [a3 [a4 [a5 [a6 a7]]]]]] _]. exists e,rho. split; auto. split. apply bili_Phie; auto. split; auto. apply bili_Psie; auto. Qed.
