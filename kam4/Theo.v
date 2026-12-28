(* Resume : une application analytique dont les coefficients, mesures le long de vingt directions, passent le test, garde un ensemble de mesure positive de departs pour toujours. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Serie Alg Subst Subst2 Kam1 Kam2 An Germ Jets Jets2 Isq Norm NormB Mots Grando Etape Lineaire Base Forme Forme2 Dev Uni Fin4 Kamap Polar Juge JugeP. Import ListNotations. Open Scope R_scope.
Theorem kam_dir (P:vec->vec)(v:nat->nat->nat->R)(V:nat->nat->nat->ob) : AnV P -> (forall X, P (tr X) = P X) -> (forall i m, (i<4)%nat -> (m<20)%nat -> J3 (fun s => P (ray m s) i) (Jt 0 (v 1%nat i m) (v 2%nat i m) (v 3%nat i m))) ->
 (forall k i m, NormB.ro (v k i m) (V k i m)) -> juge V = true ->
 exists e rho, 0<rho /\ forall eps, 0<eps<=rho -> exists c, 0<c /\ forall (Cv:nat->R*R*R) t, recouvre Cv (reste (Pe v P e) eps) -> ser (fun n => snd (Cv n)*snd (Cv n)) t -> c<=t.
Proof. intros HA HT HJ HV T. destruct (juge_ok v V HV T) as [[a1 [a2 [a3 [a4 [a5 [a6 a7]]]]]] [b2 [b3 [b4 b5]]]]. apply kam_P; auto. exact (dev_dir P v HA HT HJ). Qed.
Print Assumptions kam_dir.
