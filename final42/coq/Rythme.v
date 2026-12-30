(* Controles sur les entiers : durees des liens, instants, tours complets. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 LienOk3 Controle ControleOk ControleOk2 Cones Cones2 Phys Passage Passage2 Passage3 Passage5 Passage6 Noeuds Chaine Chemins Colle Etoile Unique Morceau Vie Retour.
Import ListNotations. Open Scope R_scope.
Lemma tps14 (L:list pas_t) : forallb (fun p => eqz (pb p) 14%bigZ) L = true -> tpsp L (length L) = IZR (zz (fold_right (fun p s => pa p+s)%bigZ 0%bigZ L))/IZR (2^14).
Proof. induction L as [|p L IH]; intro H. cbn. unfold Rdiv. ring. cbn [forallb] in H. apply andb_prop in H. destruct H as [H1 H2]. cbn [length tpsp fold_right]. rewrite IH by exact H2. unfold hp,hr. apply eqz_ok in H1. change (zz (pb p)) with (zz (pb p)) in H1. rewrite H1. change (zz 14%bigZ) with 14%Z. rewrite BigZ.spec_add,plus_IZR. unfold Rdiv. ring. Qed.
Lemma fz_ok m : b14 m = true -> vr (fz m) = vr (mW m)+duree m.
Proof. intro H. unfold duree. rewrite tps14 by exact H. fold (dz m). assert (E: zz (fz m) = (zz (mW m)+zz (dz m)*2^70)%Z). { unfold fz. rewrite BigZ.spec_add,BigZ.spec_shiftl. change (zz (P-14)%bigZ) with 70%Z. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. }
 assert (U: u56 = IZR (2^70)*IZR (2^14)) by (rewrite <- mult_IZR; reflexivity). unfold vr. rewrite E,plus_IZR,mult_IZR,U. field. split; apply eq_IZR_contrapositive; discriminate. Qed.
Lemma duree_pos m : b14 m = true -> BigZ.ltb 0%bigZ (dz m) = true -> 0<duree m.
Proof. intros H K. unfold duree. rewrite tps14 by exact H. rewrite BigZ.spec_ltb in K. apply Z.ltb_lt in K. unfold dz in K. apply Rdiv_lt_0_compat; apply IZR_lt; [exact K|reflexivity]. Qed.
Section R.
Variable (l:list maillon).
Definition vfin (n:nat) (rv:bool) := let m := nth n l nul in if rv then (-mW m)%bigZ else fz m.
Definition vdeb (n:nat) (rv:bool) := let m := nth n l nul in if rv then (-fz m)%bigZ else mW m.
Definition rythb (n:nat) (rv:bool) (n':nat) (rv':bool) := if Bool.eqb (mI (nth n l nul)) (mI (nth n' l nul)) then eqz (vfin n rv) (vdeb n' rv') else eqz (vfin n rv) UN && eqz (vdeb n' rv') (-UN)%bigZ.
Lemma vr_opp x : vr (-x)%bigZ = -vr x. Proof. unfold vr. rewrite BigZ.spec_opp,opp_IZR. unfold Rdiv. ring. Qed.
Lemma vr_UN : vr UN = 1. Proof. unfold vr. assert (A: zz UN = (2^84)%Z) by (vm_compute; reflexivity). assert (U: u56 = IZR (2^84)) by reflexivity. rewrite A,U. field. apply eq_IZR_contrapositive. discriminate. Qed.
Lemma meme_ph I x : meme (-x-ph I) (-x+ph I).
Proof. destruct I; cbn [ph]. replace (-x-0) with (-x+0) by ring. split; reflexivity. split. replace (-x-PI) with (-x+PI-2*PI) by ring. rewrite <- (cos_period (-x+PI-2*PI) 1). f_equal. cbn [INR]. ring. replace (-x-PI) with (-x+PI-2*PI) by ring. rewrite <- (sin_period (-x+PI-2*PI) 1). f_equal. cbn [INR]. ring. Qed.
Lemma finp_v n a b rv : b14 (nth n l nul) = true -> meme (finp l (Ar n a b rv)) (2*atan (vr (vfin n rv))+ph (mI (nth n l nul))).
Proof. intro H. unfold finp,finph,Ik,Wk,Tk,mm,vfin. cbn [num ret]. destruct rv. rewrite vr_opp,atan_opp. replace (-(2*atan (vr (mW (nth n l nul)))+ph (mI (nth n l nul)))) with (-(2*atan (vr (mW (nth n l nul))))-ph (mI (nth n l nul))) by ring. eapply meme_tr; [apply meme_ph|]. replace (2*-atan (vr (mW (nth n l nul)))) with (-(2*atan (vr (mW (nth n l nul))))) by ring. split; reflexivity. rewrite <- fz_ok by exact H. split; reflexivity. Qed.
Lemma deb_v n a b rv : b14 (nth n l nul) = true -> meme (deb l (Ar n a b rv)) (2*atan (vr (vdeb n rv))+ph (mI (nth n l nul))).
Proof. intro H. unfold deb,debph,Ik,Wk,Tk,mm,vdeb. cbn [num ret]. destruct rv; [|split; reflexivity]. rewrite <- fz_ok by exact H. rewrite vr_opp,atan_opp. replace (-(2*atan (vr (fz (nth n l nul)))+ph (mI (nth n l nul)))) with (-(2*atan (vr (fz (nth n l nul))))-ph (mI (nth n l nul))) by ring. eapply meme_tr; [apply meme_ph|]. replace (2*-atan (vr (fz (nth n l nul)))) with (-(2*atan (vr (fz (nth n l nul))))) by ring. split; reflexivity. Qed.
Theorem rythb_ok n a b rv n' a' b' rv' : b14 (nth n l nul) = true -> b14 (nth n' l nul) = true -> rythb n rv n' rv' = true -> meme (finp l (Ar n a b rv)) (deb l (Ar n' a' b' rv')).
Proof. intros H H' K. eapply meme_tr; [apply finp_v; exact H|]. eapply meme_tr; [|apply meme_sy,deb_v; exact H']. unfold rythb in K. destruct (Bool.eqb (mI (nth n l nul)) (mI (nth n' l nul))) eqn:Q.
 - apply eqb_prop in Q. rewrite Q,(vrz _ _ (eqz_ok _ _ K)). split; reflexivity.
 - apply andb_prop in K. destruct K as [K1 K2]. rewrite (vrz _ _ (eqz_ok _ _ K1)),(vrz _ _ (eqz_ok _ _ K2)),vr_opp,vr_UN,atan_opp,atan_1. destruct (mI (nth n l nul)),(mI (nth n' l nul)); try discriminate; cbn [ph].
   + replace (2*(PI/4)+0) with (2*-(PI/4)+PI) by field. split; reflexivity.
   + split. rewrite <- (cos_period (2*-(PI/4)+0) 1). f_equal. cbn [INR]. field. rewrite <- (sin_period (2*-(PI/4)+0) 1). f_equal. cbn [INR]. field. Qed.
(* combien de tours complets : on compte les passages de la seconde carte a la premiere *)
Definition saut (n n':nat) : nat := if mI (nth n l nul) then 0%nat else if mI (nth n' l nul) then 1%nat else 0%nat.
Definition arc (n:nat) := 2*atan (vr (mW (nth n l nul)))+ph (mI (nth n l nul)).
Lemma arc_s n a b n' : b14 (nth n l nul) = true -> rythb n false n' false = true -> laps l (Ar n a b false) = arc n'-arc n+2*PI*INR (saut n n').
Proof. intros H K. unfold laps,lap,Wk,Tk,mm,arc,saut. cbn [num]. rewrite <- fz_ok by exact H. unfold rythb,vfin,vdeb in K. destruct (Bool.eqb (mI (nth n l nul)) (mI (nth n' l nul))) eqn:Q.
 - apply eqb_prop in Q. rewrite <- (vrz _ _ (eqz_ok _ _ K)). rewrite Q. destruct (mI (nth n' l nul)); cbn [INR]; ring.
 - apply andb_prop in K. destruct K as [K1 K2]. rewrite (vrz _ _ (eqz_ok _ _ K1)),(vrz _ _ (eqz_ok _ _ K2)),vr_opp,vr_UN,atan_opp,atan_1. destruct (mI (nth n l nul)),(mI (nth n' l nul)); try discriminate; cbn [ph INR]; field. Qed.
End R.
