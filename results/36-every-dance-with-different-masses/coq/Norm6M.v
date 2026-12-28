(* Resultat VI : symetries des trois masses egales (echanges de corps, rotations, renversement du temps), conservations, forme normale d'un alignement. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import SuiteM FlotM ArcM BoutsM SymM Code6M Depart6M Vol6M Appli6M.
Import ListNotations. Open Scope R_scope.
Definition ng (o:co) (x:R) := match o with CG => x | _ => -x end.
(* pm 1 : le corps 3 prend le nom 1 et reciproquement ; pm 2 : 3 et 2 ; pm 3 : 1 et 2 *)
Definition pm (k:nat) (y:etat) : etat := match k with
 | 1%nat => fun p o => match p with A3 => ng o (y A3 o) | A2 => y A1 o | A1 => y A2 o end
 | 2%nat => fun p o => match p with A3 => ng o (y A2 o) | A2 => ng o (y A3 o) | A1 => ng o (y A1 o) end
 | 3%nat => fun p o => match p with A3 => y A1 o | A2 => ng o (y A2 o) | A1 => y A3 o end
 | _ => y end.
(* renversement du temps, demi-tour, et echange des corps 1 et 2 *)
Definition ren (y:etat) : etat := fun p o => match p with
 | A3 => match o with CX|CY => -y A1 o | _ => y A1 o end | A1 => match o with CX|CY => -y A3 o | _ => y A3 o end | A2 => match o with CU|CV => -y A2 o | _ => y A2 o end end.
Definition RR (w:v4) : v4 := fun i => match i with K1 => w K2 | K2 => w K1 | K3 => -w K4 | K4 => -w K3 end.
Definition tau (k j:nat) : nat := match k with 1%nat => match j with 1%nat => 3%nat | 3%nat => 1%nat | _ => j end | 2%nat => match j with 2%nat => 3%nat | 3%nat => 2%nat | _ => j end | 3%nat => match j with 1%nat => 2%nat | 2%nat => 1%nat | _ => j end | _ => j end.
(* type du vol renverse *)
Definition rk (k:nat) : nat := match k with 1%nat => 2%nat | 2%nat => 1%nat | _ => k end.
Lemma rk_rk k : rk (rk k) = k. Proof. destruct k as [|[|[|k]]]; reflexivity. Qed.
(* les poids suivent les noms *)
Definition pms (k:nat) (mu:ms) : ms := match k with 1%nat => Poids (m3 mu) (m2 mu) (m1 mu) | 2%nat => Poids (m1 mu) (m3 mu) (m2 mu) | 3%nat => Poids (m2 mu) (m1 mu) (m3 mu) | _ => mu end.
Definition rms (mu:ms) : ms := Poids (m2 mu) (m1 mu) (m3 mu).
Lemma pms_pms k mu : pms k (pms k mu) = mu. Proof. destruct mu. destruct k as [|[|[|[|k]]]]; reflexivity. Qed.
Lemma rms_rms mu : rms (rms mu) = mu. Proof. destruct mu. reflexivity. Qed.
Lemma pos_pms k mu : pos_ms mu -> pos_ms (pms k mu). Proof. intros [a [b c]]. destruct k as [|[|[|[|k]]]]; unfold pos_ms; cbn [pms m1 m2 m3]; auto. Qed.
Lemma pos_rms mu : pos_ms mu -> pos_ms (rms mu). Proof. intros [a [b c]]. unfold pos_ms,rms; cbn [m1 m2 m3]; auto. Qed.
Definition lt2 (k:nat) := k = 1%nat \/ k = 2%nat \/ k = 3%nat.
Lemma rms_pms k mu : lt2 k -> pms (rk k) (rms (pms k mu)) = rms mu. Proof. intros [->|[->| ->]]; reflexivity. Qed.
Lemma lt2_rk k : lt2 k -> lt2 (rk k). Proof. intros [->|[->| ->]]; unfold lt2; simpl; auto. Qed.
Ltac et := apply etat_ext; intros [| |] [| | | |].
Lemma pm_pm k y : pm k (pm k y) = y. Proof. destruct k as [|[|[|[|k]]]]; auto; et; unfold pm,ng; ring. Qed.
Lemma pm_rot k c s y : pm k (rot c s y) = rot c s (pm k y). Proof. destruct k as [|[|[|[|k]]]]; auto; et; unfold pm,ng,rot; ring. Qed.
Lemma ren_ren y : ren (ren y) = y. Proof. et; unfold ren; ring. Qed.
Lemma ren_rot c s y : ren (rot c s y) = rot c s (ren y). Proof. et; unfold ren,rot; ring. Qed.
Lemma ren_pm k y : lt2 k -> ren (pm k y) = pm (rk k) (ren y). Proof. intros [->|[->| ->]]; cbn [rk]; et; unfold ren,pm,ng; ring. Qed.
Lemma RR_RR w : RR (RR w) = w. Proof. apply functional_extensionality. intros [| | |]; unfold RR; ring. Qed.
Lemma bon_pm k y : bon y -> bon (pm k y).
Proof. intros [H [h1 [h2 [h3 h4]]]]. destruct k as [|[|[|[|k]]]]; try (split; auto; fail).
 - split; [|unfold pm,ng; repeat split; lra]. intros [| |]; unfold pm,ng; split; try apply H. replace (y A3 CG^2*((-y A3 CX)^2+(-y A3 CY)^2)) with (y A3 CG^2*(y A3 CX^2+y A3 CY^2)) by ring. apply H.
 - split; [|unfold pm,ng; repeat split; lra]. intros [| |]; unfold pm,ng; split; try apply H.
   replace (y A2 CG^2*((-y A2 CX)^2+(-y A2 CY)^2)) with (y A2 CG^2*(y A2 CX^2+y A2 CY^2)) by ring. apply H. replace (y A3 CG^2*((-y A3 CX)^2+(-y A3 CY)^2)) with (y A3 CG^2*(y A3 CX^2+y A3 CY^2)) by ring. apply H. replace (y A1 CG^2*((-y A1 CX)^2+(-y A1 CY)^2)) with (y A1 CG^2*(y A1 CX^2+y A1 CY^2)) by ring. apply H.
 - split; [|unfold pm,ng; repeat split; lra]. intros [| |]; unfold pm,ng; split; try apply H. replace (y A2 CG^2*((-y A2 CX)^2+(-y A2 CY)^2)) with (y A2 CG^2*(y A2 CX^2+y A2 CY^2)) by ring. apply H. Qed.
Lemma bon_ren y : bon y -> bon (ren y).
Proof. intros [H [h1 [h2 [h3 h4]]]]. split; [|unfold ren; repeat split; lra]. intros [| |]; unfold ren; split; try apply H.
 replace (y A1 CG^2*((-y A1 CX)^2+(-y A1 CY)^2)) with (y A1 CG^2*(y A1 CX^2+y A1 CY^2)) by ring. apply H. replace (y A3 CG^2*((-y A3 CX)^2+(-y A3 CY)^2)) with (y A3 CG^2*(y A3 CX^2+y A3 CY^2)) by ring. apply H. Qed.
Lemma aire_pm k y : lt2 k -> bon y -> aire (pm k y) = -aire y. Proof. intros [->|[->| ->]] [_ [h1 [h2 _]]]; unfold aire,pm,ng; rewrite ?h1,?h2; ring. Qed.
Lemma daire_pm k y : lt2 k -> bon y -> daire (pm k y) = -daire y. Proof. intros [->|[->| ->]] [_ [h1 [h2 [h3 h4]]]]; unfold daire,pm,ng; rewrite ?h1,?h2,?h3,?h4; ring. Qed.
Lemma aire_ren y : bon y -> aire (ren y) = -aire y. Proof. intros [_ [h1 [h2 _]]]; unfold aire,ren; rewrite ?h1,?h2; ring. Qed.
Lemma typ_pm k j y : lt2 k -> bon y -> typ j y -> typ (tau k j) (pm k y).
Proof. intros Hk B [H K]. pose proof (aire_pm k y Hk B) as E. split. rewrite E,H. ring. destruct Hk as [->|[->| ->]]; destruct j as [|[|[|[|j]]]]; try contradiction; cbn [tau]; unfold ps,pm,ng in *; lra. Qed.
Lemma champ_pm mu k y : bon y -> champ (pms k mu) (pm k y) = pm k (champ mu y).
Proof. intros [_ [h1 [h2 _]]]. destruct k as [|[|[|[|k]]]]; auto; et; unfold champ,pm,ng,sg,cr; cbn [pms m1 m2 m3]; rewrite ?h1,?h2; field. Qed.
Lemma sol_pm mu k f A B : sol mu f A B -> sol (pms k mu) (fun t => pm k (f t)) A B.
Proof. intros H t Ht. destruct (H t Ht) as [B0 D]. split. now apply bon_pm. intros p o. rewrite champ_pm by auto. pose proof (fun p => D p o) as D'. pose proof (fun p => is_derive_opp _ _ _ (D' p)) as D2.
 destruct k as [|[|[|[|k]]]]; try apply D'; destruct p,o; unfold pm,ng; first [apply D'|apply (D2 A3)|apply (D2 A2)|apply (D2 A1)]. Qed.
Definition dren (y:etat) : etat := fun p o => match p with A3 => match o with CX|CY => y A1 o | _ => -y A1 o end | A1 => match o with CX|CY => y A3 o | _ => -y A3 o end | A2 => match o with CU|CV => y A2 o | _ => -y A2 o end end.
Lemma champ_ren mu y : bon y -> champ (rms mu) (ren y) = dren (champ mu y).
Proof. intros [_ [h1 [h2 _]]]. et; unfold champ,ren,dren,sg,cr; cbn [rms m1 m2 m3]; rewrite ?h1,?h2; field. Qed.
Lemma sol_ren mu f A B : sol mu f A B -> sol (rms mu) (fun t => ren (f (-t))) (-B) (-A).
Proof. intros H t Ht. destruct (H (-t) ltac:(lra)) as [B0 D]. split. now apply bon_ren. intros p o. rewrite champ_ren by auto.
 assert (M: forall p, is_derive (fun t => f (-t) p o) t (-champ mu (f (-t)) p o)). { intros q. evar_last. apply (is_derive_comp (fun t => f t q o) (fun t => -t)). apply D. auto_derive. exact I. reflexivity. unfold scal; simpl; unfold mult; simpl. ring. }
 assert (M2: forall p, is_derive (fun t => -f (-t) p o) t (champ mu (f (-t)) p o)). { intro q. evar_last. apply (is_derive_opp _ _ _ (M q)). unfold opp; simpl. ring. }
 destruct p,o; unfold ren,dren; first [apply M|apply M2]. Qed.
Section Mu.
Variable mu : ms.
Lemma r_p12 : p12 (rms mu) = p12 mu. Proof. unfold p12,rms; cbn. ring. Qed. Lemma r_p13 : p13 (rms mu) = p23 mu. Proof. reflexivity. Qed. Lemma r_p23 : p23 (rms mu) = p13 mu. Proof. reflexivity. Qed.
Lemma r_pq : pq (rms mu) = ps_ mu. Proof. unfold pq,ps_. now rewrite r_p12,r_p23. Qed. Lemma r_ps : ps_ (rms mu) = pq mu. Proof. unfold pq,ps_. now rewrite r_p12,r_p13. Qed.
Lemma r_ph : ph (rms mu) = ph mu. Proof. unfold ph,tot,rms; cbn. f_equal. ring. Qed. Lemma r_pe : pe (rms mu) = pe mu. Proof. unfold pe,rms; cbn. unfold Rdiv. do 2 f_equal. ring. Qed.
Lemma gam_RR w : gam (rms mu) (RR w) = gam mu w.
Proof. unfold gam. rewrite r_pe. f_equal. unfold nu6,g12,ra,rb. rewrite r_p12,r_p13,r_p23,r_ph. unfold RR. rewrite (Rplus_comm (/w K2)). f_equal. ring. f_equal. unfold dD. rewrite r_ps,r_pq,r_p12. ring. Qed.
Lemma ren_S6 w : ren (S6 mu w) = S6 (rms mu) (RR w).
Proof. assert (C: cc (rms mu) (RR w) = cc mu w) by (unfold cc; now rewrite gam_RR). assert (Ra: ra (RR w) = -rb w) by (unfold ra,rb,RR; ring). assert (Rb: rb (RR w) = -ra w) by (unfold ra,rb,RR; ring). assert (G: g12 (RR w) = g12 w) by (unfold g12,RR; f_equal; ring).
 et; unfold ren; cbn [S6]; rewrite ?C,?Ra,?Rb,?G,?r_ps,?r_pq,?r_p12; unfold RR; ring. Qed.
End Mu.
