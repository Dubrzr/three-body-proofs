(* Le long d'un mouvement connu : la position a l'arrivee depend analytiquement du depart, et les mouvements voisins restent voisins. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool ClassicalChoice ClassicalDescription. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5. Require Import Serie Alg Subst Subst2 An Germ FlotA. Import ListNotations. Open Scope R_scope.
Section Ref.
Variables (d:nat)(p:list op)(out:nat->nat). Hypotheses (Op:okp d p)(Oo:forall i, (i<d)%nat -> (out i<length p+d)%nat).
Notation sol := (sol d p out). Notation eqn := (eqn d).
Definition AnE (y:vec->env R) := forall i s, (i<d)%nat -> An (fun X => y X i s).
Lemma AnE_pt y : AnE y -> exists r, 0<r /\ forall r', 0<r'<=r -> forall i s, (i<d)%nat -> bp r' (res r' (fun X => y X i s)) (Rabs (y z0 i s)+1).
Proof. intro H. destruct (An_fin d (fun i X => y X i false) 1) as [r1 [p1 q1]]; [intros; now apply H|lra|]. destruct (An_fin d (fun i X => y X i true) 1) as [r2 [p2 q2]]; [intros; now apply H|lra|].
 exists (Rmin r1 r2). split. now apply Rmin_glb_lt. pose proof (Rmin_l r1 r2). pose proof (Rmin_r r1 r2). intros r' [a b] i [|] Hi. apply q2; auto. lra. apply q1; auto. lra. Qed.
Lemma eqn_sym a b : eqn a b -> eqn b a. Proof. intros H i s Hi. symmetry. now apply H. Qed.
Lemma eqn_tr a b c : eqn a b -> eqn b c -> eqn a c. Proof. intros H K i s Hi. rewrite H by auto. now apply K. Qed.
Variables (Zr:R->env R)(T e0:R). Hypotheses (T0:0<=T)(e00:0<e0)(HZ:sol Zr (-e0) (T+e0)).
Variable M : R. Hypotheses (M1:1<=M)(HM:forall t, 0<=t<=T -> brn d (Zr t) (M-1)).
Notation h := (pasA p M).
Lemma h0 : 0<h. Proof. now apply pasA0. Qed.
Lemma pas_an (y:vec->env R) t0 ep : AnE y -> 0<=t0<=T -> eqn (y z0) (Zr t0) -> 0<ep -> exists r (z:vec->R->env R), 0<r /\ (forall X, bv X r -> sol (z X) (-h) h /\ eqn (z X 0) (y X)) /\
 (forall t, 0<=t<=h/2 -> t0+t<=T -> AnE (fun X => z X t) /\ eqn (z z0 t) (Zr (t0+t)) /\ forall X i s, bv X r -> (i<d)%nat -> Rabs (z X t i s-Zr (t0+t) i s)<=ep).
Proof. intros Hy Ht E Hep. pose proof h0 as hp. destruct (AnE_pt y Hy) as [r [r0 Hr]]. pose proof (bp_calg r (Rlt_le _ _ r0)) as A. assert (Bx: forall i s, (i<d)%nat -> bp r (fun q => y (proj1_sig q) i s) M). { intros i s Hi. eapply (b_le A); [|exact (Hr r (conj r0 (Rle_refl r)) i s Hi)]. rewrite (E i s Hi). pose proof (HM t0 Ht i s Hi). lra. }
 destruct (flot_loc d p out M Op Oo M1 A (fun q => y (proj1_sig q)) Bx) as [z [z1 [z2 z3]]].
 set (z' := fun (X:vec) => match excluded_middle_informative (bv X r) with left B => z (exist _ X B) | right _ => fun _ _ _ => 0 end).
 assert (P1: forall X, bv X r -> exists B:bv X r, z' X = z (exist _ X B)). { intros X B. unfold z'. destruct (excluded_middle_informative (bv X r)) as [B'|N]; [now exists B'|contradiction]. }
 assert (P2: forall t i s, -h<t<h -> (i<d)%nat -> bp r (res r (fun X => z' X t i s)) (2*M)). { intros t i s Ht' Hi. destruct (z3 t i s Ht' Hi) as [sr [W [w1 [w2 w3]]]]. exists sr,W. split; auto. split; auto. intros [X B]. unfold res. cbn [proj1_sig]. destruct (P1 X B) as [B' ->]. apply (w3 (exist _ X B')). }
 set (r' := Rmin r (ep*r/(2*M))). assert (q1: 0<ep*r/(2*M)) by (apply Rdiv_lt_0_compat; [now apply Rmult_lt_0_compat|lra]). assert (r1: 0<r') by (now apply Rmin_glb_lt). assert (r2: r'<=r) by apply Rmin_l. assert (r3: r'/r*(2*M)<=ep). { apply Rle_trans with (ep*r/(2*M)/r*(2*M)); [|right; field; lra]. apply Rmult_le_compat_r. lra. apply Rmult_le_compat_r. now apply Rlt_le,Rinv_0_lt_compat. apply Rmin_r. }
 exists r',z'. split; auto. split.
 - intros X B. destruct (P1 X (bv_le X r' r r2 B)) as [B' ->]. split. apply z1. exact (z2 (exist _ X B')).
 - intros t Ht1 Ht2. assert (Hth: -h<t<h) by lra. assert (Zz: eqn (z' z0 t) (Zr (t0+t))). { destruct (P1 z0 (bvz r (Rlt_le _ _ r0))) as [B ->]. set (m := Rmin h e0). assert (m0: 0<m) by now apply Rmin_glb_lt. assert (mh: m<=h) by apply Rmin_l. assert (me: m<=e0) by apply Rmin_r.
     assert (S2: sol (fun u => Zr (u-(-t0))) (-e0-t0) (T+e0-t0)). { apply (sol_inc d p out _ (-e0+(-t0)) (T+e0+(-t0))); try lra. now apply sol_dec. }
     set (b := Rmin h (T+e0-t0)). assert (b1: t<b) by (apply Rmin_glb_lt; lra). pose proof (Rmin_l h (T+e0-t0)) as b2. pose proof (Rmin_r h (T+e0-t0)) as b3. fold b in b2,b3.
     pose proof (unicite d p out Op Oo (z (exist _ z0 B)) (fun u => Zr (u-(-t0))) (-m) b 0) as U. assert (Q: eqn (z (exist _ z0 B) t) (Zr (t-(-t0)))). { apply U; try lra. apply (sol_inc d p out _ (-h) h); try lra. apply z1. apply (sol_inc d p out _ (-e0-t0) (T+e0-t0)); try lra. exact S2. eapply eqn_tr; [exact (z2 (exist _ z0 B))|]. replace (0-(-t0)) with t0 by ring. exact E. }
     replace (t0+t) with (t-(-t0)) by ring. exact Q. }
   split; [|split]; auto.
   + intros i s Hi. exists r,(2*M). split; auto.
   + intros X i s B Hi. rewrite <- (Zz i s Hi). eapply Rle_trans; [|exact r3]. exact (bp_var0 r r' (fun X => z' X t i s) (2*M) X (conj r1 r2) (P2 t i s Hth Hi) B). Qed.
Variable x0 : vec->env R. Hypotheses (Hx:AnE x0)(Ex:eqn (x0 z0) (Zr 0)).
Definition bon (t:R) (ep:R) := exists r (z:vec->R->env R) (y:vec->env R) eta, 0<r /\ 0<eta /\ AnE y /\ eqn (y z0) (Zr t) /\ forall X, bv X r -> sol (z X) (-eta) (t+eta) /\ eqn (z X 0) (x0 X) /\ eqn (z X t) (y X) /\ forall u i s, 0<=u<=t -> (i<d)%nat -> Rabs (z X u i s-Zr u i s)<=ep.
Lemma bon0 ep : 0<ep -> bon 0 ep.
Proof. intro Hep. pose proof h0 as hp. destruct (pas_an x0 0 ep Hx ltac:(lra) Ex Hep) as [r [z [r0 [H1 H2]]]]. destruct (H2 0 ltac:(lra) ltac:(lra)) as [_ [_ H3]]. exists r,z,x0,h. split; auto. split; auto. split; auto. split; auto. intros X B. destruct (H1 X B) as [a b]. split. now rewrite Rplus_0_l. split; auto. split; auto. intros u i s Hu Hi. replace u with 0 by lra. pose proof (H3 X i s B Hi) as Q. now rewrite Rplus_0_l in Q. Qed.
Lemma bonS t dt ep : 0<=t -> 0<=dt<=h/2 -> t+dt<=T -> 0<ep -> bon t ep -> bon (t+dt) ep.
Proof. intros H0 Hd HT Hep [r [z [y [eta [r0 [e1 [Hy [Ey H]]]]]]]]. pose proof h0 as hp. destruct (pas_an y t ep Hy ltac:(lra) Ey Hep) as [r' [z' [r0' [H1 H2]]]]. destruct (H2 dt Hd HT) as [K1 [K2 _]].
 set (eta' := Rmin eta (h/2)). assert (e2: 0<eta') by (apply Rmin_glb_lt; lra). pose proof (Rmin_l eta (h/2)) as e3. pose proof (Rmin_r eta (h/2)) as e4. fold eta' in e3,e4.
 exists (Rmin r r'),(fun X u => if Rle_dec u t then z X u else z' X (u-t)),(fun X => z' X dt),eta'. split. now apply Rmin_glb_lt. split; auto. split; auto. split; auto.
 intros X B. assert (B1: bv X r) by (apply (bv_le X (Rmin r r')); auto; apply Rmin_l). assert (B2: bv X r') by (apply (bv_le X (Rmin r r')); auto; apply Rmin_r). destruct (H X B1) as [a1 [a2 [a3 a4]]]. destruct (H1 X B2) as [b1 b2].
 assert (S: sol (fun u => if Rle_dec u t then z X u else z' X (u-t)) (-eta') (t+dt+eta')). { apply (colle_sol d p out Op Oo (z X) (fun u => z' X (u-t)) t (-eta') (t+dt+eta') eta'); auto; try lra. apply (sol_inc d p out _ (-eta) (t+eta)); auto; lra. apply (sol_inc d p out _ (-h+t) (h+t)); try lra. now apply sol_dec. replace (t-t) with 0 by ring. eapply eqn_tr; [exact a3|]. now apply eqn_sym. }
 split; auto. split; [|split].
 - destruct (Rle_dec 0 t); [exact a2|lra].
 - destruct (Rle_dec (t+dt) t). replace dt with 0 by lra. replace (t+0) with t by ring. eapply eqn_tr; [exact a3|]. now apply eqn_sym. replace (t+dt-t) with dt by ring. intros i s _. reflexivity.
 - intros u i s Hu Hi. destruct (Rle_dec u t). apply a4; auto. lra. destruct (H2 (u-t) ltac:(lra) ltac:(lra)) as [_ [_ K3]]. pose proof (K3 X i s B2 Hi) as Q. now replace (t+(u-t)) with u in Q by ring. Qed.
Theorem bonT ep : 0<ep -> bon T ep.
Proof. intro Hep. pose proof h0 as hp. destruct (INR_unbounded (T/(h/2))) as [N HN]. set (N' := S N). assert (n1: 0<INR N') by (apply lt_0_INR; unfold N'; lia). set (dt := T/INR N'). assert (dt0: 0<=dt) by (apply Rle_mult_inv_pos; auto). assert (dt1: dt<=h/2). { unfold dt. apply Rmult_le_reg_r with (INR N'); auto. replace (T/INR N'*INR N') with T by (field; lra). assert (T/(h/2)<INR N') by (unfold N'; rewrite S_INR; lra). apply Rmult_lt_compat_r with (r := h/2) in H; [|lra]. replace (T/(h/2)*(h/2)) with T in H by (field; lra). lra. }
 assert (I: forall n, (n<=N')%nat -> bon (INR n*dt) ep). { induction n as [|n IH]; intro Hn. cbn [INR]. rewrite Rmult_0_l. now apply bon0. rewrite S_INR. replace ((INR n+1)*dt) with (INR n*dt+dt) by ring. pose proof (pos_INR n). apply bonS; auto. now apply Rmult_le_pos. replace (INR n*dt+dt) with (INR (S n)*dt) by (rewrite S_INR; ring). replace T with (INR N'*dt) by (unfold dt; field; lra). apply Rmult_le_compat_r; auto. now apply le_INR. apply IH. lia. }
 pose proof (I N' (le_n _)) as Q. replace (INR N'*dt) with T in Q by (unfold dt; field; lra). exact Q. Qed.
End Ref.
Theorem flot_an d p out (Op:okp d p) (Oo:forall i, (i<d)%nat -> (out i<length p+d)%nat) Zr T e0 x0 ep : 0<=T -> 0<e0 -> sol d p out Zr (-e0) (T+e0) -> AnE d x0 -> eqn d (x0 z0) (Zr 0) -> 0<ep -> bon d p out Zr x0 T ep.
Proof. intros T0 e00 HZ Hx Ex Hep. destruct (majn d Zr 0 T T0) as [M0 [m0 HM]]. { intros t i s Ht Hi. apply (ex_derive_continuous (fun t => Zr t i s)). eexists. apply HZ; auto. lra. }
 apply (bonT d p out Op Oo Zr T e0 T0 e00 HZ (M0+1)); auto. lra. intros t Ht i s Hi. replace (M0+1-1) with M0 by ring. now apply HM. Qed.
