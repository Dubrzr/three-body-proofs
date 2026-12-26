(* Justesse du calcul d'une case (suite) : l'enchainement des pas, le dernier pas, l'etat de depart. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Val Ech Point2 Repere Pasok Pasok3 Coupe Depart ProgH Huit1 Huit2 Huit3. Import ListNotations. Open Scope R_scope.
Lemma nth_map_t0 (f:t3->t3) l i : (i<length l)%nat -> nth i (map f l) t0 = f (nth i l t0).
Proof. intro H. rewrite (nth_indep _ t0 (f t0)) by (rewrite map_length; exact H). apply map_nth. Qed.
Section C.
Variables (z:R->vec)(A B T u0 u1:R). Hypotheses (Sz:solh z A B)(A0:A<0)(HT:T<B)(b0:Rabs u0<=1)(b1:Rabs u1<=1).
Hypothesis Z1 : dpR (z T) = 0.
Notation Inv := (Inv z u0 u1).
Lemma couvre2 : couvre deux.
Proof. intros th H. destruct (Rle_dec th (1/2)). exists (0,8)%bigZ. 2: exists (8,16)%bigZ. all: split; [cbn; auto|]; cbn [fst snd]; change (iz 0%bigZ) with 0; change (iz 8%bigZ) with 8; change (iz 16%bigZ) with 16; lra. Qed.
Lemma couvre5 : couvre cinq.
Proof. intros th H. destruct (Rle_dec th (1/2)). exists (0,8)%bigZ. 2: destruct (Rle_dec th (3/4)). 2: exists (8,12)%bigZ. 3: destruct (Rle_dec th (7/8)). 3: exists (12,14)%bigZ. 4: destruct (Rle_dec th (15/16)). 4: exists (14,15)%bigZ. 5: exists (15,16)%bigZ.
 all: split; [cbn; auto 7|]; cbn [fst snd]; change (iz 0%bigZ) with 0; change (iz 8%bigZ) with 8; change (iz 12%bigZ) with 12; change (iz 14%bigZ) with 14; change (iz 15%bigZ) with 15; change (iz 16%bigZ) with 16; lra. Qed.
Lemma tro_inv D s X : Inv s X -> Inv s (map (tro D) X).
Proof. intros [L I]. split. now rewrite map_length. intros u2 H2 i Hi. rewrite nth_map_t0 by (rewrite L; exact Hi). apply (d_tro _ (U3_b u0 u1 u2 b0 b1 H2)). now apply I. Qed.
Lemma suite_ok l : forall X X' s, 0<=s<T -> Inv s X -> suite l X = Some X' -> exists s', s<=s'<T /\ Inv s' X'.
Proof. induction l as [|c l IH]; intros X X' s Hs I E; cbn [suite] in E. injection E as <-. exists s. split; [lra|exact I].
 destruct (ser c X) as [[V w]|] eqn:Se; [|discriminate]. destruct (bonpas c) eqn:Bp; [|discriminate]. destruct (bonS (fin (sS c) 0%bigZ)) eqn:BS; [|discriminate]. cbn [andb] in E. destruct (monte (sD c) (fin (sS c) 0%bigZ) V w deux) eqn:M; [|discriminate].
 pose proof (hc0 c Bp) as h0. set (h := hc c) in *. set (si := si0 u0 u1 c). assert (HS: forall u2, Rabs u2<=1 -> Poly2.dans (U3 u0 u1 u2) si (fin (sS c) 0%bigZ)) by (intros u2 H2; exact (dS u0 u1 c Bp u2 H2)).
 assert (Hsi: 0<si<1) by (apply (bonS_ok u0 u1 b0 b1 (fin (sS c) 0%bigZ)); auto; apply HS; rewrite Rabs_R0; lra).
 destruct (Rlt_dec (s+h*si) T) as [lt|ge].
 - destruct (IH (map (tro (sD c)) (vals (sD c) (fin (sS c) 0%bigZ) V w)) X' (s+h*si)) as [s' [H1 H2]]; auto. split; [|lra]. assert (0<=h*si) by (apply Rmult_le_pos; lra). lra.
   apply tro_inv. split. unfold vals. now rewrite map_length,seq_length. intros u2 H2. apply (lecture z A B u0 u1 Sz A0 b0 b1 c X V w s Bp Se I ltac:(lra) (sD c) u2 si); auto; fold h; lra. exists s'. split; [|exact H2]. assert (0<=h*si) by (apply Rmult_le_pos; lra). lra.
 - exfalso. assert (hs: 0<h*si) by (apply Rmult_lt_0_compat; lra). set (th := (T-s)/(h*si)). assert (Hth: 0<=th<=1). { unfold th. split. apply Rle_mult_inv_pos; lra. apply (Rmult_le_reg_r (h*si)); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
   assert (Et: s+h*(si*th) = T) by (unfold th; field; split; lra). pose proof (monte_ok z A B u0 u1 Sz A0 b0 b1 c X V w s Bp Se I ltac:(lra) (sD c) _ si deux HS Hsi M couvre2 th Hth) as Q. fold h in Q. rewrite Et in Q. specialize (Q HT). lra. Qed.
Hypothesis NEG : forall t, 0<=t<T -> ~dpR (z t)<0.
Hypothesis SYM : cotesym (z T).
Lemma dernier_ok c ep X s : 0<=s<T -> Inv s X -> dernier c ep X = true -> False.
Proof. intros Hs I E. unfold dernier in E. destruct (ser c X) as [[V w]|] eqn:Se; [|discriminate]. cbv zeta in E.
 apply andb_true_iff in E as [E Ex]. apply andb_true_iff in E as [E Ng]. apply andb_true_iff in E as [E Mo]. apply andb_true_iff in E as [E Ep]. apply andb_true_iff in E as [E Bb]. apply andb_true_iff in E as [E Bpl]. apply andb_true_iff in E as [Bp Bm].
 pose proof (hc0 c Bp) as h0. set (h := hc c) in *. set (si := si0 u0 u1 c). set (e := iz ep/Poly.u1). pose proof u1p as Up. assert (e0: 0<e). { rewrite BigZ.spec_ltb in Ep. apply Z.ltb_lt in Ep. apply IZR_lt in Ep. unfold e. apply Rdiv_lt_0_compat; auto. }
 assert (HS: forall u2, Rabs u2<=1 -> Poly2.dans (U3 u0 u1 u2) si (fin (sS c) 0%bigZ)) by (intros u2 H2; exact (dS u0 u1 c Bp u2 H2)). set (S := fin (sS c) 0%bigZ) in *.
 assert (HM: forall u2, Rabs u2<=1 -> Poly2.dans (U3 u0 u1 u2) (si-e) (tsu S (cst ep))) by (intros u2 H2; apply d_su; [now apply HS|apply d_cst]).
 assert (HP: forall u2, Rabs u2<=1 -> Poly2.dans (U3 u0 u1 u2) (si+e) (tad S (cst ep))) by (intros u2 H2; apply d_ad; [now apply HS|apply d_cst]).
 assert (HB: forall u2, Rabs u2<=1 -> Poly2.dans (U3 u0 u1 u2) (si+e*u2) (tad S (fin (pvar 3 2 ep) 0%bigZ))). { intros u2 H2. apply d_ad; [now apply HS|]. eapply d_eq. apply d_fin. rewrite val_var by lia. unfold U3,e. field. lra. }
 assert (z0b: Rabs 0<=1) by (rewrite Rabs_R0; lra).
 assert (Sm: 0<si-e<1) by (apply (bonS_ok u0 u1 b0 b1 _ _ Bm); now apply HM). assert (Sp: 0<si+e<1) by (apply (bonS_ok u0 u1 b0 b1 _ _ Bpl); now apply HP).
 destruct (Rle_dec T (s+h*(si-e))) as [c1|n1].
 - assert (hs: 0<h*(si-e)) by (apply Rmult_lt_0_compat; lra). set (th := (T-s)/(h*(si-e))). assert (Hth: 0<=th<=1). { unfold th. split. apply Rle_mult_inv_pos; lra. apply (Rmult_le_reg_r (h*(si-e))); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
   assert (Et: s+h*((si-e)*th) = T) by (unfold th; field; split; lra). pose proof (monte_ok z A B u0 u1 Sz A0 b0 b1 c X V w s Bp Se I ltac:(lra) (sD c) _ (si-e) cinq HM Sm Mo couvre5 th Hth) as Q. fold h in Q. rewrite Et in Q. specialize (Q HT). lra.
 - destruct (Rlt_dec (s+h*(si+e)) T) as [c2|n2].
   + apply (NEG (s+h*(si+e))). assert (0<=h*(si+e)) by (apply Rmult_le_pos; lra). lra. apply (nega_ok (U3 u0 u1 0) (U3_b u0 u1 0 b0 b1 z0b) _ _ (dpr_ok (U3 u0 u1 0) (U3_b u0 u1 0 b0 b1 z0b) (sD c) _ _ (lecture z A B u0 u1 Sz A0 b0 b1 c X V w s Bp Se I ltac:(lra) (sD c) 0 (si+e) _ z0b ltac:(lra) ltac:(fold h; lra) (HP 0 z0b))) Ng).
   + set (u2 := ((T-s)/h-si)/e). assert (E1: s+h*(si+e*u2) = T) by (unfold u2; field; split; lra). assert (H2: Rabs u2<=1). { assert (L1: h*(si-e)<h*(si+e*u2)) by lra. assert (L2: h*(si+e*u2)<=h*(si+e)) by lra. apply Rmult_lt_reg_l in L1; auto. apply Rmult_le_reg_l in L2; auto. apply Rabs_le. split; apply (Rmult_le_reg_l e); lra. }
     assert (Q: etd (U3 u0 u1 u2) (z T) (vals (sD c) (tad S (fin (pvar 3 2 ep) 0%bigZ)) V w)). { rewrite <- E1. apply (lecture z A B u0 u1 Sz A0 b0 b1 c X V w s Bp Se I ltac:(lra) (sD c) u2 (si+e*u2) _ H2); [|fold h; lra|now apply HB]. apply Rabs_le_between in H2. assert (e*-1<=e*u2<=e*1) by (split; apply Rmult_le_compat_l; lra). lra. }
     exact (exclu_ok (U3 u0 u1 u2) (U3_b u0 u1 u2 b0 b1 H2) (sD c) _ _ Q Ex SYM). Qed.
Lemma debut_ok p0 dp l0 dl : (forall i, (i<12)%nat -> z 0 i = nth i [-1;0;-1;0;(iz p0+iz dp*u0)/Poly.u1;1;-2*((iz p0+iz dp*u0)/Poly.u1);-2;1;1;1/2;(iz l0+iz dl*u1)/Poly.u1] 0) -> Inv 0 (debut p0 dp l0 dl).
Proof. intro Z0. split. reflexivity. intros u2 H2 i Hi. pose proof (U3_b u0 u1 u2 b0 b1 H2) as HU. rewrite Z0 by auto. pose proof u1p as Up. assert (Eu: iz Un = Poly.u1) by reflexivity.
 assert (o1: Poly2.dans (n:=3) (U3 u0 u1 u2) 1 (cst Un)) by (eapply d_eq; [apply d_cst|rewrite Eu; field; lra]). assert (o0: Poly2.dans (n:=3) (U3 u0 u1 u2) 0 (cst 0%bigZ)) by (eapply d_eq; [apply d_cst|change (iz 0%bigZ) with 0; field; lra]).
 assert (om: Poly2.dans (n:=3) (U3 u0 u1 u2) (-1) (tsc (-1) (cst Un))) by (eapply d_eq; [apply (d_sc _ (-1)%bigZ 1 _ o1)|change (iz (-1)%bigZ) with (-1); ring]). assert (o2: Poly2.dans (n:=3) (U3 u0 u1 u2) (-2) (tsc (-2) (cst Un))) by (eapply d_eq; [apply (d_sc _ (-2)%bigZ 1 _ o1)|change (iz (-2)%bigZ) with (-2); ring]).
 assert (oh: Poly2.dans (n:=3) (U3 u0 u1 u2) (1/2) (cst (BigZ.shiftr Un 1))). { eapply d_eq; [apply d_cst|]. rewrite <- Eu. replace (iz Un) with (2*iz (BigZ.shiftr Un 1)) by (change 2 with (IZR 2); rewrite <- mult_IZR; f_equal; vm_compute; reflexivity). assert (0<iz (BigZ.shiftr Un 1)) by (apply IZR_lt; vm_compute; reflexivity). field. lra. }
 assert (pp: Poly2.dans (n:=3) (U3 u0 u1 u2) ((iz p0+iz dp*u0)/Poly.u1) (ll 0 p0 dp)) by (apply (Depart.d_ll (U3 u0 u1 u2) (n:=3) 0); lia). assert (p2: Poly2.dans (n:=3) (U3 u0 u1 u2) (-2*((iz p0+iz dp*u0)/Poly.u1)) (tsc (-2) (ll 0 p0 dp))) by (apply (d_sc _ (-2)%bigZ _ _ pp)).
 assert (la: Poly2.dans (n:=3) (U3 u0 u1 u2) ((iz l0+iz dl*u1)/Poly.u1) (ll 1 l0 dl)) by (apply (Depart.d_ll (U3 u0 u1 u2) (n:=3) 1); lia).
 unfold debut. cas i 12%nat; try lia; cbn [nth]; assumption. Qed.
Theorem essai_ok k : 0<T -> essai k = true -> (forall i, (i<12)%nat -> z 0 i = nth i [-1;0;-1;0;(iz (cp k)+iz (dp_ k)*u0)/Poly.u1;1;-2*((iz (cp k)+iz (dp_ k)*u0)/Poly.u1);-2;1;1;1/2;(iz (cl k)+iz (dl_ k)*u1)/Poly.u1] 0) -> False.
Proof. intros T0 E Z0. unfold essai in E. destruct (suite (pas_ k) (debut (cp k) (dp_ k) (cl k) (dl_ k))) as [X|] eqn:Su; [|discriminate]. destruct (suite_ok _ _ X 0 ltac:(lra) (debut_ok _ _ _ _ Z0) Su) as [s' [Hs I]]. exact (dernier_ok _ _ _ s' ltac:(lra) I E). Qed.
End C.
