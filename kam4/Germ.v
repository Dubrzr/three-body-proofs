(* Fonctions analytiques pres de 0 : elles se composent, s'ajoutent, se multiplient. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List ClassicalChoice. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Subst Subst2 An. Import ListNotations. Open Scope R_scope.
Definition res (r:R) (f:vec->R) : dom r->R := fun p => f (proj1_sig p).
Definition An (f:vec->R) := exists r m, 0<r /\ bp r (res r f) m.
Definition z0 : vec := fun _ => 0.
Lemma bvz r : 0<=r -> bv z0 r. Proof. intros H i. unfold z0. rewrite Rabs_R0. exact H. Qed.
Lemma bv_le X r r' : r<=r' -> bv X r -> bv X r'. Proof. intros H B i. specialize (B i). lra. Qed.
Lemma ser_decal a t : ser (fun n => a (S n)) t -> ser a (a 0%nat+t).
Proof. intro H. unfold ser in *. replace (a 0%nat+t) with (plus t (a 0%nat)) by (unfold plus; simpl; ring). apply (is_series_decr_1 a). match goal with |- is_series _ ?l => replace l with t end. exact H. unfold plus,opp; simpl. ring. Qed.
(* on separe le terme constant *)
Definition ne (l:list mot) := filter (fun t => match snd t with [] => false | _ => true end) l.
Lemma ne_pl X l : pl (fun w => mon w X) l = pl (fun w => mon w z0) l+pl (fun w => mon w X) (ne l).
Proof. unfold pl,ne. induction l as [|[c w] l IH]; cbn [fold_right filter]. ring. rewrite IH. destruct w as [|i w]; cbn [fst snd fold_right mon]. ring. change (z0 i) with 0. ring. Qed.
Lemma ne_wps r r' l : 0<r'<=r -> wps r' (ne l)<=r'/r*wps r l.
Proof. intro H. unfold wps,ne. induction l as [|[c w] l IH]; cbn [fold_right filter]. lra. assert (Q: 0<=r'/r) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra]). destruct w as [|i w]; cbn [fst snd fold_right length].
 - assert (0<=r'/r*(Rabs c*r^0)) by (apply Rmult_le_pos; [exact Q|rewrite pow_O,Rmult_1_r; apply Rabs_pos]). rewrite Rmult_plus_distr_l. lra.
 - rewrite Rmult_plus_distr_l. apply Rplus_le_compat; auto. cbn [pow]. replace (r'/r*(Rabs c*(r*r^length w))) with (Rabs c*(r'*r^length w)) by (field; lra). apply Rmult_le_compat_l. apply Rabs_pos. apply Rmult_le_compat_l. lra. apply pow_incr. lra. Qed.
Lemma bp_res r r' f m : 0<r'<=r -> bp r (res r f) m -> bp r' (res r' f) m.
Proof. intros H [s [W [HW [E Hf]]]]. assert (L: forall n, wps r' (s n)<=wps r (s n)). { intro n. unfold wps. induction (s n) as [|t l IH]; cbn [fold_right]. lra. apply Rplus_le_compat; auto. apply Rmult_le_compat_l. apply Rabs_pos. apply pow_incr. lra. }
 destruct (ser_ex (fun n => wps r' (s n)) (fun n => wps r (s n)) W) as [W' [H1 H2]]; auto. intro n. rewrite Rabs_right. auto. apply Rle_ge,wps0. lra.
 exists s,W'. split; auto. split. pose proof (Rle_abs W'). lra. intros [X B]. unfold res in *. cbn [proj1_sig]. exact (Hf (exist _ X (bv_le X r' r (proj2 H) B))). Qed.
Theorem bp_petit f e : An f -> 0<e -> exists r, 0<r /\ forall r', 0<r'<=r -> bp r' (res r' f) (Rabs (f z0)+e).
Proof. intros [r [m [r0 [s [W [HW [E Hf]]]]]]] He. assert (W0: 0<=W) by (eapply ser_pos; [|exact HW]; intro; apply wps0; lra).
 assert (Vz: f z0 = val s z0) by exact (Hf (exist _ z0 (bvz r (Rlt_le _ _ r0)))). exists (Rmin r (e*r/(W+1))). assert (Q: 0<e*r/(W+1)) by (apply Rmult_lt_0_compat; [now apply Rmult_lt_0_compat|apply Rinv_0_lt_compat; lra]). split. now apply Rmin_glb_lt.
 intros r' [r1 r2]. assert (r3: r'<=r) by (eapply Rle_trans; [exact r2|apply Rmin_l]). assert (r4: r'<=e*r/(W+1)) by (eapply Rle_trans; [exact r2|apply Rmin_r]).
 assert (r5: r'/r*W<=e). { apply Rle_trans with (e/(W+1)*W). apply Rmult_le_compat_r; auto. apply Rmult_le_reg_r with r; auto. replace (r'/r*r) with r' by (field; lra). replace (e/(W+1)*r) with (e*r/(W+1)) by (field; lra). exact r4. replace (e/(W+1)*W) with (e*(W/(W+1))) by (field; lra). rewrite <- (Rmult_1_r e) at 2. apply Rmult_le_compat_l. lra. apply Rmult_le_reg_r with (W+1). lra. replace (W/(W+1)*(W+1)) with W by (field; lra). lra. }
 destruct (ser_ex (fun n => wps r' (ne (s n))) (fun n => r'/r*wps r (s n)) (r'/r*W)) as [W' [H1 H2]]; [intro n; rewrite Rabs_right by (apply Rle_ge,wps0; lra); now apply ne_wps|now apply ser_scal|]. pose proof (Rle_abs W') as P1.
 set (s' := fun n => match n with O => [(f z0,[])] | S n => ne (s n) end). assert (HW': ser (fun n => wps r' (s' n)) (wps r' (s' 0%nat)+W')) by (now apply (ser_decal (fun n => wps r' (s' n)))).
 assert (E0: wps r' (s' 0%nat) = Rabs (f z0)) by (unfold wps,s'; cbn; ring). rewrite E0 in HW'. exists s',(Rabs (f z0)+W'). split; auto. split. lra. intros [X B]. unfold res. cbn [proj1_sig].
 assert (B': bv X r) by (now apply (bv_le X r' r)). pose proof (Hf (exist _ X B')) as V. unfold res in V. cbn [proj1_sig] in V. rewrite V. destruct (valS s r W X ltac:(lra) HW B') as [S1 _]. destruct (valS s r W z0 ltac:(lra) HW (bvz r ltac:(lra))) as [S2 _]. destruct (valS s' r' _ X ltac:(lra) HW' B) as [S3 _].
 apply (ser_uni (fun n => pl (fun w => mon w X) (s' n))); auto. replace (val s X) with (pl (fun w => mon w X) (s' 0%nat)+(val s X-val s z0)) by (unfold pl,s'; cbn; rewrite Vz; ring). apply (ser_decal (fun n => pl (fun w => mon w X) (s' n))). apply (ser_ext (fun n => pl (fun w => mon w X) (s n)-pl (fun w => mon w z0) (s n))). intro n. rewrite ne_pl. unfold s'. ring. now apply ser_moins. Qed.
Lemma An_fin n (g:nat->vec->R) e : (forall i, (i<n)%nat -> An (g i)) -> 0<e -> exists r, 0<r /\ forall r', 0<r'<=r -> forall i, (i<n)%nat -> bp r' (res r' (g i)) (Rabs (g i z0)+e).
Proof. intros H He. induction n as [|n IH]. exists 1. split. lra. intros; lia. destruct IH as [r1 [p1 q1]]. intros; apply H; lia. destruct (bp_petit (g n) e (H n ltac:(lia)) He) as [r2 [p2 q2]].
 exists (Rmin r1 r2). split. now apply Rmin_glb_lt. intros r' [a b] i Hi. pose proof (Rmin_l r1 r2). pose proof (Rmin_r r1 r2). destruct (Nat.eq_dec i n) as [->|N]. apply q2. lra. apply q1. lra. lia. Qed.
Lemma An_ext f g r : 0<r -> (forall X, bv X r -> f X = g X) -> An f -> An g.
Proof. intros r0 E [r1 [m [p1 H]]]. exists (Rmin r r1),m. split. now apply Rmin_glb_lt. pose proof (Rmin_l r r1). pose proof (Rmin_r r r1). assert (0<Rmin r r1) by now apply Rmin_glb_lt. apply (b_eq (bp_calg _ (Rlt_le _ _ H2)) (res (Rmin r r1) f)). intros [X B]. unfold res. cbn [proj1_sig]. apply E. now apply (bv_le X (Rmin r r1)). apply (bp_res r1); auto. Qed.
Lemma An_ext' f g : (forall X, f X = g X) -> An f -> An g. Proof. intro E. apply (An_ext f g 1). lra. auto. Qed.
Lemma An_2 f g : An f -> An g -> exists r m m', 0<r /\ bp r (res r f) m /\ bp r (res r g) m'.
Proof. intros H K. destruct (bp_petit f 1 H Rlt_0_1) as [r1 [p1 q1]]. destruct (bp_petit g 1 K Rlt_0_1) as [r2 [p2 q2]]. pose proof (Rmin_l r1 r2). pose proof (Rmin_r r1 r2). assert (0<Rmin r1 r2) by now apply Rmin_glb_lt. exists (Rmin r1 r2). eexists. eexists. split; [exact H2|split; [apply q1; lra|apply q2; lra]]. Qed.
Lemma An_cst c : An (fun _ => c). Proof. exists 1,(Rabs c). split. lra. apply (ca_cst _ (bp_calg 1 Rle_0_1)). Qed.
Lemma An_plus f g : An f -> An g -> An (fun X => f X+g X). Proof. intros H K. destruct (An_2 f g H K) as [r [m [m' [r0 [A1 A2]]]]]. exists r,(m+m'). split; auto. now apply (ca_add _ (bp_calg r (Rlt_le _ _ r0)) (res r f) (res r g)). Qed.
Lemma An_mult f g : An f -> An g -> An (fun X => f X*g X). Proof. intros H K. destruct (An_2 f g H K) as [r [m [m' [r0 [A1 A2]]]]]. exists r,(m*m'). split; auto. now apply (ca_mul _ (bp_calg r (Rlt_le _ _ r0)) (res r f) (res r g)). Qed.
Lemma An_scal c f : An f -> An (fun X => c*f X). Proof. intro H. apply An_mult; auto. apply An_cst. Qed.
Lemma An_opp f : An f -> An (fun X => -f X). Proof. intro H. apply (An_ext' (fun X => (-1)*f X)). intro; ring. now apply An_scal. Qed.
Lemma An_minus f g : An f -> An g -> An (fun X => f X-g X). Proof. intros H K. apply (An_ext' (fun X => f X+-g X)). intro; ring. apply An_plus; auto. now apply An_opp. Qed.
Lemma bp_var r i : 0<=r -> bp r (res r (fun X => X i)) r.
Proof. intro r0. exists (fun n => match n with O => [(1,[i])] | _ => [] end),r. split; [|split].
 - match goal with |- ser ?f _ => apply (ser_val f (f 0%nat)); [apply (ser_un f); reflexivity|] end. unfold wps. cbn. rewrite Rabs_R1. ring.
 - lra.
 - intros [X B]. unfold res. cbn [proj1_sig]. symmetry. unfold val. apply is_series_unique. match goal with |- is_series ?f _ => apply (ser_val f (f 0%nat)); [apply (ser_un f); reflexivity|] end. unfold pl. cbn. ring. Qed.
Lemma An_var i : An (fun X => X i). Proof. exists 1,1. split. lra. apply (bp_var 1 i Rle_0_1). Qed.
Theorem An_comp f n (G:nat->vec->R) : An f -> (forall i, (i<n)%nat -> An (G i) /\ G i z0 = 0) -> (forall i X, (n<=i)%nat -> G i X = 0) -> An (fun X => f (fun i => G i X)).
Proof. intros [r [m [r0 [s [W [HW [E Hf]]]]]]] H Z. destruct (An_fin n G r) as [r1 [p1 q1]]. intros i Hi. now apply H. exact r0. pose proof (bp_calg r1 (Rlt_le _ _ p1)) as A.
 assert (Q: forall i, bp r1 (res r1 (G i)) r). { intro i. destruct (lt_dec i n) as [L|L]. pose proof (q1 r1 (conj p1 (Rle_refl _)) i L) as Q. rewrite (proj2 (H i L)),Rabs_R0,Rplus_0_l in Q. exact Q. apply (ca_mon _ A (fun _ => 0) _ 0 r). intros [X B]. unfold res. cbn [proj1_sig]. symmetry. apply Z. lia. lra. apply (b_0 A). }
 exists r1,W. split; auto. pose proof (val_b A s r W HW (fun i => res r1 (G i)) r Q ltac:(lra)) as V. apply (b_eq A _ _ _ (fun p => eq_refl _)) in V. eapply (b_eq A); [|exact V]. intros [X B]. unfold res. cbn [proj1_sig]. symmetry. assert (B1: bv (fun i => G i X) r). { intro i. exact (ca_abs _ A _ _ (exist _ X B) (Q i)). } exact (Hf (exist (fun X:vec => bv X r) (fun i => G i X) B1)). Qed.
(* variation : pres de 0, la fonction varie peu, a proportion de sa norme *)
Lemma bp_var0 r r' f m X : 0<r'<=r -> bp r (res r f) m -> bv X r' -> Rabs (f X-f z0)<=r'/r*m.
Proof. intros H [s [W [HW [E Hf]]]] B. assert (B': bv X r) by (apply (bv_le X r' r); tauto). pose proof (Hf (exist _ X B')) as V. pose proof (Hf (exist _ z0 (bvz r ltac:(lra)))) as V0. unfold res in V,V0. cbn [proj1_sig] in V,V0. rewrite V,V0.
 destruct (valS s r W X ltac:(lra) HW B') as [S1 _]. destruct (valS s r W z0 ltac:(lra) HW (bvz r ltac:(lra))) as [S2 _]. apply Rle_trans with (r'/r*W); [|apply Rmult_le_compat_l; auto; apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra]].
 apply (ser_dom (fun n => pl (fun w => mon w X) (s n)-pl (fun w => mon w z0) (s n)) (fun n => r'/r*wps r (s n))). intro n. rewrite (ne_pl X). replace (_+_-_) with (pl (fun w => mon w X) (ne (s n))) by ring. eapply Rle_trans; [apply (pl_wps r'); exact B|now apply ne_wps]. now apply ser_moins. now apply ser_scal. Qed.
