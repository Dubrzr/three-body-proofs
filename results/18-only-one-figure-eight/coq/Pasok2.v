(* Justesse d'un pas (suite) : la case d'arrivee, puis l'enonce complet. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Zeros Compte Val Point2 Repere Pasok. Import ListNotations. Open Scope R_scope.
Section Uv.
Context {n:nat}. Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=n) X). Notation val := (Poly.val X n).
Let d_ad := Poly2.d_ad X (n:=n). Let d_su := Poly2.d_su X (n:=n). Let d_sc := Poly2.d_sc X (n:=n). Let d_dot := Poly2.d_dot X HX (n:=n). Let d_tro := Poly2.d_tro X HX (n:=n). Let d_elar := Poly2.d_elar X (n:=n). Let d_cst := Poly2.d_cst X (n:=n). Let d_00 := Poly2.d_00 X (n:=n). Let d_fin := Poly2.d_fin X (n:=n). Let d_tdv := Poly2.d_tdv X HX (n:=n). Let d_eq := Poly2.d_eq X (n:=n). Let dans_n := Poly2.dans_n X HX (n:=n). Let dans_e := Poly2.dans_e X (n:=n).
Lemma zk k : (0<=zz (BigZ.of_Z (Z.of_nat k)))%Z. Proof. rewrite BigZ.spec_of_Z. lia. Qed.
Lemma p2k k : IZR (2^zz (BigZ.of_Z (Z.of_nat k))) = 2^k. Proof. rewrite BigZ.spec_of_Z,pow_IZR. reflexivity. Qed.
Lemma sh1 k : iz (BigZ.shiftl 1 (BigZ.of_Z (Z.of_nat k))) = 2^k. Proof. rewrite shl by apply zk. rewrite mult_IZR,p2k. change (iz 1%bigZ) with 1. ring. Qed.
Lemma shk k c : iz (BigZ.shiftl c (BigZ.of_Z (Z.of_nat k))) = 2^k*iz c. Proof. rewrite shl by apply zk. rewrite mult_IZR,p2k. ring. Qed.
Definition pai (l:R) (i:nat) := if Nat.even i then l else 1.
Lemma Sl_pai l y i : (i<6)%nat -> Sl l y i = pai l i*y i. Proof. intro H. unfold pai. cas i 6%nat; try lia; cbn [Sl Nat.even]; ring. Qed.
Lemma ech_ok k i x T : dans x T -> dans (pai (2^k) i*x) (ech k i T).
Proof. intro H. unfold ech,pai. destruct (Nat.even i). rewrite <- sh1. now apply d_sc. now rewrite Rmult_1_l. Qed.
Section Rep.
Variables (s s':etat n)(k L:nat)(A:list (tm n))(M:list (list (tm n)))(n':list (nat*bool))(cT y w:nat->R)(U:nat->nat->R).
Hypotheses (LA:length A = 6%nat)(LM:length M = 6%nat)(Lr:length (rh s) = 6%nat)(Lpa:length (pa s) = 3%nat)(Ln:length n' = 3%nat).
Hypothesis HA : forall i, (i<6)%nat -> dans (cT i) (nth i A t0).
Hypothesis LMj : forall j, (j<6)%nat -> length (nl j M) = 6%nat.
Hypothesis HM : forall i j, (i<6)%nat -> (j<6)%nat -> dans (U j i) (nt i (nl j M)).
Hypothesis Hw : forall j, (j<6)%nat -> Rabs (w j)*u1<=iz (nz j (rh s)).
Hypothesis Hy : forall i, (i<6)%nat -> y i = cT i+som 6 (fun j => w j*U j i).
Hypothesis Hp : forall i, (i<3)%nat -> dans (y (6+i)%nat) (nth i (pa s) t0).
Hypothesis HR : repr s k L A M n' = Some s'.
Notation e := (map er A).
Lemma nz_e i : (i<6)%nat -> nz i e = er (nth i A t0). Proof. intro Hi. unfold nz. change 0%bigZ with (er (t0 (n:=n))). apply map_nth. Qed.
Definition c' (i:nat) := val (co (nth i A t0))/u1.
Lemma ecart i : (i<6)%nat -> Rabs (cT i-c' i)*u1<=iz (nz i e).
Proof. intro Hi. rewrite nz_e by auto. destruct (HA i Hi) as [_ H]. pose proof u1p as U1. unfold c'. rewrite <- (Rabs_right u1) at 2 by lra. rewrite <- Rabs_mult. replace ((cT i-val (co (nth i A t0))/u1)*u1) with (cT i*u1-val (co (nth i A t0))) by (field; lra). exact H. Qed.
Definition dd i := y i-c' i.
Lemma dd_ok i : (i<6)%nat -> Rabs (dd i)<=iz (dmx M (rh s) e)/u1.
Proof. intro Hi. pose proof u1p as U1. pose proof iu as I1. unfold dd. rewrite (Hy i Hi). replace (cT i+som 6 (fun j => w j*U j i)-c' i) with ((cT i-c' i)+som 6 (fun j => w j*U j i)) by ring. eapply Rle_trans; [apply Rabs_triang|].
 pose proof (ecart i Hi) as E1. pose proof (poids_ok X HX (nt i) M (rh s) w (fun j => U j i) LM Lr (fun j Hj => HM i j Hi Hj) Hw) as E2. pose proof (shP1 (poids (nt i) M (rh s))) as E3.
 assert (E4: iz (BigZ.shiftr (poids (nt i) M (rh s)) P+1+nz i e)%bigZ<=iz (dmx M (rh s) e)). { unfold dmx. apply max6_ok. apply (in_map (fun i => BigZ.shiftr (poids (nt i) M (rh s)) P+1+nz i e)%bigZ). apply in_seq. lia. }
 rewrite zadd in E4. apply Rmult_le_reg_r with u1; auto. replace (iz (dmx M (rh s) e)/u1*u1) with (iz (dmx M (rh s) e)) by (field; lra). rewrite Rmult_plus_distr_r. assert (E5: Rabs (som 6 (fun j => w j*U j i))*u1<=iz (poids (nt i) M (rh s))/u1). { apply Rmult_le_reg_r with u1; auto. replace (iz (poids (nt i) M (rh s))/u1*u1) with (iz (poids (nt i) M (rh s))) by (field; lra). exact E2. } lra. Qed.
Notation Qt := (ortho (map (map c0) M) (rh s)).
Lemma col_ok a j : forme Qt = true -> (a<6)%nat -> (j<6)%nat -> dans (som 6 (fun i => Qr Qt i a*U j i)) (tdot L (map cst (nl a Qt)) (nl j M)).
Proof. intros FQ Ha Hj. pose proof (LQi Qt FQ a Ha) as Lq. pose proof (LMj j Hj) as Lm. assert (HU: forall i, (i<6)%nat -> dans (U j i) (nt i (nl j M))) by (intros; now apply HM).
 replace (som 6 (fun i => Qr Qt i a*U j i)) with (Gen3.sp (map (fun i => Qr Qt i a) (seq 0 6)) (map (U j) (seq 0 6))) by (cbn; ring). apply d_dot; auto.
 - unfold Qr. set (q := nl a Qt) in *. clearbody q. apply len6 in Lq as [q0 [q1 [q2 [q3 [q4 [q5 ->]]]]]]. cbn [seq map nz nth]. do 6 (apply Forall2_cons; [apply d_cst|]). apply Forall2_nil.
 - unfold nt in HU. set (m := nl j M) in *. clearbody m. apply len6 in Lm as [m0 [m1 [m2 [m3 [m4 [m5 ->]]]]]]. cbn [seq map]. apply Forall2_cons; [exact (HU 0%nat ltac:(lia))|]. apply Forall2_cons; [exact (HU 1%nat ltac:(lia))|]. apply Forall2_cons; [exact (HU 2%nat ltac:(lia))|]. apply Forall2_cons; [exact (HU 3%nat ltac:(lia))|]. apply Forall2_cons; [exact (HU 4%nat ltac:(lia))|]. apply Forall2_cons; [exact (HU 5%nat ltac:(lia))|]. apply Forall2_nil. Qed.
Theorem repr_ok : formeE s' /\ ns s' = n' /\ vt s' = vt s /\ point X s' (Sl (2^k) y).
Proof. pose proof u1p as U1. pose proof iu as I1. unfold repr in HR. cbv zeta in HR. fold (rr Qt) in HR. set (sup := mulu (mulu (2*max6 (map nr Qt)) (rr Qt)) (dmx M (rh s) e)) in *.
 destruct (BigZ.leb (2*rr Qt) Un) eqn:R1; [|discriminate]. destruct (forme Qt) eqn:FQ; [|discriminate]. cbn [andb negb] in HR. injection HR as <-. apply zle in R1. rewrite zmul,Un_ok in R1. change (iz 2%bigZ) with 2 in R1.
 pose proof (LQ Qt FQ) as LQ0. pose proof (len_trz Qt) as Lt. pose proof (len_trzi Qt FQ) as Lti. destruct (repere Qt FQ dd (iz (dmx M (rh s) e)/u1) R1 dd_ok) as [Y [Y1 Y2]]. set (w' := fun a => som 6 (fun j => Qr Qt j a*Y j)).
 set (g := gg L Qt M (rh s) e). assert (Lg: length g = 6%nat) by (unfold g,gg; now rewrite map_length).
 assert (Gn: forall a, (a<6)%nat -> nz a g = (BigZ.shiftr (poids (tdot L (map cst (nl a Qt))) M (rh s)+sabs (nl a Qt) e) P+1)%bigZ). { intros a Ha. unfold nz,g,gg. rewrite (nth_indep _ 0%bigZ ((fun q => let qc := map cst q in BigZ.shiftr (poids (tdot L qc) M (rh s)+sabs q e) P+1)%bigZ [])) by (rewrite map_length; lia). now rewrite (map_nth (fun q => let qc := map cst q in BigZ.shiftr (poids (tdot L qc) M (rh s)+sabs q e) P+1)%bigZ). }
 assert (Wb: forall a, (a<6)%nat -> Rabs (w' a)*u1<=iz (nz a g+sup)%bigZ).
 { intros a Ha. rewrite zadd,(Gn a Ha). pose proof (LQi Qt FQ a Ha) as Lq. unfold w'. replace (som 6 (fun j => Qr Qt j a*Y j)) with ((som 6 (fun i => Qr Qt i a*(cT i-c' i))+som 6 (fun j => w j*som 6 (fun i => Qr Qt i a*U j i)))+som 6 (fun j => Qr Qt j a*(Y j-dd j))) by (unfold dd; cbn [som]; rewrite !Hy by lia; cbn [som]; ring).
   assert (B1: Rabs (som 6 (fun i => Qr Qt i a*(cT i-c' i)))*u1*u1<=iz (sabs (nl a Qt) e)).
   { assert (E: iz (sabs (nl a Qt) e) = som 6 (fun i => Rabs (iz (nz i (nl a Qt)))*iz (nz i e))). { assert (Le: length e = 6%nat) by now rewrite map_length. set (q := nl a Qt) in *. set (z := e) in *. clearbody q z. apply len6 in Lq as [q0 [q1 [q2 [q3 [q4 [q5 ->]]]]]]. apply len6 in Le as [z0' [z1 [z2 [z3 [z4 [z5 ->]]]]]]. cbn [sabs som nz nth]. rewrite !zadd,!zmul,!zabs,z0. ring. }
     rewrite E. apply Rle_trans with (som 6 (fun i => Rabs (Qr Qt i a*(cT i-c' i)))*u1*u1). { apply Rmult_le_compat_r. lra. apply Rmult_le_compat_r. lra. apply som_abs. }
     replace (som 6 (fun i => Rabs (Qr Qt i a*(cT i-c' i)))*u1*u1) with (som 6 (fun i => Rabs (Qr Qt i a*(cT i-c' i))*u1*u1)) by (cbn [som]; ring). apply som_le. intros i Hi. rewrite Rabs_mult. unfold Qr. unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/u1)) by lra. replace (Rabs (iz (nz i (nl a Qt)))*/u1*Rabs (cT i-c' i)*u1*u1) with (Rabs (iz (nz i (nl a Qt)))*(Rabs (cT i-c' i)*u1)) by (field; lra). apply Rmult_le_compat_l. apply Rabs_pos. now apply ecart. }
   pose proof (poids_ok X HX (tdot L (map cst (nl a Qt))) M (rh s) w (fun j => som 6 (fun i => Qr Qt i a*U j i)) LM Lr (fun j Hj => col_ok a j FQ Ha Hj) Hw) as B2.
   assert (B3: Rabs (som 6 (fun j => Qr Qt j a*(Y j-dd j)))*u1<=iz sup).
   { assert (N1: som 6 (fun j => Rabs (Qr Qt j a))*u1<=iz (max6 (map nr Qt))). { eapply Rle_trans; [|apply max6_ok; apply (in_map nr); apply (nth_In Qt [] (n := a)); lia]. change (nth a Qt []) with (nl a Qt). rewrite nr_som by auto. right. unfold Qr,Rdiv. cbn [som]. rewrite !Rabs_mult,(Rabs_right (/u1)) by lra. field. lra. }
     assert (N0: 0<=som 6 (fun j => Rabs (Qr Qt j a))) by (apply som_pos; intros; apply Rabs_pos). destruct (rho2 Qt FQ R1) as [r1 _]. assert (D0: 0<=iz (dmx M (rh s) e)/u1) by (eapply Rle_trans; [apply Rabs_pos|apply (dd_ok 0%nat); lia]).
     set (S1 := som 6 (fun j => Rabs (Qr Qt j a))) in *. set (dm := iz (dmx M (rh s) e)) in *.
     assert (B0: Rabs (som 6 (fun j => Qr Qt j a*(Y j-dd j)))<=S1*(2*(iz (rr Qt)/u1)*(dm/u1))). { apply (app_b (fun i j => Qr Qt j a) S1 (fun j => Y j-dd j) _ 0%nat). nra. unfold S1. lra. exact Y1. }
     pose proof (mulu_ok (2*max6 (map nr Qt)) (rr Qt)) as m1. pose proof (mulu_ok (mulu (2*max6 (map nr Qt)) (rr Qt)) (dmx M (rh s) e)) as m2. fold sup in m2. fold dm in m2. rewrite zmul in m1. change (iz 2%bigZ) with 2 in m1. set (z := iz (mulu (2*max6 (map nr Qt)) (rr Qt))) in *. set (nn := iz (max6 (map nr Qt))) in *. set (rh_ := iz (rr Qt)) in *.
     assert (r0: 0<=rh_). { replace rh_ with (rh_/u1*u1) by (field; lra). apply Rmult_le_pos; lra. } assert (d0: 0<=dm). { replace dm with (dm/u1*u1) by (field; lra). apply Rmult_le_pos; lra. }
     apply Rmult_le_reg_r with (u1*u1). nra. apply Rle_trans with (S1*(2*(rh_/u1)*(dm/u1))*u1*(u1*u1)). { apply Rmult_le_compat_r. nra. apply Rmult_le_compat_r. lra. exact B0. }
     replace (S1*(2*(rh_/u1)*(dm/u1))*u1*(u1*u1)) with ((S1*u1)*(2*rh_*dm)) by (field; lra). apply Rle_trans with (nn*(2*rh_*dm)). { apply Rmult_le_compat_r; [|exact N1]. apply Rmult_le_pos; lra. }
     replace (nn*(2*rh_*dm)) with (2*nn*rh_*dm) by ring. apply Rle_trans with (z*u1*dm). { apply Rmult_le_compat_r; auto. } replace (z*u1*dm) with (z*dm*u1) by ring. replace (iz sup*(u1*u1)) with (iz sup*u1*u1) by ring. apply Rmult_le_compat_r; [lra|exact m2]. }
   pose proof (shP1 (poids (tdot L (map cst (nl a Qt))) M (rh s)+sabs (nl a Qt) e)) as B4. rewrite zadd in B4.
   set (X1 := som 6 (fun i => Qr Qt i a*(cT i-c' i))) in *. set (X2 := som 6 (fun j => w j*som 6 (fun i => Qr Qt i a*U j i))) in *. set (X3 := som 6 (fun j => Qr Qt j a*(Y j-dd j))) in *.
   assert (B5: (Rabs X1+Rabs X2)*u1<=(iz (poids (tdot L (map cst (nl a Qt))) M (rh s))+iz (sabs (nl a Qt) e))/u1). { apply Rmult_le_reg_r with u1; auto. replace ((iz (poids (tdot L (map cst (nl a Qt))) M (rh s))+iz (sabs (nl a Qt) e))/u1*u1) with (iz (poids (tdot L (map cst (nl a Qt))) M (rh s))+iz (sabs (nl a Qt) e)) by (field; lra). lra. }
   pose proof (Rabs_triang (X1+X2) X3) as T1. pose proof (Rabs_triang X1 X2) as T2. assert (T3: Rabs (X1+X2+X3)*u1<=(Rabs X1+Rabs X2+Rabs X3)*u1) by (apply Rmult_le_compat_r; lra). lra. }
 clear Y1. fold w' in Y2.
 assert (Nc: forall i, (i<6)%nat -> nth i (map2 (fun i a => ech k i (fin (co a) 0%bigZ)) (seq 0 6) A) t0 = ech k i (fin (co (nth i A t0)) 0%bigZ)). { intros i Hi. rewrite (map2_nth _ (seq 0 6) A 0%nat t0) by (rewrite ?seq_length; auto). now rewrite seq_nth. }
 set (kz := BigZ.of_Z (Z.of_nat k)). set (fB := fun i (l:list BigZ.t) => if Nat.even i then map (fun x => BigZ.shiftl x kz) l else l).
 assert (Nb: forall i, (i<6)%nat -> nl i (map2 fB (seq 0 6) (trz Qt)) = fB i (nl i (trz Qt))). { intros i Hi. unfold nl. rewrite (map2_nth _ (seq 0 6) (trz Qt) 0%nat []); [now rewrite seq_nth|now rewrite seq_length|rewrite seq_length; symmetry; exact Lt]. }
 unfold sortie. fold kz. split; [|split; [reflexivity|split; [reflexivity|]]].
 - unfold formeE. cbn [cP pa cB rh ns]. split; [|split; [|split; [|split]]]. + rewrite map2_len; rewrite seq_length; auto. + destruct (len3 _ Lpa) as [p0 [p1 [p2 ->]]]. reflexivity.
   + apply forme_mk. rewrite map2_len; rewrite seq_length; [reflexivity|symmetry; exact Lt]. intros i Hi. change (length (nl i (map2 fB (seq 0 6) (trz Qt))) = 6%nat). rewrite Nb by auto. unfold fB. destruct (Nat.even i); rewrite ?map_length; now apply Lti.
   + rewrite map_length. exact Lg. + exact Ln.
 - exists (fun i => pai (2^k) i*c' i),w'. cbn [cP pa cB rh ns]. split; [|split; [|split]].
   + intros i Hi. rewrite Nc by auto. apply ech_ok. apply d_fin. 
   + intros a Ha. unfold nz at 1. rewrite (nth_indep _ 0%bigZ ((fun x => x+sup)%bigZ 0%bigZ)) by (rewrite map_length; fold g; lia). rewrite (map_nth (fun x => x+sup)%bigZ). apply Wb. exact Ha.
   + intros i Hi. rewrite Sl_pai by auto. replace (y i) with (c' i+dd i) by (unfold dd; ring). rewrite (Y2 i Hi). unfold Bij. cbn [cB]. change (map2 (fun i l => if Nat.even i then map (fun x => BigZ.shiftl x kz) l else l) (seq 0 6) (trz Qt)) with (map2 fB (seq 0 6) (trz Qt)). rewrite Nb by auto. rewrite Rmult_plus_distr_l. f_equal.
     assert (NZ: forall a, (a<6)%nat -> iz (nz a (fB i (nl i (trz Qt))))/u1 = pai (2^k) i*Qr Qt i a). { intros a Ha. unfold fB,pai,Qr. destruct (Nat.even i). - unfold nz at 1. rewrite (nth_indep _ 0%bigZ ((fun x => BigZ.shiftl x kz) 0%bigZ)) by (rewrite map_length,Lti by auto; exact Ha). rewrite (map_nth (fun x => BigZ.shiftl x kz)). unfold kz. rewrite shk. change (nth a (nl i (trz Qt)) 0%bigZ) with (nz a (nl i (trz Qt))). rewrite nz_trz by auto. field. lra. - rewrite nz_trz by auto. now rewrite Rmult_1_l. }
     unfold w'. cbn [som]. rewrite !NZ by lia. ring.
   + intros i Hi. pose proof (Hp i Hi) as Q. destruct (len3 _ Lpa) as [p0 [p1 [p2 Ep]]]. rewrite Ep in *. cas i 3%nat; try lia; cbn [nth Nat.add Sl] in *; auto. replace (y 8%nat/(2^k)^2) with (y 8%nat/IZR (2^zz (2*kz)%bigZ)). apply d_tdv; auto. rewrite BigZ.spec_mul. pose proof (zk k). change (zz 2%bigZ) with 2%Z. fold kz in H. lia.
     f_equal. rewrite BigZ.spec_mul. change (zz 2%bigZ) with 2%Z. replace (2*zz kz)%Z with (zz kz+zz kz)%Z by lia. rewrite Z.pow_add_r by apply zk. rewrite mult_IZR. unfold kz. rewrite p2k. ring. Qed.
End Rep.
End Uv.
