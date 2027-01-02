(* The three inequalities in one length, for 10 or more points, for 9, for 8. *)
From Coq Require Import Reals ZArith Lra Lia Arith Bool List.
Import ListNotations.
Require Import Taylor Tri Waves.
Open Scope R_scope.
Definition DD := 102400%Z.
Ltac sml := unfold small; repeat (apply Forall_cons; [split; vm_compute; discriminate|]); apply Forall_nil.
(* the outer and inner parts, where the waves are bounded by their amplitudes *)
Lemma ends K M A r ri ro : 0 <= K -> 0 <= M -> 0 < ri -> 0 < ro -> A <= /ri*/ri*/ri - K*/ri -> K*(ri*ri) <= 1 -> A <= - K*/ro + M*(ro*ro) -> 0 < r -> r <= ri \/ ro <= r ->
  A <= /r*/r*/r - K*/r + M*(r*r).
Proof.
intros HK HM Pi Po Ai Ki Ao Pr [L|L].
- assert (Q : /ri <= /r) by (apply Rinv_le_contravar; assumption). assert (Q0 : 0 < /ri) by now apply Rinv_0_lt_compat.
  assert (K1 : K <= /ri*/ri). { apply (Rmult_le_reg_r (ri*ri)); [nra|]. replace (/ri*/ri*(ri*ri)) with 1 by (field; lra). lra. }
  set (q := /r) in *. set (p := /ri) in *. assert (0 <= (q-p)*(q*q+q*p+p*p-K)) by (apply Rmult_le_pos; nra). assert (0 <= M*(r*r)) by (apply Rmult_le_pos; nra). nra.
- assert (Q : /r <= /ro) by (apply Rinv_le_contravar; assumption). assert (Q0 : 0 < /r) by now apply Rinv_0_lt_compat.
  assert (0 < /r*/r*/r) by (repeat apply Rmult_lt_0_compat; assumption). assert (K*/r <= K*/ro) by now apply Rmult_le_compat_l. assert (M*(ro*ro) <= M*(r*r)) by (apply Rmult_le_compat_l; nra). lra.
Qed.

Definition wF : list (Z*Z*Z) := [(25100,396,106);(25100,290,290);(25100,106,396);(6800,667,133);(6800,565,378);(6800,378,565);(6800,133,667)]%Z.
Definition w9 : list (Z*Z*Z) := [(1990,179,48);(1990,131,131);(1990,48,179);(460,301,60);(460,255,171);(460,171,255);(460,60,301)]%Z.
Definition w8 : list (Z*Z*Z) := [(1442,184,37);(1442,156,104);(1442,104,156);(1442,37,184);(331,309,49);(331,279,142);(331,221,221);(331,142,279);(331,49,309)]%Z.
Lemma runF : run2 DD wF 2 1 233 100 3365 1000 (35840*35840) (256000*256000) 40 6 5 51200 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma run9 : run2 DD w9 371 1000 371 9000 295 1000 (71680*71680) (542720*542720) 40 7 6 102400 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma run9s : run2 DD w9 371 1000 371 9000 75 100 (71680*71680) (90112*90112) 40 7 1 102400 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma run8 : run2 DD w8 3459 10000 3459 80000 317 1000 (71680*71680) (527360*527360) 40 8 6 102400 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma run8s : run2 DD w8 3459 10000 3459 80000 919 1000 (71680*71680) (89088*89088) 40 10 1 102400 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma posF : Forall (fun t => let '(c,a,b) := t in (0 <= c)%Z) wF. Proof. repeat (apply Forall_cons; [vm_compute; discriminate|]); apply Forall_nil. Qed.
Lemma pos9 : Forall (fun t => let '(c,a,b) := t in (0 <= c)%Z) w9. Proof. repeat (apply Forall_cons; [vm_compute; discriminate|]); apply Forall_nil. Qed.
Lemma pos8 : Forall (fun t => let '(c,a,b) := t in (0 <= c)%Z) w8. Proof. repeat (apply Forall_cons; [vm_compute; discriminate|]); apply Forall_nil. Qed.
Lemma ampF : amp wF = 1025/100. Proof. unfold amp, wF. cbn [fold_right]. lra. Qed.
Lemma amp9 : amp w9 = 781/1000. Proof. unfold amp, w9. cbn [fold_right]. lra. Qed.
Lemma amp8 : amp w8 = 7423/10000. Proof. unfold amp, w8. cbn [fold_right]. lra. Qed.

Theorem ineqF x y r : 0 < r -> r*r = x*x+y*y -> 3365/1000 + Wv wF x y <= /r*/r*/r - 2*/r + 233/100*(r*r).
Proof.
intros P E. destruct (Rle_dec r (35/100)) as [L1|L1]; [|destruct (Rle_dec (25/10) r) as [L2|L2]].
1,2: apply Rle_trans with (3365/1000 + 1025/100); [assert (W := Wv_le wF posF x y); rewrite ampF in W; lra|apply ends with (ri := 35/100) (ro := 25/10); first [lra|left; lra|right; lra]].
left. replace (2*/r) with (2/1*/r) by lra. refine (run2_ok DD eq_refl wF 2 1 233 100 3365 1000 _ eq_refl eq_refl eq_refl _ _ 40 6 5 51200 eq_refl _ runF _ x y r P E _); try lia; [sml|unfold DD; rewrite !mult_IZR; nra].
Qed.
Theorem ineq9 x y r : 0 < r -> r*r = x*x+y*y -> 295/1000 + Wv w9 x y <= /r*/r*/r - 371/1000*/r + 371/9000*(r*r).
Proof.
intros P E. destruct (Rle_dec r (70/100)) as [L1|L1]; [|destruct (Rle_dec (530/100) r) as [L2|L2]].
1,2: apply Rle_trans with (295/1000 + 781/1000); [assert (W := Wv_le w9 pos9 x y); rewrite amp9 in W; lra|apply ends with (ri := 70/100) (ro := 530/100); first [lra|left; lra|right; lra]].
left. refine (run2_ok DD eq_refl w9 371 1000 371 9000 295 1000 _ eq_refl eq_refl eq_refl _ _ 40 7 6 102400 eq_refl _ run9 _ x y r P E _); try lia; [sml|unfold DD; rewrite !mult_IZR; nra].
Qed.
Theorem ineq9s x y r : 0 < r -> r < 88/100 -> r*r = x*x+y*y -> 75/100 + Wv w9 x y <= /r*/r*/r - 371/1000*/r + 371/9000*(r*r).
Proof.
intros P Q E. destruct (Rle_dec r (70/100)) as [L1|L1].
apply Rle_trans with (75/100 + 781/1000); [assert (W := Wv_le w9 pos9 x y); rewrite amp9 in W; lra|apply ends with (ri := 70/100) (ro := 700/100); first [lra|left; lra|right; lra]].
left. refine (run2_ok DD eq_refl w9 371 1000 371 9000 75 100 _ eq_refl eq_refl eq_refl _ _ 40 7 1 102400 eq_refl _ run9s _ x y r P E _); try lia; [sml|unfold DD; rewrite !mult_IZR; nra].
Qed.
Theorem ineq8 x y r : 0 < r -> r*r = x*x+y*y -> 317/1000 + Wv w8 x y <= /r*/r*/r - 3459/10000*/r + 3459/80000*(r*r).
Proof.
intros P E. destruct (Rle_dec r (70/100)) as [L1|L1]; [|destruct (Rle_dec (515/100) r) as [L2|L2]].
1,2: apply Rle_trans with (317/1000 + 7423/10000); [assert (W := Wv_le w8 pos8 x y); rewrite amp8 in W; lra|apply ends with (ri := 70/100) (ro := 515/100); first [lra|left; lra|right; lra]].
left. refine (run2_ok DD eq_refl w8 3459 10000 3459 80000 317 1000 _ eq_refl eq_refl eq_refl _ _ 40 8 6 102400 eq_refl _ run8 _ x y r P E _); try lia; [sml|unfold DD; rewrite !mult_IZR; nra].
Qed.
Theorem ineq8s x y r : 0 < r -> r < 87/100 -> r*r = x*x+y*y -> 919/1000 + Wv w8 x y <= /r*/r*/r - 3459/10000*/r + 3459/80000*(r*r).
Proof.
intros P Q E. destruct (Rle_dec r (70/100)) as [L1|L1].
apply Rle_trans with (919/1000 + 7423/10000); [assert (W := Wv_le w8 pos8 x y); rewrite amp8 in W; lra|apply ends with (ri := 70/100) (ro := 700/100); first [lra|left; lra|right; lra]].
left. refine (run2_ok DD eq_refl w8 3459 10000 3459 80000 919 1000 _ eq_refl eq_refl eq_refl _ _ 40 10 1 102400 eq_refl _ run8s _ x y r P E _); try lia; [sml|unfold DD; rewrite !mult_IZR; nra].
Qed.
