(* Echanger les corps 1 et 2 : un douzieme de huit reste un douzieme de huit, et le parametre p change de signe. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Lien4 Trois Huit5 Huit6 Huit7 Huit8. Require Import Statement9. Open Scope R_scope.
Notation sw := swap_1_and_2.
Definition ech12 (m:motion) : motion := Motion (fun i => x m (sw i)) (fun i => y m (sw i)) (fun i => vx m (sw i)) (fun i => vy m (sw i)).
Lemma sw_body i : body i -> body (sw i). Proof. intros [->|[->| ->]]; unfold body; cbn; auto. Qed.
Lemma sw_inj i j : body i -> body j -> i<>j -> sw i<>sw j. Proof. intros [->|[->| ->]] [->|[->| ->]] H; cbn; congruence. Qed.
Lemma dist_ech m i j t : dist (ech12 m) i j t = dist m (sw i) (sw j) t. Proof. reflexivity. Qed.
Lemma dist_sy m i j t : dist m i j t = dist m j i t. Proof. unfold dist. f_equal. ring. Qed.
Lemma force_ech m (c:nat->R->R) i t : body i -> force (ech12 m) (fun i => c (sw i)) i t = force m c (sw i) t.
Proof. intros [->|[->| ->]]; cbn [force sw]; unfold pull; rewrite !dist_ech; cbn [sw]; [reflexivity|reflexivity|ring]. Qed.
Lemma arc_ech m A B T : eight_arc m A B T -> eight_arc (ech12 m) A B T.
Proof. intros [a0 [t0 [tb [N [C [S K]]]]]]. split; [exact a0|split; [exact t0|split; [exact tb|split; [|split; [|split]]]]].
 - intros t Ht. destruct (N t Ht) as [N1 N2]. split. intros i j Hi Hj Hij. rewrite dist_ech. apply N1; auto using sw_body. now apply sw_inj. intros i Hi. destruct (N2 (sw i) (sw_body i Hi)) as [d1 [d2 [d3 d4]]]. cbn [x y vx vy ech12]. split; [exact d1|split; [exact d2|split]].
   change (is_derive (vx m (sw i)) t (force (ech12 m) (fun i => x m (sw i)) i t)). now rewrite force_ech. change (is_derive (vy m (sw i)) t (force (ech12 m) (fun i => y m (sw i)) i t)). now rewrite force_ech.
 - destruct C as [c1 [c2 [c3 [c4 [c5 c6]]]]]. unfold crossing; cbn [x y vx vy ech12 sw]. repeat split; lra.
 - destruct S as [S|[S|S]]; [right; left; exact S|left; exact S|right; right]. destruct S as [s1 [s2 s3]]. unfold symmetric_apex; rewrite !dist_ech; cbn [x y vx vy ech12 sw]. repeat split; [now symmetry|lra|lra].
 - intros t Ht Z. apply (K t Ht). unfold aligned in *. cbn [x y ech12 sw] in Z. lra. Qed.
Lemma pq_ech m : crossing m 0 -> pA (ech12 m) = -pA m /\ qA (ech12 m) = -qA m.
Proof. intros [c1 [c2 [c3 [c4 [c5 c6]]]]]. assert (Er: rA (ech12 m) = rA m). { unfold rA,ecart. cbn [fr X Y ech12 x y sw]. f_equal. replace (x m 3%nat 0-x m 1%nat 0) with (-(x m 3%nat 0-x m 2%nat 0)) by lra. replace (y m 3%nat 0-y m 1%nat 0) with (-(y m 3%nat 0-y m 2%nat 0)) by lra. ring. }
 assert (Es: srA (ech12 m) = srA m) by (unfold srA; now rewrite Er). assert (Ec: cA (ech12 m) = -cA m) by (unfold cA; rewrite Er; cbn [Yn fr X ech12 x sw]; replace (x m 3%nat 0-x m 1%nat 0) with (-(x m 3%nat 0-x m 2%nat 0)) by lra; unfold Rdiv; ring). assert (Et: sA (ech12 m) = -sA m) by (unfold sA; rewrite Er; cbn [Yn fr Y ech12 y sw]; replace (y m 3%nat 0-y m 1%nat 0) with (-(y m 3%nat 0-y m 2%nat 0)) by lra; unfold Rdiv; ring).
 unfold pA,qA. rewrite Es,Ec,Et. cbn [Yn fr U V ech12 vx vy sw]. rewrite c3,c4. split; ring. Qed.
