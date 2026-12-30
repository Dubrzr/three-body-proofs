(* Resultat XLI. L'autre cote par symetrie miroir, et l'existence du corps de densite minimale. *)
From Coq Require Import Reals Lra Lia Psatz ZArith. From Coquelicot Require Import Coquelicot. Require Import Expo41 Ecarts41 Images41 Bilan41 Fractions41 Coeur41 Densite41. Open Scope R_scope.
Lemma argmin (F:nat->R) N : (0<N)%nat -> exists q, (q<N)%nat /\ forall p, (p<N)%nat -> F q<=F p.
Proof. induction N as [|N IH]; intro H. lia. destruct N as [|N]. exists O. split. lia. intros p Hp. replace p with O by lia. lra.
 destruct (IH ltac:(lia)) as [q [Hq M]]. destruct (Rle_dec (F q) (F (S N))) as [L|L]. exists q. split. lia. intros p Hp. destruct (Nat.eq_dec p (S N)) as [->|n]; auto. apply M. lia.
 exists (S N). split. lia. intros p Hp. destruct (Nat.eq_dec p (S N)) as [->|n]. lra. pose proof (M p ltac:(lia)). lra. Qed.
Section M.
Variables (j:nat)(t w:Z->R)(c:R). Let n := (#j+2)%Z.
Hypothesis H1 : forall k, t k<t (k+1)%Z. Hypothesis H2 : forall k, t (k+n)%Z = t k+2*PI.
Hypothesis H3 : forall k, 0<w k. Hypothesis H4 : forall k, w (k+n)%Z = w k.
Hypothesis HR : forall i, som (fun k=>w (i+1+#k)%Z*ff (t (i+1+#k)%Z-t i)) (S j) = c.
Hypothesis HT : forall i, som (fun k=>w (i+1+#k)%Z*fd (t (i+1+#k)%Z-t i)) (S j) = 0.
Let t' k := -t (-k)%Z. Let w' k := w (-k)%Z.
Lemma M1 k : t' k<t' (k+1)%Z. Proof. unfold t'. pose proof (H1 (-(k+1))%Z). replace (-(k+1)+1)%Z with (-k)%Z in H by ring. lra. Qed.
Lemma M2 k : t' (k+n)%Z = t' k+2*PI. Proof. unfold t'. pose proof (H2 (-(k+n))%Z). replace (-(k+n)+n)%Z with (-k)%Z in H by ring. lra. Qed.
Lemma M4 k : w' (k+n)%Z = w' k. Proof. unfold w'. pose proof (H4 (-(k+n))%Z). replace (-(k+n)+n)%Z with (-k)%Z in H by ring. auto. Qed.
Lemma indice i k : (k<S j)%nat -> (-i+1+#(S j-1-k))%Z = (-(i+1+#k)+n)%Z. Proof. intro H. unfold n. lia. Qed.
Lemma MR i : som (fun k=>w' (i+1+#k)%Z*ff (t' (i+1+#k)%Z-t' i)) (S j) = c.
Proof. rewrite <-(HR (-i)%Z). rewrite (som_rev (fun k=>w (-i+1+#k)%Z*ff (t (-i+1+#k)%Z-t (-i)%Z))). apply som_ext. intros k Hk. cbv beta. rewrite indice by auto. rewrite H2, H4. unfold w', t'. f_equal. rewrite <-ff_sym. f_equal. ring. Qed.
Lemma MT i : som (fun k=>w' (i+1+#k)%Z*fd (t' (i+1+#k)%Z-t' i)) (S j) = 0.
Proof. pose proof (HT (-i)%Z) as E. rewrite (som_rev (fun k=>w (-i+1+#k)%Z*fd (t (-i+1+#k)%Z-t (-i)%Z))) in E.
 rewrite (som_ext _ (fun k=>(-1)*(w' (i+1+#k)%Z*fd (t' (i+1+#k)%Z-t' i)))) in E. rewrite som_scal in E. lra. intros k Hk. cbv beta. rewrite indice by auto. rewrite H2, H4. unfold w', t'. replace (t (-(i+1+#k))%Z+2*PI-t (-i)%Z) with (2*PI-(-t (-(i+1+#k))%Z--t (-i)%Z)) by ring. rewrite fd_sym. ring. Qed.
Theorem cyclique : (forall k, t (k+1)%Z-t k = 2*PI/IZR n) /\ (forall k q, w k = w q).
Proof. set (N:=(j+2)%nat). assert (Nn: #N = n) by (unfold N, n; lia).
 set (e1:=fun k=>w k/(t (k+1)%Z-t k)). set (e2:=fun k=>w k/(t k-t (k-1)%Z)).
 assert (P1: forall k, e1 (k+n)%Z = e1 k). { intro k. unfold e1. replace (k+n+1)%Z with (k+1+n)%Z by ring. rewrite !H2, H4. f_equal. ring. }
 assert (P2: forall k, e2 (k+n)%Z = e2 k). { intro k. unfold e2. replace (k+n-1)%Z with (k-1+n)%Z by ring. rewrite !H2, H4. f_equal. ring. }
 set (F:=fun q:nat=>if lt_dec q N then e1 (#q) else e2 (#(q-N))). destruct (argmin F (2*N) ltac:(unfold N; lia)) as [q [Hq Mq]].
 assert (n0: (0<n)%Z) by (unfold n; lia).
 assert (A1: forall k, F q<=e1 k). { intro k. rewrite (per j e1 P1 k). fold n. pose proof (Z.mod_pos_bound k n n0) as B. set (z:=(k mod n)%Z) in *. pose proof (Mq (Z.to_nat z) ltac:(lia)) as h. unfold F at 2 in h. destruct (lt_dec (Z.to_nat z) N); [|lia]. rewrite Z2Nat.id in h by lia. exact h. }
 assert (A2: forall k, F q<=e2 k). { intro k. rewrite (per j e2 P2 k). fold n. pose proof (Z.mod_pos_bound k n n0) as B. set (z:=(k mod n)%Z) in *. pose proof (Mq (Z.to_nat z+N)%nat ltac:(lia)) as h. unfold F at 2 in h. destruct (lt_dec (Z.to_nat z+N) N); [lia|]. replace (Z.to_nat z+N-N)%nat with (Z.to_nat z) in h by lia. rewrite Z2Nat.id in h by lia. exact h. }
 assert (G1: forall r k, r<=e1 k -> r*(t (k+1)%Z-t k)<=w k). { intros r k h. pose proof (H1 k). apply Rle_trans with (e1 k*(t (k+1)%Z-t k)). apply Rmult_le_compat_r; lra. right. unfold e1. field. lra. }
 assert (G2: forall r k, r<=e2 k -> r*(t k-t (k-1)%Z)<=w k). { intros r k h. pose proof (H1 (k-1)%Z) as h1. replace (k-1+1)%Z with k in h1 by ring. apply Rle_trans with (e2 k*(t k-t (k-1)%Z)). apply Rmult_le_compat_r; lra. right. unfold e2. field. lra. }
 destruct (lt_dec q N) as [L|L].
 - destruct (cas_droit j t w c H1 H2 H3 H4 HR HT (#q)) as [R W]. intro k. change (w (#q)/(t (#q+1)%Z-t (#q))) with (e1 (#q)). replace (e1 (#q)) with (F q) by (unfold F; destruct (lt_dec q N); [reflexivity|lia]). split; [apply G1, A1|apply G2, A2]. split. exact R. intros k p. now rewrite (W k), (W p).
 - set (i:=#(q-N)). assert (Fi: F q = e2 i) by (unfold F; destruct (lt_dec q N); [lia|reflexivity]).
   destruct (cas_droit j t' w' c M1 M2 (fun k=>H3 (-k)%Z) M4 MR MT (-i)%Z) as [R W].
   + intro k. assert (e: w' (-i)%Z/(t' (-i+1)%Z-t' (-i)%Z) = e2 i). { unfold w', t', e2. replace (- - i)%Z with i by ring. replace (-(-i+1))%Z with (i-1)%Z by ring. f_equal. ring. } rewrite e, <-Fi. unfold w', t'. split.
     replace (-t (-(k+1))%Z--t (-k)%Z) with (t (-k)%Z-t (-k-1)%Z) by (replace (-(k+1))%Z with (-k-1)%Z by ring; ring). apply G2, A2.
     replace (-t (-k)%Z--t (-(k-1))%Z) with (t (-k+1)%Z-t (-k)%Z) by (replace (-(k-1))%Z with (-k+1)%Z by ring; ring). apply G1, A1.
   + split. intro k. pose proof (R (-k-1)%Z) as r. unfold t' in r. replace (-(-k-1+1))%Z with k in r by ring. replace (-(-k-1))%Z with (k+1)%Z in r by ring. fold n in r. lra.
     intros k p. pose proof (W (-k)%Z) as a. pose proof (W (-p)%Z) as b. unfold w' in a, b. rewrite !Z.opp_involutive in a, b. congruence. Qed.
End M.
