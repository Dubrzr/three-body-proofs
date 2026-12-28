(* Une image dont l'inverse est lipschitzien garde une aire non nulle. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool ClassicalChoice Classical. From Coquelicot Require Import Coquelicot. Require Import Serie Kam2. Open Scope R_scope.
Definition pr2 (d:R) (z z':R*R) := Rabs (fst z-fst z')<=d /\ Rabs (snd z-snd z')<=d.
Theorem aire_lip (A B:R*R->Prop) (f:R*R->R*R) K c : 0<K -> (forall z, A z -> B (f z)) -> (forall z z' d, A z -> A z' -> 0<=d -> pr2 d (f z) (f z') -> pr2 (K*d) z z') ->
 (forall (Cv:nat->R*R*R) t, recouvre Cv A -> ser (fun n => snd (Cv n)*snd (Cv n)) t -> c<=t) -> forall (Cv:nat->R*R*R) t, recouvre Cv B -> ser (fun n => snd (Cv n)*snd (Cv n)) t -> c/(16*(K*K))<=t.
Proof. intros K0 Hf HL HA Cv t [Pn RB] Ht. assert (X: forall n, exists z0, forall z, A z -> (let '(x,y,h) := Cv n in x<fst (f z)<x+h /\ y<snd (f z)<y+h) -> pr2 (K*snd (Cv n)) z z0).
 { intro n. destruct (classic (exists z0, A z0 /\ (let '(x,y,h) := Cv n in x<fst (f z0)<x+h /\ y<snd (f z0)<y+h))) as [[z0 [A0 I0]]|N].
   - exists z0. intros z Az Iz. apply HL; auto. destruct (Cv n) as [[x y] h] eqn:E. cbn [snd]. unfold pr2. split; apply Rabs_le; lra.
   - exists (0,0). intros z Az Iz. exfalso. apply N. exists z. auto. }
 apply choice in X as [cn Hcn]. set (Cv' := fun n => (fst (cn n)-2*K*snd (Cv n),snd (cn n)-2*K*snd (Cv n),4*K*snd (Cv n))).
 assert (Q: c<=16*(K*K)*t). { apply (HA Cv'). split.
   - intro n. cbn [Cv' snd]. apply Rmult_le_pos; auto. lra.
   - intros z Az. destruct (RB (f z) (Hf z Az)) as [n Hn]. exists n. destruct (Hcn n z Az Hn) as [h1 h2]. assert (hp: 0<snd (Cv n)) by (destruct (Cv n) as [[x y] h]; cbn [snd]; lra). unfold Cv'. assert (kp: 0<K*snd (Cv n)) by now apply Rmult_lt_0_compat. apply Rabs_le_between in h1,h2. split; lra.
   - apply (is_series_ext (fun n => 16*(K*K)*(snd (Cv n)*snd (Cv n)))). intro n. change (16*(K*K)*(snd (Cv n)*snd (Cv n)) = (4*K*snd (Cv n))*(4*K*snd (Cv n))). ring. exact (is_series_scal_l (16*(K*K)) _ t Ht). }
 assert (kk: 0<16*(K*K)) by nra. apply Rmult_le_reg_r with (16*(K*K)); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. Qed.
