(* Trois corps dans le plan : pour une famille de departs dont les mouvements restent bien separes, le mouvement existe pour tous les temps,
   depend continument du depart, et a des vitesses finales, dans l'avenir comme dans le passe. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot Topo1 Vis Prog26 Outil26 Demi. Import ListNotations. Open Scope R_scope.
Notation vec := (nat->R).
Definition oq_ := fun i => nth i o_pl 0%nat.
Lemma ok_p : okpb 14 p_pl = true /\ length o_pl = 14%nat /\ forallb (fun o => Nat.ltb o (length p_pl+14)) o_pl = true /\ forallb puro p_pl = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma Oq_ : okp 14 p_pl. Proof. apply okpb_ok,ok_p. Qed.
Lemma Oqo i : (i<14)%nat -> (oq_ i<length p_pl+14)%nat. Proof. intro Hi. destruct ok_p as [_ [Lo [Oo _]]]. rewrite forallb_forall in Oo. apply Nat.ltb_lt,Oo,nth_In. lia. Qed.
Lemma Pq_ : forallb puro p_pl = true. Proof. apply ok_p. Qed.
Notation cq := (ch p_pl oq_). Notation svq := (sv 14 p_pl oq_).
Definition dq (x:vec) : vec := fun i => match i with
 | 0%nat => x 4%nat | 1%nat => x 5%nat | 2%nat => x 6%nat | 3%nat => x 7%nat
 | 4%nat => -(x 11%nat+x 12%nat)*(x 0%nat*x 8%nat^3)-x 13%nat*((x 0%nat-x 2%nat)*x 10%nat^3)-x 13%nat*(x 2%nat*x 9%nat^3)
 | 5%nat => -(x 11%nat+x 12%nat)*(x 1%nat*x 8%nat^3)-x 13%nat*((x 1%nat-x 3%nat)*x 10%nat^3)-x 13%nat*(x 3%nat*x 9%nat^3)
 | 6%nat => -(x 12%nat+x 13%nat)*(x 2%nat*x 9%nat^3)+(x 11%nat*((x 0%nat-x 2%nat)*x 10%nat^3)-x 11%nat*(x 0%nat*x 8%nat^3))
 | 7%nat => -(x 12%nat+x 13%nat)*(x 3%nat*x 9%nat^3)+(x 11%nat*((x 1%nat-x 3%nat)*x 10%nat^3)-x 11%nat*(x 1%nat*x 8%nat^3))
 | 8%nat => -x 8%nat^3*(x 0%nat*x 4%nat+x 1%nat*x 5%nat) | 9%nat => -x 9%nat^3*(x 2%nat*x 6%nat+x 3%nat*x 7%nat)
 | 10%nat => -x 10%nat^3*((x 0%nat-x 2%nat)*(x 4%nat-x 6%nat)+(x 1%nat-x 3%nat)*(x 5%nat-x 7%nat)) | _ => 0 end.
Lemma c14 (Q:nat->Prop) : Q 0%nat -> Q 1%nat -> Q 2%nat -> Q 3%nat -> Q 4%nat -> Q 5%nat -> Q 6%nat -> Q 7%nat -> Q 8%nat -> Q 9%nat -> Q 10%nat -> Q 11%nat -> Q 12%nat -> Q 13%nat -> forall i, (i<14)%nat -> Q i.
Proof. intros. do 14 (destruct i as [|i]; [assumption|]). lia. Qed.
Lemma cq_eq x i : (i<14)%nat -> cq x i = dq x i.
Proof. revert i. apply c14; (match goal with |- ?a = ?b => let y := eval cbv [ch champ evR ev opA cs p_pl oq_ o_pl nth facR length Nat.add Nat.sub] in a in change (y = b) end); cbn [dq]; ring. Qed.
Definition derq (f:R->vec) A B := forall t, A<t<B -> forall i, (i<14)%nat -> is_derive (fun t => f t i) t (dq (f t) i).
Lemma svq_1 f A B : svq f A B -> derq f A B. Proof. intros H t Ht i Hi. rewrite <- cq_eq by auto. now apply H. Qed.
Lemma svq_2 f A B : derq f A B -> svq f A B. Proof. intros H t Ht i Hi. rewrite cq_eq by auto. now apply H. Qed.
(* les trois variables ka, kb, ks sont bien les inverses des trois distances *)
Definition Coh (x:vec) := (0<x 8%nat /\ x 8%nat^2*(x 0%nat^2+x 1%nat^2) = 1) /\ (0<x 9%nat /\ x 9%nat^2*(x 2%nat^2+x 3%nat^2) = 1) /\ (0<x 10%nat /\ x 10%nat^2*((x 0%nat-x 2%nat)^2+(x 1%nat-x 3%nat)^2) = 1).
Lemma inverse k x y : 0<k -> k^2*(x^2+y^2) = 1 -> 0<nr x y /\ k = /nr x y.
Proof. intros Hk H. assert (P: 0<x^2+y^2) by (assert (0<k^2) by (apply pow_lt; auto); apply Rnot_le_lt; intro N; nra). pose proof (nr_p x y P) as N0. pose proof (nr2 x y) as N2. split; auto. assert (E: (k*nr x y)*(k*nr x y) = 1) by (replace ((k*nr x y)*(k*nr x y)) with (k^2*(nr x y*nr x y)) by ring; rewrite N2; auto). assert (0<k*nr x y) by now apply Rmult_lt_0_compat. assert (k*nr x y = 1) by nra. apply Rmult_eq_reg_r with (nr x y); [|lra]. rewrite Rinv_l; lra. Qed.
Lemma inverse' x y : 0<nr x y -> 0</nr x y /\ (/nr x y)^2*(x^2+y^2) = 1.
Proof. intro H. split. now apply Rinv_0_lt_compat. rewrite <- nr2. field. lra. Qed.
Section Co.
Variables (f:R->vec) (A B:R). Hypotheses (Hf : svq f A B) (HAB : A<0<B) (H0 : Coh (f 0)).
Lemma cf t i : A<t<B -> (i<14)%nat -> continuous (fun t => f t i) t.
Proof. intros Ht Hi. apply (ex_derive_continuous (fun t => f t i)). eexists. now apply Hf. Qed.
Lemma un_k (r p z w k:R->R) : (forall t, A<t<B -> is_derive r t (p t)) -> (forall t, A<t<B -> is_derive z t (w t)) -> (forall t, A<t<B -> is_derive k t (-k t^3*(r t*p t+z t*w t))) -> (forall t, A<t<B -> ex_derive p t) -> (forall t, A<t<B -> ex_derive w t) ->
 0<k 0 -> k 0^2*(r 0^2+z 0^2) = 1 -> forall t, A<t<B -> 0<k t /\ k t^2*(r t^2+z t^2) = 1.
Proof. intros Dr Dz Dk Ep Ew K0 N0. assert (Nk: forall t, A<t<B -> k t^2*(r t^2+z t^2) = 1).
 { intros t Ht. assert (Q: k t^2*(r t^2+z t^2)-1 = 0); [|lra]. apply (lin0 (fun t => k t^2*(r t^2+z t^2)-1) (fun t => -2*k t^2*(r t*p t+z t*w t)) A B HAB); auto.
   - intros s Hs. apply dK; auto. - intros s Hs. apply cC2; auto; eexists; eauto. - lra. }
 intros t Ht. split; auto. revert t Ht. apply (signe k A B HAB); auto. intros s Hs. eapply cont_d. now apply Dk. intros s Hs E. pose proof (Nk s Hs) as K. rewrite E in K. lra. Qed.
Lemma coh t : A<t<B -> Coh (f t).
Proof. pose proof (svq_1 f A B Hf) as D. destruct H0 as [[a1 a2] [[b1 b2] [c1 c2]]].
 assert (Ex: forall i, (i<14)%nat -> forall t, A<t<B -> ex_derive (fun t => f t i) t) by (intros i Hi s Hs; eexists; now apply D).
 assert (Ds: forall i j, (i<14)%nat -> (j<14)%nat -> forall t, A<t<B -> is_derive (fun t => f t i-f t j) t (dq (f t) i-dq (f t) j)) by (intros i j Hi Hj s Hs; apply (is_derive_minus (fun t => f t i) (fun t => f t j)); now apply D).
 assert (Es: forall i j, (i<14)%nat -> (j<14)%nat -> forall t, A<t<B -> ex_derive (fun t => f t i-f t j) t) by (intros i j Hi Hj s Hs; eexists; now apply Ds).
 intro Ht. split; [|split].
 - apply (un_k (fun t => f t 0%nat) (fun t => f t 4%nat) (fun t => f t 1%nat) (fun t => f t 5%nat) (fun t => f t 8%nat)); auto; try (intros; apply Ex; auto; lia). intros s Hs; exact (D s Hs 0%nat ltac:(lia)). intros s Hs; exact (D s Hs 1%nat ltac:(lia)). intros s Hs; exact (D s Hs 8%nat ltac:(lia)).
 - apply (un_k (fun t => f t 2%nat) (fun t => f t 6%nat) (fun t => f t 3%nat) (fun t => f t 7%nat) (fun t => f t 9%nat)); auto; try (intros; apply Ex; auto; lia). intros s Hs; exact (D s Hs 2%nat ltac:(lia)). intros s Hs; exact (D s Hs 3%nat ltac:(lia)). intros s Hs; exact (D s Hs 9%nat ltac:(lia)).
 - apply (un_k (fun t => f t 0%nat-f t 2%nat) (fun t => f t 4%nat-f t 6%nat) (fun t => f t 1%nat-f t 3%nat) (fun t => f t 5%nat-f t 7%nat) (fun t => f t 10%nat)); auto; try (intros; apply Es; auto; lia). intros s Hs; exact (Ds 0%nat 2%nat ltac:(lia) ltac:(lia) s Hs). intros s Hs; exact (Ds 1%nat 3%nat ltac:(lia) ltac:(lia) s Hs). intros s Hs; exact (D s Hs 10%nat ltac:(lia)). Qed.
Lemma mst t i : A<t<B -> (11<=i<14)%nat -> f t i = f 0 i.
Proof. intros Ht Hi. apply (cst0 (fun t => f t i) A B HAB); auto. intros s Hs. pose proof (svq_1 f A B Hf s Hs i ltac:(lia)) as D. destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]; try lia; exact D. Qed.
End Co.
Lemma cub k x y : 0<nr x y -> k = /nr x y -> forall z, z*k^3 = z/nr x y^3. Proof. intros H -> z. field. lra. Qed.
Section So.
Variables m1 m2 m3 eps : R. Variables (f:R->vec) (A B:R). Hypotheses (Hf : svq f A B) (HAB : A<0<B) (H0 : Coh (f 0)) (Hm : f 0 11%nat = eps*m1 /\ f 0 12%nat = eps*m2 /\ f 0 13%nat = eps*m3).
Lemma nq t : A<t<B -> (0<nr (f t 0%nat) (f t 1%nat) /\ f t 8%nat = /nr (f t 0%nat) (f t 1%nat)) /\ (0<nr (f t 2%nat) (f t 3%nat) /\ f t 9%nat = /nr (f t 2%nat) (f t 3%nat)) /\ (0<nr (f t 0%nat-f t 2%nat) (f t 1%nat-f t 3%nat) /\ f t 10%nat = /nr (f t 0%nat-f t 2%nat) (f t 1%nat-f t 3%nat)).
Proof. intro Ht. destruct (coh f A B Hf HAB H0 t Ht) as [[a1 a2] [[b1 b2] [c1 c2]]]. split; [|split]; now apply inverse. Qed.
Lemma av : Sol m1 m2 m3 eps B (fun t => f t 0%nat) (fun t => f t 1%nat) (fun t => f t 2%nat) (fun t => f t 3%nat) (fun t => f t 4%nat) (fun t => f t 5%nat) (fun t => f t 6%nat) (fun t => f t 7%nat).
Proof. intros t Ht. assert (Ht': A<t<B) by lra. destruct (nq t Ht') as [[Na Ka] [[Nb Kb] [Ns Ks]]]. pose proof (svq_1 f A B Hf t Ht') as D. destruct Hm as [h1 [h2 h3]]. assert (g1: f t 11%nat = eps*m1) by (rewrite (mst f A B Hf HAB) by (auto; lia); auto). assert (g2: f t 12%nat = eps*m2) by (rewrite (mst f A B Hf HAB) by (auto; lia); auto). assert (g3: f t 13%nat = eps*m3) by (rewrite (mst f A B Hf HAB) by (auto; lia); auto).
 pose proof (cub _ _ _ Na Ka) as Ca. pose proof (cub _ _ _ Nb Kb) as Cb. pose proof (cub _ _ _ Ns Ks) as Cs. split. auto. split. split; [exact (D 0%nat ltac:(lia))|split; [exact (D 1%nat ltac:(lia))|split; [exact (D 2%nat ltac:(lia))|exact (D 3%nat ltac:(lia))]]].
 repeat rewrite <- Ca. repeat rewrite <- Cb. repeat rewrite <- Cs. split; [|split; [|split]].
 - replace (eps*(-(m1+m2)*(f t 0%nat*f t 8%nat^3)-m3*((f t 0%nat-f t 2%nat)*f t 10%nat^3)-m3*(f t 2%nat*f t 9%nat^3))) with (dq (f t) 4%nat) by (cbn [dq]; rewrite g1,g2,g3; ring). exact (D 4%nat ltac:(lia)).
 - replace (eps*(-(m1+m2)*(f t 1%nat*f t 8%nat^3)-m3*((f t 1%nat-f t 3%nat)*f t 10%nat^3)-m3*(f t 3%nat*f t 9%nat^3))) with (dq (f t) 5%nat) by (cbn [dq]; rewrite g1,g2,g3; ring). exact (D 5%nat ltac:(lia)).
 - replace (eps*(-(m2+m3)*(f t 2%nat*f t 9%nat^3)+(m1*((f t 0%nat-f t 2%nat)*f t 10%nat^3)-m1*(f t 0%nat*f t 8%nat^3)))) with (dq (f t) 6%nat) by (cbn [dq]; rewrite g1,g2,g3; ring). exact (D 6%nat ltac:(lia)).
 - replace (eps*(-(m2+m3)*(f t 3%nat*f t 9%nat^3)+(m1*((f t 1%nat-f t 3%nat)*f t 10%nat^3)-m1*(f t 1%nat*f t 8%nat^3)))) with (dq (f t) 7%nat) by (cbn [dq]; rewrite g1,g2,g3; ring). exact (D 7%nat ltac:(lia)). Qed.
Lemma dneg (g:R->R) t l : is_derive g (-t) l -> is_derive (fun t => g (-t)) t (-l).
Proof. intro D. replace (-l) with (-1*l) by ring. apply (is_derive_comp g (fun t => -t) t l (-1)); auto. auto_derive; auto; ring. Qed.
Lemma dneg2 (g:R->R) t l : is_derive g (-t) l -> is_derive (fun t => -g (-t)) t l.
Proof. intro D. replace l with (- (-l)) by ring. apply (is_derive_opp (fun t => g (-t)) t (-l)). now apply dneg. Qed.
(* le passe : on renverse le temps, et on echange 1 et 3 *)
Lemma ap : Sol m3 m2 m1 eps (-A) (fun t => f (-t) 2%nat) (fun t => f (-t) 3%nat) (fun t => f (-t) 0%nat) (fun t => f (-t) 1%nat) (fun t => -f (-t) 6%nat) (fun t => -f (-t) 7%nat) (fun t => -f (-t) 4%nat) (fun t => -f (-t) 5%nat).
Proof. intros t Ht. assert (Ht': A < -t < B) by lra. destruct (nq (-t) Ht') as [[Na Ka] [[Nb Kb] [Ns Ks]]]. pose proof (svq_1 f A B Hf (-t) Ht') as D. destruct Hm as [h1 [h2 h3]]. set (x := f (-t)) in *. assert (g1: x 11%nat = eps*m1) by (unfold x; rewrite (mst f A B Hf HAB) by (auto; lia); auto). assert (g2: x 12%nat = eps*m2) by (unfold x; rewrite (mst f A B Hf HAB) by (auto; lia); auto). assert (g3: x 13%nat = eps*m3) by (unfold x; rewrite (mst f A B Hf HAB) by (auto; lia); auto).
 pose proof (cub _ _ _ Na Ka) as Ca. pose proof (cub _ _ _ Nb Kb) as Cb. pose proof (cub _ _ _ Ns Ks) as Cs. assert (En: nr (x 2%nat-x 0%nat) (x 3%nat-x 1%nat) = nr (x 0%nat-x 2%nat) (x 1%nat-x 3%nat)). { rewrite <- nr_opp. f_equal; ring. }
 split. change (0<nr (x 2%nat) (x 3%nat) /\ 0<nr (x 0%nat) (x 1%nat) /\ 0<nr (x 2%nat-x 0%nat) (x 3%nat-x 1%nat)). rewrite En. auto. split. split; [|split; [|split]]; apply (dneg (fun t => f t _)); [exact (D 2%nat ltac:(lia))|exact (D 3%nat ltac:(lia))|exact (D 0%nat ltac:(lia))|exact (D 1%nat ltac:(lia))].
 fold x. rewrite En. repeat rewrite <- Ca. repeat rewrite <- Cb. repeat rewrite <- Cs. split; [|split; [|split]].
 - replace (eps*(-(m3+m2)*(x 2%nat*x 9%nat^3)-m1*((x 2%nat-x 0%nat)*x 10%nat^3)-m1*(x 0%nat*x 8%nat^3))) with (dq x 6%nat) by (cbn [dq]; rewrite g1,g2,g3; ring). apply (dneg2 (fun t => f t 6%nat)). exact (D 6%nat ltac:(lia)).
 - replace (eps*(-(m3+m2)*(x 3%nat*x 9%nat^3)-m1*((x 3%nat-x 1%nat)*x 10%nat^3)-m1*(x 1%nat*x 8%nat^3))) with (dq x 7%nat) by (cbn [dq]; rewrite g1,g2,g3; ring). apply (dneg2 (fun t => f t 7%nat)). exact (D 7%nat ltac:(lia)).
 - replace (eps*(-(m2+m1)*(x 0%nat*x 8%nat^3)+(m3*((x 2%nat-x 0%nat)*x 10%nat^3)-m3*(x 2%nat*x 9%nat^3)))) with (dq x 4%nat) by (cbn [dq]; rewrite g1,g2,g3; ring). apply (dneg2 (fun t => f t 4%nat)). exact (D 4%nat ltac:(lia)).
 - replace (eps*(-(m2+m1)*(x 1%nat*x 8%nat^3)+(m3*((x 3%nat-x 1%nat)*x 10%nat^3)-m3*(x 3%nat*x 9%nat^3)))) with (dq x 5%nat) by (cbn [dq]; rewrite g1,g2,g3; ring). apply (dneg2 (fun t => f t 5%nat)). exact (D 5%nat ltac:(lia)). Qed.
End So.
