(* Developpements a l'ordre 3 en un parametre s : ils suivent l'equation prolongee. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot. Require Import Gen1 Gen2 Gen5. Import ListNotations. Open Scope R_scope.
Record jt := Jt { j0:R; j1:R; j2:R; j3:R }.
Definition jv (s:R) (a:jt) := j0 a+s*(j1 a+s*(j2 a+s*j3 a)).
Definition jad a b := Jt (j0 a+j0 b) (j1 a+j1 b) (j2 a+j2 b) (j3 a+j3 b).
Definition jsu a b := Jt (j0 a-j0 b) (j1 a-j1 b) (j2 a-j2 b) (j3 a-j3 b).
Definition jmu a b := Jt (j0 a*j0 b) (j0 a*j1 b+j1 a*j0 b) (j0 a*j2 b+j1 a*j1 b+j2 a*j0 b) (j0 a*j3 b+j1 a*j2 b+j2 a*j1 b+j3 a*j0 b).
Definition jfa c a := Jt (IZR c*j0 a) (IZR c*j1 a) (IZR c*j2 a) (IZR c*j3 a).
Definition jb (a:jt) M := Rabs (j0 a)<=M /\ Rabs (j1 a)<=M /\ Rabs (j2 a)<=M /\ Rabs (j3 a)<=M.
Definition evJ := ev jt jad jsu jmu jfa. Definition opJ := opA jt jad jsu jmu jfa.
Definition p4 (s:R) := s*s*(s*s).
Lemma p40 s : 0<=p4 s. Proof. unfold p4. apply Rmult_le_pos; nra. Qed.
Lemma jv_b s a M : 0<=M -> Rabs s<=1 -> jb a M -> Rabs (jv s a)<=4*M.
Proof. intros M0 Hs [a0 [a1 [a2 a3]]]. unfold jv. assert (Q: forall x y m, Rabs x<=M -> Rabs y<=m -> Rabs (x+s*y)<=M+m). { intros x y m hx hy. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_mult. pose proof (Rabs_pos y). pose proof (Rabs_pos s). assert (Rabs s*Rabs y<=1*m) by (apply Rmult_le_compat; auto). lra. }
 replace (4*M) with (M+(M+(M+M))) by ring. apply Q; auto. Qed.
Lemma jmu_b a b M : 0<=M -> jb a M -> jb b M -> jb (jmu a b) (4*(M*M)).
Proof. intros M0 [a0 [a1 [a2 a3]]] [b0 [b1 [b2 b3]]]. assert (Q: forall x y, Rabs x<=M -> Rabs y<=M -> Rabs (x*y)<=M*M) by (intros; rewrite Rabs_mult; apply Rmult_le_compat; auto using Rabs_pos). assert (MM: 0<=M*M) by now apply Rmult_le_pos.
 repeat split; cbn [j0 j1 j2 j3 jmu].
 - pose proof (Q _ _ a0 b0). lra.
 - eapply Rle_trans; [apply Rabs_triang|]. pose proof (Q _ _ a0 b1). pose proof (Q _ _ a1 b0). lra.
 - eapply Rle_trans; [apply Rabs_triang|]. eapply Rle_trans; [apply Rplus_le_compat_r,Rabs_triang|]. pose proof (Q _ _ a0 b2). pose proof (Q _ _ a1 b1). pose proof (Q _ _ a2 b0). lra.
 - eapply Rle_trans; [apply Rabs_triang|]. eapply Rle_trans; [apply Rplus_le_compat_r; eapply Rle_trans; [apply Rabs_triang|apply Rplus_le_compat_r,Rabs_triang]|]. pose proof (Q _ _ a0 b3). pose proof (Q _ _ a1 b2). pose proof (Q _ _ a2 b1). pose proof (Q _ _ a3 b0). lra. Qed.
Lemma jmu_v s a b M : 0<=M -> Rabs s<=1 -> jb a M -> jb b M -> Rabs (jv s a*jv s b-jv s (jmu a b))<=6*(M*M)*p4 s.
Proof. intros M0 Hs [a0 [a1 [a2 a3]]] [b0 [b1 [b2 b3]]]. replace (jv s a*jv s b-jv s (jmu a b)) with (p4 s*(j1 a*j3 b+j2 a*j2 b+j3 a*j1 b+s*(j2 a*j3 b+j3 a*j2 b+s*(j3 a*j3 b)))) by (unfold jv,jmu,p4; cbn [j0 j1 j2 j3]; ring).
 assert (Q: forall x y, Rabs x<=M -> Rabs y<=M -> Rabs (x*y)<=M*M) by (intros; rewrite Rabs_mult; apply Rmult_le_compat; auto using Rabs_pos). assert (MM: 0<=M*M) by now apply Rmult_le_pos.
 assert (Q2: forall x m, 0<=m -> Rabs x<=m -> Rabs (s*x)<=m). { intros x m m0 hx. rewrite Rabs_mult. rewrite <- (Rmult_1_l m). apply Rmult_le_compat; auto using Rabs_pos. }
 rewrite Rabs_mult,(Rabs_right (p4 s)) by (apply Rle_ge,p40). rewrite Rmult_comm. apply Rmult_le_compat_r. apply p40. replace (6*(M*M)) with (M*M+M*M+M*M+(M*M+M*M+M*M)) by ring.
 eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto.
 apply Q2. lra. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. Qed.
(* une operation, puis un programme *)
Definition pj (n:nat) (s:R) (E:env R) (e:env jt) (M D:R) := forall i b, (i<n)%nat -> jb (e i b) M /\ Rabs (E i b-jv s (e i b))<=D*p4 s.
Lemma pj_op o n M D : okop n o -> 0<=M -> 0<=D -> exists M' D', M<=M' /\ D<=D' /\ forall s E e, Rabs s<=1 -> pj n s E e M D -> forall b, jb (opJ o e b) M' /\ Rabs (opR o E b-jv s (opJ o e b))<=D'*p4 s.
Proof. intros O M0 D0. set (c := match o with Fa c _ => Rabs (IZR c) | _ => 0 end). assert (c0: 0<=c) by (unfold c; destruct o; try lra; apply Rabs_pos). exists (2*M+c*M+4*(M*M)),(2*D+c*D+(6*(M*M)+2*(4*M+D)*D)).
 assert (MM: 0<=M*M) by now apply Rmult_le_pos. assert (cM: 0<=c*M) by now apply Rmult_le_pos. assert (cD: 0<=c*D) by now apply Rmult_le_pos. assert (T1: 0<=2*(4*M+D)*D) by (apply Rmult_le_pos; lra).
 split. lra. split. lra. intros s E e Hs H b. pose proof (p40 s) as p0. assert (p1: p4 s<=1). { unfold p4. assert (s*s<=1). { apply Rabs_le_between in Hs. nra. } assert (0<=s*s) by nra. nra. }
 assert (Mo: forall x N, jb x N -> N<=2*M+c*M+4*(M*M) -> jb x (2*M+c*M+4*(M*M))) by (intros x N [h0 [h1 [h2 h3]]] L; repeat split; lra).
 assert (Do: forall x N, Rabs x<=N*p4 s -> N<=2*D+c*D+(6*(M*M)+2*(4*M+D)*D) -> Rabs x<=(2*D+c*D+(6*(M*M)+2*(4*M+D)*D))*p4 s) by (intros x N h L; eapply Rle_trans; [exact h|now apply Rmult_le_compat_r]).
 assert (PR: forall i bi j bj, (i<n)%nat -> (j<n)%nat -> jb (jmu (e i bi) (e j bj)) (2*M+c*M+4*(M*M)) /\ Rabs (E i bi*E j bj-jv s (jmu (e i bi) (e j bj)))<=(2*D+c*D+(6*(M*M)+2*(4*M+D)*D))*p4 s).
 { intros i bi j bj Hi Hj. destruct (H i bi Hi) as [a1 a2]. destruct (H j bj Hj) as [b1 b2]. split. apply (Mo _ (4*(M*M))); [now apply jmu_b|lra]. apply (Do _ (6*(M*M)+2*(4*M+D)*D)); [|lra]. pose proof (jmu_v s _ _ M M0 Hs a1 b1) as Q. pose proof (jv_b s _ M M0 Hs a1) as Va. pose proof (jv_b s _ M M0 Hs b1) as Vb.
   set (x := E i bi) in *. set (y := E j bj) in *. set (u := jv s (e i bi)) in *. set (v := jv s (e j bj)) in *. replace (x*y-jv s (jmu (e i bi) (e j bj))) with ((u*v-jv s (jmu (e i bi) (e j bj)))+((x-u)*y+u*(y-v))) by ring.
   assert (By: Rabs y<=4*M+D). { replace y with (v+(y-v)) by ring. eapply Rle_trans; [apply Rabs_triang|]. assert (D*p4 s<=D*1) by (apply Rmult_le_compat_l; lra). lra. }
   eapply Rle_trans; [apply Rabs_triang|]. rewrite Rmult_plus_distr_r. apply Rplus_le_compat; auto. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult.
   assert (h1: Rabs (x-u)*Rabs y<=D*p4 s*(4*M+D)) by (apply Rmult_le_compat; auto using Rabs_pos). assert (h2: Rabs u*Rabs (y-v)<=(4*M+D)*(D*p4 s)) by (apply Rmult_le_compat; auto using Rabs_pos; lra). lra. }
 destruct o as [i j|i j|i j|i j|i j|k i]; cbn [okop] in O; unfold opJ,opR; cbn [opA].
 - destruct O as [Hi Hj]. destruct (H i b Hi) as [[a0 [a1 [a2 a3]]] a4]. destruct (H j b Hj) as [[b0 [b1 [b2 b3]]] b4]. split. apply (Mo _ (2*M)); [|lra]. repeat split; cbn [jad j0 j1 j2 j3]; (eapply Rle_trans; [apply Rabs_triang|lra]). apply (Do _ (2*D)); [|lra]. replace (E i b+E j b-jv s (jad (e i b) (e j b))) with ((E i b-jv s (e i b))+(E j b-jv s (e j b))) by (unfold jv,jad; cbn [j0 j1 j2 j3]; ring). eapply Rle_trans; [apply Rabs_triang|]. lra.
 - destruct O as [Hi Hj]. destruct (H i b Hi) as [[a0 [a1 [a2 a3]]] a4]. destruct (H j b Hj) as [[b0 [b1 [b2 b3]]] b4]. split. apply (Mo _ (2*M)); [|lra]. repeat split; cbn [jsu j0 j1 j2 j3]; unfold Rminus; (eapply Rle_trans; [apply Rabs_triang|rewrite Rabs_Ropp; lra]). apply (Do _ (2*D)); [|lra]. replace (E i b-E j b-jv s (jsu (e i b) (e j b))) with ((E i b-jv s (e i b))+-(E j b-jv s (e j b))) by (unfold jv,jsu; cbn [j0 j1 j2 j3]; ring). eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra.
 - destruct O. now apply PR. - destruct O. now apply PR. - destruct O. now apply PR.
 - destruct (H i b O) as [[a0 [a1 [a2 a3]]] a4]. split. apply (Mo _ (c*M)); [|lra]. repeat split; cbn [jfa j0 j1 j2 j3]; rewrite Rabs_mult; apply Rmult_le_compat_l; auto; apply Rabs_pos. apply (Do _ (c*D)); [|lra]. unfold facR. replace (IZR k*E i b-jv s (jfa k (e i b))) with (IZR k*(E i b-jv s (e i b))) by (unfold jv,jfa; cbn [j0 j1 j2 j3]; ring). rewrite Rabs_mult,Rmult_assoc. apply Rmult_le_compat_l; auto. Qed.
Lemma pj_ev p : forall n M D, okp n p -> 0<=M -> 0<=D -> exists M' D', 0<=M' /\ 0<=D' /\ forall s E e, Rabs s<=1 -> pj n s E e M D -> pj (length p+n) s (evR p E) (evJ p e) M' D'.
Proof. induction p as [|o p IH]; intros n M D O M0 D0. exists M,D. repeat split; auto; now apply H0. destruct O as [O1 O2]. destruct (pj_op o n M D O1 M0 D0) as [M1 [D1 [m1 [d1 H1]]]]. destruct (IH (S n) M1 D1 O2 ltac:(lra) ltac:(lra)) as [M' [D' [m2 [d2 H2]]]]. exists M',D'. split; auto. split; auto.
 intros s E e Hs H. replace (length (o::p)+n)%nat with (length p+S n)%nat by (cbn [length]; lia). apply (H2 s (cs (opR o E) E) (cs (opJ o e) e)); auto. intros [|i] b Hi; cbn [cs]. now apply (H1 s E e). destruct (H i b ltac:(lia)) as [[a0 [a1 [a2 a3]]] a4]. split. repeat split; lra. eapply Rle_trans; [exact a4|]. apply Rmult_le_compat_r; auto. apply p40. Qed.
