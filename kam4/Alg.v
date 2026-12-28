(* Algebres de fonctions : b f m veut dire << f a une norme au plus m >>. *)
From Coq Require Import Reals Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie. Open Scope R_scope.
Record calg {P:Type} (b:(P->R)->R->Prop) : Prop := CA {
 ca_abs : forall f m p, b f m -> Rabs (f p)<=m;
 ca_pos : forall f m, b f m -> 0<=m;
 ca_mon : forall f g m n, (forall p, f p = g p) -> m<=n -> b f m -> b g n;
 ca_cst : forall c, b (fun _ => c) (Rabs c);
 ca_add : forall f g m n, b f m -> b g n -> b (fun p => f p+g p) (m+n);
 ca_mul : forall f g m n, b f m -> b g n -> b (fun p => f p*g p) (m*n);
 ca_ser : forall (f:nat->P->R) (m:nat->R) g M, (forall n, b (f n) (m n)) -> ser m M -> (forall p, ser (fun n => f n p) (g p)) -> b g M }.
Section D. Context {P:Type} {b:(P->R)->R->Prop}. Hypothesis A : calg b.
Lemma b_eq f g m : (forall p, f p = g p) -> b f m -> b g m. Proof. intros E H. apply (ca_mon _ A f g m m); auto. lra. Qed.
Lemma b_le f m n : m<=n -> b f m -> b f n. Proof. intros E H. apply (ca_mon _ A f f m n); auto. Qed.
Lemma b_0 : b (fun _ => 0) 0. Proof. pose proof (ca_cst _ A 0) as H. now rewrite Rabs_R0 in H. Qed.
Lemma b_scal c f m : b f m -> b (fun p => c*f p) (Rabs c*m). Proof. intro H. apply (ca_mul _ A (fun _ => c)); auto. apply (ca_cst _ A). Qed.
Lemma b_opp f m : b f m -> b (fun p => -f p) m. Proof. intro H. apply (ca_mon _ A (fun p => (-1)*f p) _ (Rabs (-1)*m)). intro p. ring. rewrite Rabs_left by lra. lra. now apply b_scal. Qed.
Lemma b_sub f g m n : b f m -> b g n -> b (fun p => f p-g p) (m+n). Proof. intros H K. apply (b_eq (fun p => f p+-g p)). intro p. ring. apply (ca_add _ A); auto. now apply b_opp. Qed.
(* somme finie sur une liste *)
Lemma b_list {T} (l:list T) (f:T->P->R) (m:T->R) : (forall t, In t l -> b (f t) (m t)) -> b (fun p => fold_right (fun t a => f t p+a) 0 l) (fold_right (fun t a => m t+a) 0 l).
Proof. induction l as [|t l IH]; intro H. exact b_0. cbn [fold_right]. apply (ca_add _ A (f t) (fun p => fold_right (fun t a => f t p+a) 0 l)). apply H. now left. apply IH. intros u Hu. apply H. now right. Qed.
(* suite de Cauchy geante : une limite de fonctions dont les ecarts sont sommables *)
Lemma b_lim (f:nat->P->R) (m:nat->R) (g:P->R) M0 M : b (f 0%nat) M0 -> (forall n, b (fun p => f (S n) p-f n p) (m n)) -> ser m M -> (forall p, is_lim_seq (fun n => f n p) (g p)) -> b g (M0+M) /\ b (fun p => g p-f 0%nat p) M.
Proof. intros H0 H S L. assert (Q: b (fun p => g p-f 0%nat p) M). { apply (ca_ser _ A (fun n p => f (Datatypes.S n) p-f n p) m); auto. intro p. unfold ser. unfold is_series. change (is_lim_seq (sum_n (fun n => f (Datatypes.S n) p-f n p)) (g p-f 0%nat p)).
  apply (is_lim_seq_ext (fun n => f (Datatypes.S n) p-f 0%nat p)). { induction n as [|n IH]. rewrite sum_O. reflexivity. rewrite sum_Sn,<- IH. unfold plus; simpl. ring. } apply is_lim_seq_minus'. apply (is_lim_seq_incr_1 (fun n => f n p)). apply L. apply is_lim_seq_const. }
 split; auto. apply (b_eq (fun p => f 0%nat p+(g p-f 0%nat p))). intro p. ring. now apply (ca_add _ A). Qed.
End D.
(* les bornes simples *)
Definition bsup {L:Type} (f:L->R) (m:R) := 0<=m /\ forall l, Rabs (f l)<=m.
Lemma bsup_ok L : calg (@bsup L).
Proof. split.
 - intros f m p [_ H]. apply H.
 - intros f m [H _]. exact H.
 - intros f g m n E L0 [H0 H]. split. lra. intro l. rewrite <- E. eapply Rle_trans; [apply H|lra].
 - intro c. split. apply Rabs_pos. intro l. lra.
 - intros f g m n [H0 H] [K0 K]. split. lra. intro l. eapply Rle_trans. apply Rabs_triang. specialize (H l). specialize (K l). lra.
 - intros f g m n [H0 H] [K0 K]. split. now apply Rmult_le_pos. intro l. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos.
 - intros f m g M H S G. split. apply (ser_pos m); auto. intro n. apply H. intro l. apply (ser_dom (fun n => f n l) m); auto. intro n. apply H. Qed.
Lemma ser_maj_abs a b t : (forall n, Rabs (a n)<=b n) -> ser b t -> exists s, ser (fun n => Rabs (a n)) s /\ s<=t /\ forall u, ser a u -> Rabs u<=s.
Proof. intros P H. destruct (ser_ex (fun n => Rabs (a n)) b t) as [s [Hs Q]]; auto. intro n. now rewrite Rabs_Rabsolu. exists s. split; auto. split. pose proof (Rle_abs s). lra. intros u Hu. apply (ser_dom a (fun n => Rabs (a n))); auto. intro; lra. Qed.
(* bornes et constante de Lipschitz : L muni d'un ecart d, poids k *)
Definition blip {L:Type} (d:L->L->R) (k:R) (f:L->R) (M:R) := 0<=M /\ (forall l, Rabs (f l)<=M) /\ forall l l1 l2, d l1 l2*Rabs (f l)+k*Rabs (f l1-f l2)<=M*d l1 l2.
Lemma blip_ok L (d:L->L->R) k : 0<=k -> (forall l l', 0<=d l l') -> calg (blip d k).
Proof. intros k0 dp. split.
 - intros f M p [_ [H _]]. apply H.
 - intros f M [H _]. exact H.
 - intros f g M N E L0 [M0 [H K]]. split. lra. split. intro l. rewrite <- E. eapply Rle_trans; [apply H|lra]. intros l l1 l2. rewrite <- !E. eapply Rle_trans; [apply K|]. apply Rmult_le_compat_r; auto.
 - intro c. split. apply Rabs_pos. split. intro; lra. intros l l1 l2. rewrite Rminus_eq_0,Rabs_R0. lra.
 - intros f g M N [M0 [H K]] [N0 [H' K']]. split. lra. split. intro l. eapply Rle_trans. apply Rabs_triang. specialize (H l). specialize (H' l). lra.
   intros l l1 l2. specialize (K l l1 l2). specialize (K' l l1 l2). pose proof (Rabs_triang (f l) (g l)) as T1. replace (f l1+g l1-(f l2+g l2)) with ((f l1-f l2)+(g l1-g l2)) by ring. pose proof (Rabs_triang (f l1-f l2) (g l1-g l2)) as T2.
   assert (d l1 l2*Rabs (f l+g l)<=d l1 l2*(Rabs (f l)+Rabs (g l))) by (apply Rmult_le_compat_l; auto). assert (k*Rabs ((f l1-f l2)+(g l1-g l2))<=k*(Rabs (f l1-f l2)+Rabs (g l1-g l2))) by (apply Rmult_le_compat_l; auto). lra.
 - intros f g M N [M0 [H K]] [N0 [H' K']]. split. now apply Rmult_le_pos. split. intro l. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos.
   intros l l1 l2. replace (f l1*g l1-f l2*g l2) with (f l1*(g l1-g l2)+(f l1-f l2)*g l2) by ring. set (D := d l1 l2) in *. pose proof (dp l1 l2) as D0. fold D in D0. rewrite Rabs_mult.
   assert (T: Rabs (f l1*(g l1-g l2)+(f l1-f l2)*g l2)<=Rabs (f l1)*Rabs (g l1-g l2)+Rabs (f l1-f l2)*Rabs (g l2)) by (rewrite <- !Rabs_mult; apply Rabs_triang).
   set (df := k*Rabs (f l1-f l2)). set (dg := k*Rabs (g l1-g l2)). assert (df0: 0<=df) by (apply Rmult_le_pos; auto; apply Rabs_pos). assert (dg0: 0<=dg) by (apply Rmult_le_pos; auto; apply Rabs_pos).
   set (F := Rmax (Rabs (f l)) (Rabs (f l1))). set (G := Rmax (Rabs (g l)) (Rabs (g l2))). assert (KF: D*F+df<=M*D). { unfold F,df,D. apply Rmax_case; apply K. } assert (KG: D*G+dg<=N*D). { unfold G,dg,D. apply Rmax_case; apply K'. }
   pose proof (Rmax_l (Rabs (f l)) (Rabs (f l1))) as f1. pose proof (Rmax_r (Rabs (f l)) (Rabs (f l1))) as f2. fold F in f1,f2. pose proof (Rmax_l (Rabs (g l)) (Rabs (g l2))) as g1. pose proof (Rmax_r (Rabs (g l)) (Rabs (g l2))) as g2. fold G in g1,g2.
   pose proof (Rabs_pos (f l)) as p1. pose proof (Rabs_pos (f l1)) as p2. pose proof (Rabs_pos (g l)) as p3. pose proof (Rabs_pos (g l2)) as p4.
   assert (B: D*(Rabs (f l)*Rabs (g l))+k*Rabs (f l1*(g l1-g l2)+(f l1-f l2)*g l2)<=D*(F*G)+(F*dg+df*G)).
   { apply Rplus_le_compat. apply Rmult_le_compat_l; auto. apply Rmult_le_compat; auto. apply Rle_trans with (k*(Rabs (f l1)*Rabs (g l1-g l2)+Rabs (f l1-f l2)*Rabs (g l2))). now apply Rmult_le_compat_l. replace (k*(Rabs (f l1)*Rabs (g l1-g l2)+Rabs (f l1-f l2)*Rabs (g l2))) with (Rabs (f l1)*dg+df*Rabs (g l2)) by (unfold df,dg; ring). apply Rplus_le_compat. now apply Rmult_le_compat_r. now apply Rmult_le_compat_l. }
   eapply Rle_trans; [exact B|]. destruct (Req_dec D 0) as [Z|Z].
   + rewrite Z in *. assert (df = 0) by lra. assert (dg = 0) by lra. rewrite H0,H1. lra.
   + assert (Dp: 0<D) by lra. apply Rmult_le_reg_r with D; auto. assert (0<=F) by lra. assert (0<=G) by lra. assert (Q: (D*F+df)*(D*G+dg)<=(M*D)*(N*D)) by (apply Rmult_le_compat; auto; apply Rplus_le_le_0_compat; auto; apply Rmult_le_pos; auto). assert (0<=df*dg) by now apply Rmult_le_pos. lra.
 - intros f m g M H S G. assert (M0: 0<=M) by (apply (ser_pos m); auto; intro n; apply H). split; auto. split. intro l. apply (ser_dom (fun n => f n l) m); auto. intro n. apply H.
   intros l l1 l2. destruct (ser_maj_abs (fun n => f n l) m M) as [a [Sa [_ Ga]]]; auto. intro n; apply H. assert (Pd: forall n, k*Rabs (f n l1-f n l2)<=m n*d l1 l2). { intro n. destruct (H n) as [_ [_ K]]. specialize (K l l1 l2). assert (0<=d l1 l2*Rabs (f n l)) by (apply Rmult_le_pos; auto; apply Rabs_pos). lra. }
   assert (S': ser (fun n => m n*d l1 l2) (M*d l1 l2)). { apply (ser_ext (fun n => d l1 l2*m n)). intro; ring. rewrite Rmult_comm. now apply ser_scal. }
   destruct (ser_maj_abs (fun n => k*(f n l1-f n l2)) (fun n => m n*d l1 l2) (M*d l1 l2)) as [c [Sc [_ Gc]]]; auto. intro n. rewrite Rabs_mult,(Rabs_right k) by lra. apply Pd.
   specialize (Ga _ (G l)). specialize (Gc _ (ser_scal k _ _ (ser_moins _ _ _ _ (G l1) (G l2)))). rewrite Rabs_mult,(Rabs_right k) in Gc by lra.
   assert (E: d l1 l2*a+c<=M*d l1 l2). { apply (ser_le (fun n => d l1 l2*Rabs (f n l)+Rabs (k*(f n l1-f n l2))) (fun n => m n*d l1 l2)); auto. intro n. rewrite Rabs_mult,(Rabs_right k) by lra. apply H. apply ser_plus; auto. now apply ser_scal. }
   assert (d l1 l2*Rabs (g l)<=d l1 l2*a) by (apply Rmult_le_compat_l; auto). lra. Qed.
