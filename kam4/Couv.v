(* Recouvrir un carre par une suite de rectangles demande une aire totale au moins egale a celle du carre. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List ClassicalChoice. From Coquelicot Require Import Coquelicot. Require Import Serie. Import ListNotations. Open Scope R_scope.
(* rectangle : (x1,x2,y1,y2) *)
Definition rect := (R*R*R*R)%type.
Definition ins (r:rect) (z:R*R) : Prop := let '(x1,x2,y1,y2) := r in x1<=fst z<=x2 /\ y1<=snd z<=y2.
(* longueur de [p,q] inter [x,y] *)
Definition lg (p q x y:R) : R := Rmax 0 (Rmin q y-Rmax p x).
Definition ar (r:rect) : R := let '(x1,x2,y1,y2) := r in Rmax 0 (x2-x1)*Rmax 0 (y2-y1).
Definition ai (r q:rect) : R := let '(x1,x2,y1,y2) := r in let '(a1,a2,b1,b2) := q in lg x1 x2 a1 a2*lg y1 y2 b1 b2.
Definition arl (l:list rect) : R := fold_right (fun r a => ar r+a) 0 l.
Definition ail (l:list rect) (q:rect) : R := fold_right (fun r a => ai r q+a) 0 l.
Lemma lg0 p q x y : 0<=lg p q x y. Proof. apply Rmax_l. Qed.
Lemma lg_add p q x m y : x<=m<=y -> lg p q x y = lg p q x m+lg p q m y.
Proof. intros H. unfold lg,Rmax,Rmin. repeat destruct Rle_dec; lra. Qed.
Lemma lg_le p q x y : lg p q x y<=Rmax 0 (q-p). Proof. unfold lg,Rmax,Rmin. repeat destruct Rle_dec; lra. Qed.
Lemma lg_in p q x y : p<=x -> y<=q -> x<=y -> lg p q x y = y-x. Proof. intros. unfold lg,Rmax,Rmin. repeat destruct Rle_dec; lra. Qed.
Lemma ai0 r q : 0<=ai r q. Proof. destruct r as [[[x1 x2] y1] y2]. destruct q as [[[a1 a2] b1] b2]. apply Rmult_le_pos; apply lg0. Qed.
Lemma ai_le r q : ai r q<=ar r. Proof. destruct r as [[[x1 x2] y1] y2]. destruct q as [[[a1 a2] b1] b2]. cbn. apply Rmult_le_compat; auto using lg0,lg_le. Qed.
Lemma ar0 r : 0<=ar r. Proof. destruct r as [[[x1 x2] y1] y2]. apply Rmult_le_pos; apply Rmax_l. Qed.
Lemma ail0 l q : 0<=ail l q. Proof. induction l as [|r l IH]; cbn [ail fold_right]. lra. fold (ail l q). pose proof (ai0 r q). lra. Qed.
Lemma ail_le l q : ail l q<=arl l. Proof. induction l as [|r l IH]; cbn [ail arl fold_right]. lra. fold (ail l q) (arl l). pose proof (ai_le r q). lra. Qed.
Lemma arl0 l : 0<=arl l. Proof. induction l as [|r l IH]; cbn [arl fold_right]. lra. fold (arl l). pose proof (ar0 r). lra. Qed.
Lemma arl_app l l' : arl (l++l') = arl l+arl l'. Proof. induction l as [|r l IH]; cbn [app arl fold_right]. unfold arl. cbn. ring. fold (arl (l++l')) (arl l). rewrite IH. ring. Qed.
Lemma ail_x l a1 m a2 b1 b2 : a1<=m<=a2 -> ail l (a1,a2,b1,b2) = ail l (a1,m,b1,b2)+ail l (m,a2,b1,b2).
Proof. intro H. induction l as [|r l IH]; cbn [ail fold_right]. ring. fold (ail l (a1,a2,b1,b2)) (ail l (a1,m,b1,b2)) (ail l (m,a2,b1,b2)). rewrite IH. destruct r as [[[x1 x2] y1] y2]. cbn [ai]. rewrite (lg_add x1 x2 a1 m a2 H). ring. Qed.
Lemma ail_y l a1 a2 b1 m b2 : b1<=m<=b2 -> ail l (a1,a2,b1,b2) = ail l (a1,a2,b1,m)+ail l (a1,a2,m,b2).
Proof. intro H. induction l as [|r l IH]; cbn [ail fold_right]. ring. fold (ail l (a1,a2,b1,b2)) (ail l (a1,a2,b1,m)) (ail l (a1,a2,m,b2)). rewrite IH. destruct r as [[[x1 x2] y1] y2]. cbn [ai]. rewrite (lg_add y1 y2 b1 m b2 H). ring. Qed.
Section C.
Variables (f:nat->list rect)(W:R). Hypothesis HW : ser (fun n => arl (f n)) W.
Definition mu (q:rect) : R := Series (fun n => ail (f n) q).
Lemma mu_s q : ser (fun n => ail (f n) q) (mu q).
Proof. destruct (ser_ex (fun n => ail (f n) q) (fun n => arl (f n)) W) as [v [Hv _]]; auto. intro n. rewrite Rabs_right. apply ail_le. apply Rle_ge,ail0. unfold mu,ser in *. now rewrite (is_series_unique _ _ Hv). Qed.
Lemma mu_x a1 m a2 b1 b2 : a1<=m<=a2 -> mu (a1,a2,b1,b2) = mu (a1,m,b1,b2)+mu (m,a2,b1,b2).
Proof. intro H. eapply ser_uni. apply mu_s. eapply ser_ext; [|apply ser_plus; apply mu_s]. intro n. cbv beta. symmetry. now apply ail_x. Qed.
Lemma mu_y a1 a2 b1 m b2 : b1<=m<=b2 -> mu (a1,a2,b1,b2) = mu (a1,a2,b1,m)+mu (a1,a2,m,b2).
Proof. intro H. eapply ser_uni. apply mu_s. eapply ser_ext; [|apply ser_plus; apply mu_s]. intro n. cbv beta. symmetry. now apply ail_y. Qed.
Lemma mu_ge q n r : In r (f n) -> ai r q<=mu q.
Proof. intro H. apply Rle_trans with (ail (f n) q). { induction (f n) as [|u l IH]. destruct H. cbn [ail fold_right]. fold (ail l q). pose proof (ai0 u q). pose proof (ail0 l q). destruct H as [<-|H]. lra. specialize (IH H). lra. }
 apply Rle_trans with (sum_f_R0 (fun n => ail (f n) q) n). { destruct n as [|n]. cbn. lra. cbn [sum_f_R0]. assert (0<=sum_f_R0 (fun n => ail (f n) q) n) by (apply cond_pos_sum; intro; apply ail0). lra. } apply ser_maj. intro; apply ail0. apply mu_s. Qed.
(* un carre trop peu recouvert contient un quart trop peu recouvert *)
Definition sq (x y a:R) : rect := (x,x+a,y,y+a).
Lemma quart x y a : 0<a -> mu (sq x y a)<a*a -> exists x' y', (x' = x \/ x' = x+a/2) /\ (y' = y \/ y' = y+a/2) /\ mu (sq x' y' (a/2))<a/2*(a/2).
Proof. intros a0 H. unfold sq in *. rewrite (mu_x x (x+a/2) (x+a) y (y+a)) in H by lra. rewrite (mu_y x (x+a/2) y (y+a/2) (y+a)),(mu_y (x+a/2) (x+a) y (y+a/2) (y+a)) in H by lra.
 assert (E: forall z, z+a/2+a/2 = z+a) by (intro; field). destruct (Rlt_dec (mu (x,x+a/2,y,y+a/2)) (a/2*(a/2))) as [h1|h1]. exists x,y. auto. destruct (Rlt_dec (mu (x,x+a/2,y+a/2,y+a)) (a/2*(a/2))) as [h2|h2]. exists x,(y+a/2). rewrite E. auto. destruct (Rlt_dec (mu (x+a/2,x+a,y,y+a/2)) (a/2*(a/2))) as [h3|h3]. exists (x+a/2),y. rewrite E. auto. exists (x+a/2),(y+a/2). rewrite !E. split; auto. split; auto. lra. Qed.
Theorem couv x0 y0 a : 0<a -> W<a*a -> exists z, (x0<=fst z<=x0+a /\ y0<=snd z<=y0+a) /\ forall n x1 x2 y1 y2, In (x1,x2,y1,y2) (f n) -> ~(x1<fst z<x2 /\ y1<snd z<y2).
Proof. intros a0 Ha. assert (H0: mu (sq x0 y0 a)<a*a). { apply Rle_lt_trans with W; auto. apply (ser_le (fun n => ail (f n) (sq x0 y0 a)) (fun n => arl (f n))); auto. intro n. apply ail_le. apply mu_s. }
 assert (X: forall t:R*R*R, exists u:R*R, let '(x,y,c) := t in 0<c -> mu (sq x y c)<c*c -> (fst u = x \/ fst u = x+c/2) /\ (snd u = y \/ snd u = y+c/2) /\ mu (sq (fst u) (snd u) (c/2))<c/2*(c/2)).
 { intros [[x y] c]. destruct (Rlt_dec 0 c) as [c0|c0]; [|exists (0,0); intro; lra]. destruct (Rlt_dec (mu (sq x y c)) (c*c)) as [h|h]; [|exists (0,0); intros _ K; contradiction]. destruct (quart x y c c0 h) as [x' [y' Q]]. exists (x',y'). auto. }
 apply choice in X as [g Hg]. set (p := fix p (n:nat) : R*R := match n with O => (x0,y0) | S n => g (fst (p n),snd (p n),a/2^n) end).
 assert (P2: forall n, 0<2^n) by (intro; apply pow_lt; lra). assert (an: forall n, 0<a/2^n) by (intro; apply Rdiv_lt_0_compat; auto). assert (aS: forall n, a/2^S n = a/2^n/2) by (intro n; cbn [pow]; field; specialize (P2 n); lra).
 assert (I: forall n, mu (sq (fst (p n)) (snd (p n)) (a/2^n))<a/2^n*(a/2^n)). { induction n as [|n IH]. cbn. replace (a/1) with a by field. exact H0. cbn [p]. rewrite aS. apply (Hg (fst (p n),snd (p n),a/2^n)); auto. }
 assert (St: forall n, (fst (p (S n)) = fst (p n) \/ fst (p (S n)) = fst (p n)+a/2^n/2) /\ (snd (p (S n)) = snd (p n) \/ snd (p (S n)) = snd (p n)+a/2^n/2)). { intro n. pose proof (Hg (fst (p n),snd (p n),a/2^n) (an n) (I n)) as [h1 [h2 _]]. split; [exact h1|exact h2]. }
 (* suites emboitees *)
 assert (Lim: forall u:nat->R, (forall n, u (S n) = u n \/ u (S n) = u n+a/2^n/2) -> exists l, forall n, u n<=l<=u n+a/2^n).
 { intros u Hu. assert (B: forall n k, u n<=u (n+k)%nat /\ u (n+k)%nat+a/2^(n+k)<=u n+a/2^n). { intros n k. induction k as [|k IH]. rewrite Nat.add_0_r. lra. rewrite Nat.add_succ_r. pose proof (an (n+k)%nat) as q0. rewrite aS. destruct (Hu (n+k)%nat) as [->| ->]; lra. }
   destruct (completeness (fun z => exists n, z = u n)) as [l [L1 L2]]. exists (u 0%nat+a/2^0). intros z [n ->]. destruct (B 0%nat n) as [_ h]. cbn [Nat.add] in h. pose proof (an n). lra. exists (u 0%nat). now exists 0%nat.
   exists l. intro n. split. apply L1. now exists n. apply L2. intros z [m ->]. destruct (Nat.le_ge_cases n m) as [h|h]. replace m with (n+(m-n))%nat by lia. destruct (B n (m-n)%nat) as [_ k]. pose proof (an (n+(m-n))%nat). lra. replace n with (m+(n-m))%nat by lia. destruct (B m (n-m)%nat) as [k _]. pose proof (an (m+(n-m))%nat). lra. }
 destruct (Lim (fun n => fst (p n)) (fun n => proj1 (St n))) as [zx Zx]. destruct (Lim (fun n => snd (p n)) (fun n => proj2 (St n))) as [zy Zy]. exists (zx,zy). split. pose proof (Zx 0%nat) as h1. pose proof (Zy 0%nat) as h2. cbn in h1,h2. replace (a/1) with a in * by field. cbn [fst snd]. lra.
 intros n x1 x2 y1 y2 Hr [K1 K2]. cbn [fst snd] in K1,K2.
 (* un carre assez petit autour de z est dans le rectangle *)
 set (eps := Rmin (Rmin (zx-x1) (x2-zx)) (Rmin (zy-y1) (y2-zy))). assert (e0: 0<eps) by (unfold eps; repeat apply Rmin_glb_lt; lra). assert (e1: eps<=zx-x1) by (unfold eps; eapply Rle_trans; [apply Rmin_l|apply Rmin_l]). assert (e2: eps<=x2-zx) by (unfold eps; eapply Rle_trans; [apply Rmin_l|apply Rmin_r]). assert (e3: eps<=zy-y1) by (unfold eps; eapply Rle_trans; [apply Rmin_r|apply Rmin_l]). assert (e4: eps<=y2-zy) by (unfold eps; eapply Rle_trans; [apply Rmin_r|apply Rmin_r]).
 assert (N: exists m, a/2^m<eps). { destruct (pow_lt_1_zero (/2) ltac:(rewrite Rabs_right; lra) (eps/a) ltac:(apply Rdiv_lt_0_compat; auto)) as [m Hm]. exists m. specialize (Hm m (le_n _)). rewrite Rabs_right in Hm by (apply Rle_ge,pow_le; lra). rewrite pow_inv in Hm. unfold Rdiv. apply Rmult_lt_reg_r with (/a). now apply Rinv_0_lt_compat. replace (a*/2^m*/a) with (/2^m) by (field; specialize (P2 m); split; lra). exact Hm. }
 destruct N as [m Hm]. pose proof (I m) as Im. pose proof (mu_ge (sq (fst (p m)) (snd (p m)) (a/2^m)) n _ Hr) as Q. specialize (Zx m). specialize (Zy m). cbv beta in Zx,Zy. pose proof (an m) as am. unfold sq in Q. cbn [ai] in Q. rewrite !lg_in in Q by lra. unfold sq in Im. replace (fst (p m)+a/2^m-fst (p m)) with (a/2^m) in Q by ring. replace (snd (p m)+a/2^m-snd (p m)) with (a/2^m) in Q by ring. lra. Qed.
End C.
