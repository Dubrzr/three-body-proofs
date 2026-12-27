(* Une chaine de points releves (positions relatives, et une racine complexe de chaque cote), parcourue a pas de temps egaux ; son cout ; les bornes que ce cout impose. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30. Open Scope R_scope.
Definition l1 (e:nat) (z:nat->R) := z (4+2*e)%nat. Definition l2 (e:nat) (z:nat->R) := z (5+2*e)%nat.
Definition rel (z:nat->R) := forall e, (e<3)%nat -> l1 e z^2-l2 e z^2 = s1 e z /\ 2*l1 e z*l2 e z = s2 e z /\ 0<ns e z.
Definition dfr (x y:nat->R) (i:nat) := y i-x i.
Lemma s_dfr e x y : s1 e (dfr x y) = s1 e y-s1 e x /\ s2 e (dfr x y) = s2 e y-s2 e x. Proof. unfold dfr. destruct e as [|[|e]]; cbn [s1 s2]; split; ring. Qed.
Lemma ns_tri e x y : ns e x-ns e (dfr x y)<=ns e y /\ ns e y<=ns e x+ns e (dfr x y).
Proof. unfold ns. destruct (s_dfr e x y) as [-> ->]. pose proof (nr_ec (s1 e y) (s2 e y) (s1 e x) (s2 e x)) as H. apply Rabs_le_between in H. lra. Qed.
Definition ext10 (x y:nat->R) := forall i, (i<10)%nat -> x i = y i.
Lemma ext10_4 x y : ext10 x y -> ext4 x y. Proof. intros H i Hi. apply H. lia. Qed.
Lemma l_ext e x y : (e<3)%nat -> ext10 x y -> l1 e x = l1 e y /\ l2 e x = l2 e y. Proof. intros He H. unfold l1,l2. split; apply H; lia. Qed.
Lemma rel_ext x y : ext10 x y -> rel x -> rel y. Proof. intros H R e He. destruct (l_ext e x y He H) as [<- <-]. destruct (s_ext e x y (ext10_4 _ _ H)) as [<- [<- <-]]. now apply R. Qed.
Definition chn (n:nat) (Z:nat->nat->R) := (forall j, (j<=n)%nat -> rel (Z j)) /\ forall j e, (j<n)%nat -> (e<3)%nat -> 0<=l1 e (Z j)*l1 e (Z (S j))+l2 e (Z j)*l2 e (Z (S j)).
Lemma expd x : 0<=x<=1/2 -> exp (-(2*x))<=1-x.
Proof. intro H. rewrite exp_Ropp. pose proof (exp_ineq1_le (2*x)) as E. apply Rle_trans with (/(1+2*x)). apply Rinv_le_contravar; lra. apply (Rmult_le_reg_l (1+2*x)). lra. rewrite Rinv_r by lra. nra. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation Ms := (Ms m1 m2 m3).
Definition Cst dl h tau n (Z:nat->nat->R) := som n (fun j => Kq (dfr (Z j) (Z (S j)))/tau+tau*(W dl (Z j)+h)).
Lemma Kq_nul u : ext4 u (fun _ => 0) -> Kq u = 0. Proof. intro H. pose proof (Ms0 m1 m2 m3 M1 M2 M3). rewrite (Kq_ext m1 m2 m3 _ _ H). unfold Kq,tr. cbn [s1 s2]. field. lra. Qed.
Lemma Dq_nulg u v : ext4 u (fun _ => 0) -> Dq u v = 0. Proof. intro H. pose proof (Ms0 m1 m2 m3 M1 M2 M3). unfold Dq,tr. cbn [s1 s2]. rewrite !H by lia. field. lra. Qed.
Lemma Kq_mul k u : Kq (fun i => k*u i) = k^2*Kq u. Proof. pose proof (Ms0 m1 m2 m3 M1 M2 M3). unfold Kq,tr. cbn [s1 s2]. field. lra. Qed.
Lemma Dq_mul k u v : Dq (fun i => k*u i) v = k*Dq u v. Proof. pose proof (Ms0 m1 m2 m3 M1 M2 M3). unfold Dq,tr. cbn [s1 s2]. field. lra. Qed.
Lemma Dq_am k u v : 0<k -> k*Dq u v<=Kq u+k^2*Kq v.
Proof. intro k0. pose proof (Kq0 m1 m2 m3 M1 M2 M3 (fun i => k*u i+-k^2*v i)) as P. rewrite (Kq_lin m1 m2 m3 M1 M2 M3 (fun i => k*u i) v (-k^2)) in P by (intros; ring). rewrite Kq_mul,Dq_mul in P. apply (Rmult_le_reg_l (k^2)). nra. nra. Qed.
Lemma Kq_som j x (Z:nat->nat->R) : ext4 x (Z 0%nat) -> Kq (dfr x (Z j))<=INR j*som j (fun i => Kq (dfr (Z i) (Z (S i)))).
Proof. intro E. induction j as [|j IH]. cbn [som INR]. rewrite Rmult_0_l. right. apply Kq_nul. intros i Hi. unfold dfr. rewrite E by auto. ring.
 cbn [som]. set (S_ := som j _) in *. set (u := dfr x (Z j)) in *. set (v := dfr (Z j) (Z (S j))). assert (S0: 0<=S_) by (apply som_pos; intros; now apply Kq0). pose proof (Kq0 m1 m2 m3 M1 M2 M3 v) as v0.
 assert (Q: Kq (dfr x (Z (S j))) = Kq u+1*Dq u v+1^2*Kq v) by (apply Kq_lin; auto; intros i _; unfold u,v,dfr; ring). rewrite Q. destruct j as [|j].
 - assert (u0: ext4 u (fun _ => 0)) by (intros i Hi; unfold u,dfr; rewrite E by auto; ring). rewrite (Kq_nul _ u0),(Dq_nulg _ v u0). cbn [INR]. lra.
 - set (k := INR (S j)) in *. assert (k0: 0<k) by (apply lt_0_INR; lia). change (INR (S (S j))) with (k+1). pose proof (Dq_am k u v k0) as B.
   assert (C: k*(Kq u+1*Dq u v+1^2*Kq v)<=k*((k+1)*(S_+Kq v))); [|apply Rmult_le_reg_l in C; auto]. nra. Qed.
Lemma som_mon n j f : (forall i, (i<n)%nat -> 0<=f i) -> (j<=n)%nat -> som j f<=som n f.
Proof. intros H Hj. induction Hj as [|n Hj IH]. lra. cbn [som]. pose proof (H n ltac:(lia)). assert (som j f<=som n f) by (apply IH; intros; apply H; lia). lra. Qed.
Section E.
Variables dl h tau M : R. Variable n : nat. Variable Z : nat->nat->R.
Hypotheses (Hdl : 0<dl) (Hh : 0<h) (Ht : 0<tau) (Hc : chn n Z) (HM : Cst dl h tau n Z<=M).
Lemma term j : (j<n)%nat -> 0<=Kq (dfr (Z j) (Z (S j))) /\ 0<=W dl (Z j) /\ Kq (dfr (Z j) (Z (S j)))/tau+tau*(W dl (Z j)+h)<=M.
Proof. intro Hj. assert (Q: forall i, (i<n)%nat -> 0<=Kq (dfr (Z i) (Z (S i))) /\ 0<=W dl (Z i)). { intros i Hi. split. now apply Kq0. destruct (proj1 Hc i ltac:(lia) 0%nat ltac:(lia)) as [_ [_ P]]. destruct (W0 m1 m2 m3 M1 M2 M3 dl (Z i) ltac:(lra) (fun e He => proj2 (proj2 (proj1 Hc i ltac:(lia) e He))) 0%nat ltac:(lia)) as [A [B _]]. lra. }
 destruct (Q j Hj). split; auto. split; auto. eapply Rle_trans; [|exact HM]. apply (som_un n (fun j => Kq (dfr (Z j) (Z (S j)))/tau+tau*(W dl (Z j)+h))); auto. intros i Hi. destruct (Q i Hi). apply Rplus_le_le_0_compat. apply Rmult_le_pos; auto. now apply Rlt_le,Rinv_0_lt_compat. apply Rmult_le_pos; lra. Qed.
Lemma duree : INR n*tau*h<=M.
Proof. eapply Rle_trans; [|exact HM]. rewrite Rmult_assoc,<- (som_cst n (tau*h)). apply som_le. intros j Hj. destruct (term j Hj) as [A [B _]]. assert (0<=Kq (dfr (Z j) (Z (S j)))/tau) by (apply Rmult_le_pos; auto; now apply Rlt_le,Rinv_0_lt_compat). nra. Qed.
Lemma pas_ j : (j<n)%nat -> Kq (dfr (Z j) (Z (S j)))<=M*tau.
Proof. intro Hj. destruct (term j Hj) as [A [B C]]. assert (0<=tau*(W dl (Z j)+h)) by (apply Rmult_le_pos; lra). apply (Rmult_le_reg_r (/tau)). now apply Rinv_0_lt_compat. rewrite Rmult_assoc,Rinv_r by lra. unfold Rdiv in C. lra. Qed.
Lemma somK j : (j<=n)%nat -> som j (fun i => Kq (dfr (Z i) (Z (S i))))<=M*tau.
Proof. intro Hj. eapply Rle_trans; [apply (som_mon n); auto; intros; now apply Kq0|]. apply (Rmult_le_reg_r (/tau)). now apply Rinv_0_lt_compat. rewrite Rmult_assoc,Rinv_r,Rmult_1_r by lra. eapply Rle_trans; [|exact HM].
 assert (Q: forall k, (k<=n)%nat -> som k (fun i => Kq (dfr (Z i) (Z (S i))))*/tau<=Cst dl h tau k Z). { induction k as [|k IH]; intro Hk; unfold Cst; cbn [som]. lra. specialize (IH ltac:(lia)). unfold Cst in IH. destruct (term k ltac:(lia)) as [A [B _]]. assert (0<=tau*(W dl (Z k)+h)) by (apply Rmult_le_pos; lra). unfold Rdiv in *. rewrite Rmult_plus_distr_r. lra. }
 apply Q; auto. Qed.
Lemma loin_ j : (j<=n)%nat -> Kq (dfr (Z 0%nat) (Z j))<=M*M/h.
Proof. intro Hj. eapply Rle_trans; [apply Kq_som; intros i _; reflexivity|]. pose proof (somK j Hj) as A. pose proof duree as B. pose proof (le_INR _ _ Hj) as C. pose proof (pos_INR j) as D.
 assert (S0: 0<=som j (fun i => Kq (dfr (Z i) (Z (S i))))) by (apply som_pos; intros; now apply Kq0). assert (0<=M) by (assert (0<=INR n*tau*h) by (apply Rmult_le_pos; [apply Rmult_le_pos; [apply pos_INR|lra]|lra]); lra).
 apply (Rmult_le_reg_r h); auto. replace (M*M/h*h) with (M*M) by (field; lra). assert (INR j*som j (fun i => Kq (dfr (Z i) (Z (S i))))<=INR n*(M*tau)) by (apply Rmult_le_compat; auto). nra. Qed.
(* un cote ne devient jamais trop petit : la force forte rend cela trop cher *)
Lemma cote_pas e d j : (e<3)%nat -> 0<d -> (forall j, (j<=n)%nat -> d<=ns e (Z j)) -> 8*Ms*M*tau<=mu e*d^2 -> (j<n)%nat -> ns e (dfr (Z j) (Z (S j)))<=ns e (Z j)/2.
Proof. intros He d0 Hd Hs Hj. pose proof (Kq_n m1 m2 m3 M1 M2 M3 e (dfr (Z j) (Z (S j))) He) as A. pose proof (pas_ j Hj) as B. pose proof (mu0 m1 m2 m3 M1 M2 M3 e) as mp. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. pose proof (Hd j ltac:(lia)) as D. pose proof (ns0 e (dfr (Z j) (Z (S j)))) as N.
 assert (C: ns e (dfr (Z j) (Z (S j)))^2<=(d/2)^2). { eapply Rle_trans; [exact A|]. apply (Rmult_le_reg_l (mu e)); auto. replace (mu e*(2*Ms/mu e*Kq (dfr (Z j) (Z (S j))))) with (2*Ms*Kq (dfr (Z j) (Z (S j)))) by (field; lra). assert (2*Ms*Kq (dfr (Z j) (Z (S j)))<=2*Ms*(M*tau)) by (apply Rmult_le_compat_l; lra). nra. }
 assert (ns e (dfr (Z j) (Z (S j)))<=d/2) by (apply Rsqr_incr_0_var; [unfold Rsqr; lra|lra]). lra. Qed.
Definition gf e := mu e*sqrt (2*dl/Ms).
Lemma gf0 e : 0<gf e. Proof. apply Rmult_lt_0_compat. now apply mu0. apply sqrt_lt_R0. pose proof (Ms0 m1 m2 m3 M1 M2 M3). apply Rmult_lt_0_compat. lra. now apply Rinv_0_lt_compat. Qed.
Lemma som_log e : (e<3)%nat -> gf e*som n (fun i => ns e (dfr (Z i) (Z (S i)))/ns e (Z i))<=M.
Proof. intro He. eapply Rle_trans; [|exact HM]. unfold Cst. assert (Q: forall k, (k<=n)%nat -> gf e*som k (fun i => ns e (dfr (Z i) (Z (S i)))/ns e (Z i))<=som k (fun j => Kq (dfr (Z j) (Z (S j)))/tau+tau*(W dl (Z j)+h))); [|now apply Q].
 pose proof (mu0 m1 m2 m3 M1 M2 M3 e) as mp. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. induction k as [|k IH]; intro Hk; cbn [som]. lra. specialize (IH ltac:(lia)). rewrite Rmult_plus_distr_l. apply Rplus_le_compat; auto.
 set (D := dfr (Z k) (Z (S k))). assert (Pe: forall e, (e<3)%nat -> 0<ns e (Z k)) by (intros f Hf; now apply (proj1 Hc k ltac:(lia) f Hf)). pose proof (Pe e He) as n0. destruct (W0 m1 m2 m3 M1 M2 M3 dl (Z k) ltac:(lra) Pe e He) as [_ [_ A]]. pose proof (Kq_n m1 m2 m3 M1 M2 M3 e D He) as B. pose proof (ns0 e D) as nD.
 set (r := sqrt (2*dl/Ms)). assert (r2: r*r = 2*dl/Ms) by (apply sqrt_sqrt; apply Rmult_le_pos; [lra|now apply Rlt_le,Rinv_0_lt_compat]). assert (r0: 0<=r) by apply sqrt_pos. unfold gf. fold r. set (u := ns e D) in *. set (v := ns e (Z k)) in *.
 assert (B': mu e*u^2/(2*Ms)<=Kq D). { apply (Rmult_le_reg_l (2*Ms/mu e)). apply Rmult_lt_0_compat. lra. now apply Rinv_0_lt_compat. replace (2*Ms/mu e*(mu e*u^2/(2*Ms))) with (u^2) by (field; lra). exact B. }
 apply Rle_trans with (mu e*u^2/(2*Ms)/tau+tau*(mu e*(dl*/v^2))). 2:{ apply Rplus_le_compat. apply Rmult_le_compat_r; auto. now apply Rlt_le,Rinv_0_lt_compat. apply Rmult_le_compat_l; lra. }
 assert (g0: 0<mu e/(2*Ms*tau)) by (apply Rdiv_lt_0_compat; [exact mp|apply Rmult_lt_0_compat; [lra|exact Ht]]). assert (S: 0<=mu e/(2*Ms*tau)*(u-tau*Ms*r/v)^2) by (apply Rmult_le_pos; [now apply Rlt_le|apply pow2_ge_0]).
 replace (mu e/(2*Ms*tau)*(u-tau*Ms*r/v)^2) with (mu e*u^2/(2*Ms)/tau+tau*(mu e*(Ms*(r*r)/2*/v^2))-mu e*r*(u/v)) in S by (field; lra). rewrite r2 in S. replace (Ms*(2*dl/Ms)/2) with dl in S by (field; lra). lra. Qed.
Theorem cote_min e d : (e<3)%nat -> 0<d -> (forall j, (j<=n)%nat -> d<=ns e (Z j)) -> 8*Ms*M*tau<=mu e*d^2 -> forall j, (j<=n)%nat -> ns e (Z 0%nat)*exp (-(2*(M/gf e)))<=ns e (Z j).
Proof. intros He d0 Hd Hs j Hj. assert (Pe: forall j, (j<=n)%nat -> 0<ns e (Z j)) by (intros i Hi; now apply (proj1 Hc i Hi e He)). set (f := fun i => ns e (dfr (Z i) (Z (S i)))/ns e (Z i)).
 assert (f0: forall i, (i<n)%nat -> 0<=f i<=1/2). { intros i Hi. unfold f. pose proof (Pe i ltac:(lia)) as p. pose proof (cote_pas e d i He d0 Hd Hs Hi). pose proof (ns0 e (dfr (Z i) (Z (S i)))). split. apply Rmult_le_pos; auto. now apply Rlt_le,Rinv_0_lt_compat. apply (Rmult_le_reg_r (ns e (Z i))); auto. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 assert (Q: ns e (Z 0%nat)*exp (-(2*som j f))<=ns e (Z j)). { induction j as [|j IH]. cbn [som]. rewrite Rmult_0_r,Ropp_0,exp_0. lra. specialize (IH ltac:(lia)). cbn [som]. replace (-(2*(som j f+f j))) with (-(2*som j f)+-(2*f j)) by ring. rewrite exp_plus,<- Rmult_assoc.
   pose proof (expd (f j) (f0 j ltac:(lia))) as E. pose proof (Pe j ltac:(lia)) as p. destruct (ns_tri e (Z j) (Z (S j))) as [T _]. assert (ns e (Z j)*(1-f j) = ns e (Z j)-ns e (dfr (Z j) (Z (S j)))) by (unfold f; field; lra). pose proof (exp_pos (-(2*f j))). pose proof (f0 j ltac:(lia)). apply Rle_trans with (ns e (Z j)*(1-f j)); [|lra]. apply Rmult_le_compat; auto; try lra. apply Rmult_le_pos. apply ns0. apply Rlt_le,exp_pos. }
 eapply Rle_trans; [|exact Q]. apply Rmult_le_compat_l. apply ns0. assert (A: som j f<=M/gf e). { pose proof (som_log e He) as L. fold f in L. pose proof (gf0 e) as g. apply (Rmult_le_reg_l (gf e)); auto. replace (gf e*(M/gf e)) with M by (field; lra). eapply Rle_trans; [|exact L]. apply Rmult_le_compat_l. lra. apply som_mon; auto. intros i Hi. apply f0; auto. }
 destruct (Req_dec (som j f) (M/gf e)) as [->|N]. lra. apply Rlt_le,exp_increasing. lra. Qed.
End E.
End C.
