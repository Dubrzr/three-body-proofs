(* Le bloc : ou bien le mouvement en sort par une face |y_j| = rho, ou bien il y reste pour toujours. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Ech Loc Locok1 Bloc1 Bloc3 Bloc4 Bloc5 Exist. Require Ham. Import ListNotations. Open Scope R_scope.
Section S.
Variables (f:R->vec)(A B:R). Hypotheses (S:solB f A B)(A0:A<0)(B0:0<B)(I0:InB (f 0)).
Lemma J0 : A<0<B. Proof. lra. Qed.
Lemma m0 : 0<mu_ (f 0). Proof. apply I0. Qed.
Lemma f67 t : A<t<B -> f t 6%nat = 1 /\ f t 7%nat = 1 /\ f t 8%nat = f 0 8%nat.
Proof. intro Ht. destruct (cst67 f A B S 0 t J0 Ht) as [H6 [H7 H8]]. destruct I0 as [_ [I _]]. pose proof (N_6 _ I) as E6. pose proof (N_7 _ I) as E7. unfold Nm in E6,E7. cbn [Sl] in E6,E7. rewrite H6,H7,H8. auto. Qed.
Lemma f8 : 0<=f 0 8%nat.
Proof. pose proof m0 as M. destruct I0 as [_ [I _]]. pose proof (N_e _ I) as E. unfold Nm in E. cbn [Sl] in E. destruct E as [E _]. replace (f 0 8%nat) with (f 0 8%nat/(/mu_ (f 0))^2*(/mu_ (f 0))^2) by (field; lra). apply Rmult_le_pos; auto. apply pow2_ge_0. Qed.
Lemma fK t : A<t<B -> Kx (f t) = 0.
Proof. intro Ht. pose proof m0 as M. destruct (f67 0 J0) as [H6 [H7 _]]. rewrite (K_cst f A B S 0 J0 H6 H7 t Ht). destruct I0 as [_ [I _]]. pose proof (N_K _ I) as K. unfold Nm in K. rewrite Kx_Sl in K by (apply Rinv_neq_0_compat; lra). apply Rmult_integral in K. destruct K as [K|K]; auto. exfalso. assert (0<(/mu_ (f 0))^4) by (apply pow_lt,Rinv_0_lt_compat; auto). lra. Qed.
Lemma bases t : A<t<B -> mu_ (f t)<>0 -> let N := Nm (f t) in N 0%nat+N 2%nat+N 4%nat = 3 /\ N 6%nat = 1 /\ N 7%nat = 1 /\ 0<=N 8%nat /\ Kx N = 0.
Proof. intros Ht M N. destruct (f67 t Ht) as [H6 [H7 H8]]. unfold N,Nm. cbn [Sl]. split. { assert (E: f t 0%nat+f t 2%nat+f t 4%nat = 3*mu_ (f t)) by (unfold mu_; field). set (m := mu_ (f t)) in *. replace (/m*f t 0%nat+/m*f t 2%nat+/m*f t 4%nat) with (/m*(f t 0%nat+f t 2%nat+f t 4%nat)) by ring. rewrite E. field. exact M. } split; auto. split; auto. split. { rewrite H8. unfold Rdiv. apply Rmult_le_pos. apply f8. apply Rlt_le,Rinv_0_lt_compat. apply pow2_gt_0. now apply Rinv_neq_0_compat. } rewrite Kx_Sl by (now apply Rinv_neq_0_compat). rewrite fK by auto. ring. Qed.
Definition Q (u:R) := 0<mu_ (f u) /\ Ct (Nm (f u)).
Lemma Q_InB u : A<u<B -> (Q u <-> InB (f u)).
Proof. intro Hu. unfold Q,InB. split; intros [M H]; (split; [exact M|]); destruct (bases u Hu ltac:(lra)) as [E1 [E2 [E3 [E4 E5]]]]; apply (Ct_ok (Nm (f u)) E1 E2 E3 E4 E5); exact H. Qed.
Lemma eq_nul (w:vec) i : w 0%nat = 0 -> w 2%nat = 0 -> w 4%nat = 0 -> w 6%nat = 1 -> w 7%nat = 1 -> (i<9)%nat -> F w i = 0.
Proof. intros W0 W2 W4 W6 W7 Hi. rewrite Ham.F_h by auto. cas i 9%nat; try lia; cbn [Ham.Fh]; rewrite ?W0,?W2,?W4; Ham.hd; ring. Qed.
Lemma muc u : A<u<B -> continuous (fun t => mu_ (f t)) u.
Proof. intro Hu. unfold mu_. eapply cont_der. apply ddiv. apply dadd. apply dadd. all: apply (S u Hu); lia. Qed.
Lemma mu_pos s : 0<s<B -> (forall u, 0<=u<s -> Q u) -> 0<mu_ (f s).
Proof. intros Hs H. assert (Hs': A<s<B) by lra. assert (P: 0<=mu_ (f s)). { assert (-mu_ (f s)<=0); [|lra]. apply (clos (fun t => -mu_ (f t)) s). apply (continuous_opp (fun t => mu_ (f t)) s). now apply muc. lra. intros u Hu. destruct (H u Hu) as [M _]. lra. }
 destruct (Rle_lt_or_eq_dec _ _ P) as [|E]; auto. exfalso. assert (G: forall k, (k<3)%nat -> f s (2*k)%nat = 0).
 { intros k Hk. assert (C: continuous (fun t => f t (2*k)%nat) s) by (eapply cont_der; apply (S s Hs'); lia). assert (G1: forall u, 0<=u<s -> 0<=f u (2*k)%nat<=2*mu_ (f u)). { intros u Hu. assert (Hu': A<u<B) by lra. pose proof (H u Hu) as HQ. apply Q_InB in HQ; auto. destruct HQ as [M [I _]]. pose proof (aa_b _ k I Hk) as Bk. replace (f u (2*k)%nat) with (mu_ (f u)*Nm (f u) (2*k)%nat). split; nra. unfold Nm. cas k 3%nat; try lia; cbn [Nat.mul Nat.add Sl]; field; lra. }
  assert (U1: -f s (2*k)%nat<=0). { apply (clos (fun t => -f t (2*k)%nat) s). apply (continuous_opp (fun t => f t (2*k)%nat) s C). lra. intros u Hu. pose proof (G1 u Hu). lra. }
  assert (U2: f s (2*k)%nat-2*mu_ (f s)<=0). { apply (clos (fun t => f t (2*k)%nat-2*mu_ (f t)) s). apply (continuous_minus (fun t => f t (2*k)%nat) (fun t => 2*mu_ (f t)) s C). apply (continuous_scal_r 2 (fun t => mu_ (f t)) s). now apply muc. lra. intros u Hu. pose proof (G1 u Hu). lra. } lra. }
 destruct (f67 s Hs') as [H6 [H7 _]]. assert (Sc: solB (fun _ => f s) A B). { intros t Ht i Hi. rewrite (eq_nul (f s) i (G 0%nat ltac:(lia)) (G 1%nat ltac:(lia)) (G 2%nat ltac:(lia)) H6 H7 Hi). apply dcst. }
 pose proof (uniB f (fun _ => f s) A B s S Sc Hs' (fun i _ => eq_refl) 0 J0) as U. pose proof m0 as M. unfold mu_ in M. rewrite !U in M by lia. pose proof (G 0%nat ltac:(lia)). pose proof (G 1%nat ltac:(lia)). pose proof (G 2%nat ltac:(lia)). cbn [Nat.mul Nat.add] in *. lra. Qed.
Lemma ferme s : 0<s<B -> (forall u, 0<=u<s -> Q u) -> Q s.
Proof. intros Hs H. assert (Hs': A<s<B) by lra. pose proof (mu_pos s Hs H) as M. split; auto. intros p Hp. apply (clos (fun t => fst p (Nm (f t))) s). eapply cont_der. apply (Ct_der f A B s S Hs' ltac:(lra) p Hp). lra. intros u Hu. now apply (H u Hu). Qed.
Lemma ouvert s : 0<=s<B -> Q s -> (forall j, (j<3)%nat -> Rabs (yy (Nm (f s)) j)<s16 nRho) -> exists d, 0<d /\ forall u, s<=u<=s+d -> Q u.
Proof. intros Hs H Y. assert (Hs': A<s<B) by lra. pose proof H as HI. apply Q_InB in HI; auto. destruct HI as [M [I Z]]. destruct H as [_ C].
 assert (D1: exists d, 0<d /\ forall u, s<=u<=s+d -> -mu_ (f u)<=-mu_ (f s)/2). { pose proof (droite (fun t => -mu_ (f t)+mu_ (f s)/2) s) as D. edestruct D as [d [d0 Hd]]. apply dadd. apply dopp. apply (d_mu_ f A B s S Hs'). lra. apply dcst. lra. intro E. exfalso. lra. exists d. split; auto. intros u Hu. pose proof (Hd u Hu). lra. }
 assert (D2: forall L, (forall p, In p L -> In p Lc) -> exists d, 0<d /\ forall u, s<=u<=s+d -> forall p, In p L -> fst p (Nm (f u))<=0).
 { induction L as [|p L IH]; intro HL. exists 1. split. lra. intros u Hu q []. destruct IH as [d [d0 Hd]]. intros q Hq. apply HL. now right. assert (Hp: In p Lc) by (apply HL; now left).
   destruct (droite (fun t => fst p (Nm (f t))) s _ (Ct_der f A B s S Hs' ltac:(lra) p Hp) (C p Hp)) as [e [e0 He]]. intro E. pose proof (Ct_strict _ I Z Y p Hp E) as K. assert (0<mu_ (f s)^3) by (now apply pow_lt). nra.
   exists (Rmin d e). split. now apply Rmin_glb_lt. intros u Hu q [<-|Hq]. apply He. pose proof (Rmin_r d e). lra. apply Hd; auto. pose proof (Rmin_l d e). lra. }
 destruct D1 as [d1 [H1 K1]]. destruct (D2 Lc (fun p H => H)) as [d2 [H2 K2]]. exists (Rmin d1 d2). split. now apply Rmin_glb_lt. intros u Hu. pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2). split. pose proof (K1 u ltac:(lra)). lra. exact (K2 u ltac:(lra)). Qed.
Theorem sortie T : 0<=T<B -> (forall u, 0<=u<=T -> InB (f u)) \/ exists s, 0<=s<=T /\ (forall u, 0<=u<=s -> InB (f u)) /\ exists j, (j<3)%nat /\ Rabs (yy (Nm (f s)) j) = s16 nRho.
Proof. intro HT. destruct (classic (exists s, 0<=s<=T /\ (forall u, 0<=u<=s -> InB (f u)) /\ exists j, (j<3)%nat /\ Rabs (yy (Nm (f s)) j) = s16 nRho)) as [|N]; [now right|left].
 assert (G: forall u, 0<=u<=T -> Q u). { apply induc. lra. apply Q_InB; [exact J0|exact I0]. intros s Hs H. apply ferme; auto. lra.
  intros s Hs H. destruct (ouvert s ltac:(lra) (H s ltac:(lra))) as [d [d0 Hd]].
  { intros j Hj. pose proof (H s ltac:(lra)) as Qs. apply Q_InB in Qs; [|lra]. destruct Qs as [_ [I _]]. destruct (Rle_lt_or_eq_dec _ _ (N_y _ I j Hj)) as [|E]; auto. exfalso. apply N. exists s. split. lra. split. intros u Hu. apply Q_InB. lra. now apply H. now exists j. }
  exists d. split; auto. }
 intros u Hu. apply Q_InB. lra. now apply G. Qed.
Lemma mu_dec T : 0<=T<B -> (forall u, 0<=u<=T -> InB (f u)) -> mu_ (f T)<=mu_ (f 0).
Proof. intros HT H. apply (mono_neg (fun t => mu_ (f t)) (fun t => mu_ (f t)^4*mA (Nm (f t))) 0 T). lra. intros t Ht. apply (d_mu_ f A B t S). lra. destruct (H t Ht). lra. intros t Ht. destruct (H t Ht) as [M [I Z]]. destruct (faces _ I Z) as [[_ [_ [C _]]] _]. assert (0<mu_ (f t)^4) by (now apply pow_lt). nra. Qed.
Lemma borne T : 0<=T<B -> (forall u, 0<=u<=T -> InB (f u)) -> forall i, (i<9)%nat -> Rabs (f T i)<=4+2*mu_ (f 0)+f 0 8%nat.
Proof. intros HT H i Hi. pose proof (mu_dec T HT H) as D. pose proof m0 as M0. pose proof f8 as P8. destruct (f67 T ltac:(lra)) as [H6 [H7 H8]]. destruct (H T ltac:(lra)) as [M [I _]].
 assert (GA: forall k, (k<3)%nat -> Rabs (f T (2*k)%nat)<=2*mu_ (f 0)). { intros k Hk. pose proof (aa_b _ k I Hk) as Bk. replace (f T (2*k)%nat) with (mu_ (f T)*Nm (f T) (2*k)%nat). apply Rabs_le. split; nra. unfold Nm. cas k 3%nat; try lia; cbn [Nat.mul Nat.add Sl]; field; lra. }
 assert (GB: forall k, (k<3)%nat -> Rabs (f T (2*k+1)%nat)<=4). { intros k Hk. pose proof (bb_b _ k I Hk) as Bk. unfold Nm in Bk. cas k 3%nat; try lia; cbn [Nat.mul Nat.add Sl] in Bk; exact Bk. }
 cas i 9%nat; try lia.
 - pose proof (GA 0%nat ltac:(lia)) as G. cbn [Nat.mul Nat.add] in G. lra. - pose proof (GB 0%nat ltac:(lia)) as G. cbn [Nat.mul Nat.add] in G. lra. - pose proof (GA 1%nat ltac:(lia)) as G. cbn [Nat.mul Nat.add] in G. lra. - pose proof (GB 1%nat ltac:(lia)) as G. cbn [Nat.mul Nat.add] in G. lra. - pose proof (GA 2%nat ltac:(lia)) as G. cbn [Nat.mul Nat.add] in G. lra. - pose proof (GB 2%nat ltac:(lia)) as G. cbn [Nat.mul Nat.add] in G. lra.
 - rewrite H6. rewrite Rabs_R1. lra. - rewrite H7,Rabs_R1. lra. - rewrite H8. rewrite Rabs_right by lra. lra. Qed.
End S.
