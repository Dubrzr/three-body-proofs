(* Du critere calcule au mouvement de Newton : a l'instant ou le critere est vrai, l'etoile k s'en va pour toujours. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Bloc1 Bloc4 Bloc5 Bloc7 Lien1 Lien2 Lien3 Lien4 Lien5 Lien6 Trois CritL CritL2 SuitL FuiteL FuiteM. Require Ham. Import ListNotations. Open Scope R_scope.
(* l'etoile k s'en va pour toujours, le couple (a,b) reste serre *)
Definition part (m:mouvement) (k:nat) := exists T v D, 0<v /\ forall t, T<=t -> forall a b, corps a -> corps b -> a<>k -> b<>k -> a<>b -> ecart m a b t<D /\ v*(t-T)<ecart m a k t.
Section P.
Variables (m:mouvement)(A:R). Hypotheses (A0:A<0)(NI:forall B, newton m A B)(Ar:arret m 0)(NA:~aligne m 0).
Lemma N1 t : A<t -> A<t<t+1. Proof. lra. Qed.
Lemma pos_ t i j : A<t -> corps i -> corps j -> i<>j -> 0<ecart m i j t. Proof. intros Ht. apply (ecp m A (t+1) (NI _) t i j (N1 t Ht)). Qed.
Definition hh0 := /ecart m 2 3 0+/ecart m 1 3 0+/ecart m 1 2 0.
Lemma hh0p : 0<hh0. Proof. unfold hh0. pose proof c1 as C1. pose proof c2 as C2. pose proof c3 as C3. assert (P1: 0<ecart m 2 3 0) by (apply pos_; auto). assert (P2: 0<ecart m 1 3 0) by (apply pos_; auto). assert (P3: 0<ecart m 1 2 0) by (apply pos_; auto). pose proof (Rinv_0_lt_compat _ P1). pose proof (Rinv_0_lt_compat _ P2). pose proof (Rinv_0_lt_compat _ P3). lra. Qed.
Definition ener t := (U m 1 t^2+V m 1 t^2+U m 2 t^2+V m 2 t^2+U m 3 t^2+V m 3 t^2)/2-/ecart m 2 3 t-/ecart m 1 3 t-/ecart m 1 2 t.
Lemma ener_c t : A<t -> ener t = -hh0.
Proof. intro Ht. set (B := Rmax t 0+1). assert (HB: t<B /\ 0<B) by (unfold B; pose proof (Rmax_l t 0); pose proof (Rmax_r t 0); lra). pose proof (NI B) as N. pose proof c1 as C1. pose proof c2 as C2. pose proof c3 as C3.
 transitivity (ener 0). 2:{ unfold ener,hh0. destruct (Ar 1%nat C1) as [-> ->]. destruct (Ar 2%nat C2) as [-> ->]. destruct (Ar 3%nat C3) as [-> ->]. field. repeat split; apply Rgt_not_eq,pos_; auto. }
 apply (cste ener A B); auto; try lra. intros u Hu. assert (n23: ecart m 2 3 u<>0) by (apply (nzc m A B N); auto). assert (n13: ecart m 1 3 u<>0) by (apply (nzc m A B N); auto). assert (n12: ecart m 1 2 u<>0) by (apply (nzc m A B N); auto).
 pose proof (dU m A B N u 1%nat Hu C1) as a1. pose proof (dU m A B N u 2%nat Hu C2) as a2. pose proof (dU m A B N u 3%nat Hu C3) as a3. pose proof (dV m A B N u 1%nat Hu C1) as b1. pose proof (dV m A B N u 2%nat Hu C2) as b2. pose proof (dV m A B N u 3%nat Hu C3) as b3.
 pose proof (dec m A B N u 2 3 Hu C2 C3 ltac:(lia)) as e1. pose proof (dec m A B N u 1 3 Hu C1 C3 ltac:(lia)) as e2. pose proof (dec m A B N u 1 2 Hu C1 C2 ltac:(lia)) as e3. unfold ener. auto_derive. repeat split; auto; eexists; eassumption.
 rewrite (UD _ u _ a1),(UD _ u _ a2),(UD _ u _ a3),(UD _ u _ b1),(UD _ u _ b2),(UD _ u _ b3),(UD _ u _ e1),(UD _ u _ e2),(UD _ u _ e3). unfold acc,attr. rewrite (ec_sym m 2 1),(ec_sym m 3 1),(ec_sym m 3 2). field. auto. Qed.
(* noms generiques : a et b le couple, c l'etoile qui s'en va *)
Definition XXm (a b c:nat) := XX (X m a) (Y m a) (X m b) (Y m b) (X m c) (Y m c).
Definition GGm (a b c:nat) := GG (X m a) (Y m a) (X m b) (Y m b) (X m c) (Y m c) (U m a) (V m a) (U m b) (V m b) (U m c) (V m c).
Definition perm3 (a b c:nat) := corps a /\ corps b /\ corps c /\ a<>b /\ a<>c /\ b<>c.
Lemma fait a b c : perm3 a b c -> forall t0, A<t0 -> ecart m a b t0<2*(/(2*hh0)) -> /(2*hh0)*/(2*hh0)<XXm a b c t0 -> 0<GGm a b c t0 ->
 3*sqrt (XXm a b c t0)/(XXm a b c t0-/(2*hh0)*/(2*hh0))<GGm a b c t0*GGm a b c t0/(2*XXm a b c t0) -> exists v, 0<v /\ forall t, t0<=t -> ecart m a b t</hh0 /\ v*(t-t0)<ecart m a c t /\ v*(t-t0)<ecart m b c t.
Proof. intros [Ca [Cb [Cc [n1 [n2 n3]]]]] t0 Ht0 H1 H2 H3 H4. pose proof hh0p as hp.
 apply (evasion (X m a) (Y m a) (X m b) (Y m b) (X m c) (Y m c) (U m a) (V m a) (U m b) (V m b) (U m c) (V m c) A t0 Ht0) with (h := hh0); auto.
 - intros t Ht. pose proof (N1 t Ht) as Hu. pose proof (NI (t+1)) as N. change (dq (X m a) (Y m a) (X m b) (Y m b) t) with (ecart m a b t). change (dq (X m a) (Y m a) (X m c) (Y m c) t) with (ecart m a c t). change (dq (X m b) (Y m b) (X m c) (Y m c) t) with (ecart m b c t).
   assert (F: forall i j k, perm3 i j k -> forall z, acc m z i t = (z j t-z i t)/ecart m i j t^3+(z k t-z i t)/ecart m i k t^3). { intros i j k [[->|[->| ->]] [[->|[->| ->]] [[->|[->| ->]] [d1 [d2 d3]]]]] z; try congruence; unfold acc,attr; ring. }
   split; [now apply pos_|]. split; [now apply pos_|]. split; [now apply pos_|]. repeat (split; [first [now apply (Lien4.dX m A (t+1) N)|now apply (dY m A (t+1) N)]|]).
   split. rewrite <- (F a b c ltac:(repeat split; auto) (X m)). now apply (dU m A (t+1) N). split. rewrite <- (F a b c ltac:(repeat split; auto) (Y m)). now apply (dV m A (t+1) N).
   rewrite (ec_sym m a b t). split. rewrite <- (F b a c ltac:(repeat split; auto) (X m)). now apply (dU m A (t+1) N). split. rewrite <- (F b a c ltac:(repeat split; auto) (Y m)). now apply (dV m A (t+1) N).
   rewrite (ec_sym m a c t),(ec_sym m b c t). split. rewrite <- (F c a b ltac:(repeat split; auto) (X m)). now apply (dU m A (t+1) N). rewrite <- (F c a b ltac:(repeat split; auto) (Y m)). now apply (dV m A (t+1) N).
 - intros t Ht. change (dq (X m a) (Y m a) (X m b) (Y m b) t) with (ecart m a b t). change (dq (X m a) (Y m a) (X m c) (Y m c) t) with (ecart m a c t). change (dq (X m b) (Y m b) (X m c) (Y m c) t) with (ecart m b c t). rewrite <- (ener_c t Ht). unfold ener.
   destruct Ca as [->|[->| ->]]; destruct Cb as [->|[->| ->]]; destruct Cc as [->|[->| ->]]; try congruence; rewrite ?(ec_sym m 2 1),?(ec_sym m 3 1),?(ec_sym m 3 2); lra.
 - assert (P: 0<ecart m a b t0) by now apply pos_. assert (E: ecart m a b t0*ecart m a b t0 = 4*SS (X m a) (Y m a) (X m b) (Y m b) t0) by (unfold ecart; rewrite sqrt_sqrt by (pose proof (pow2_ge_0 (X m b t0-X m a t0)); pose proof (pow2_ge_0 (Y m b t0-Y m a t0)); lra); unfold SS,rx,ry; field). unfold FuiteM.c. nra.
 - unfold HH. unfold FuiteM.c. unfold Rr. fold (XXm a b c t0) (GGm a b c t0). lra. Qed.
Lemma quatre a b c t : perm3 a b c -> 2*(ecart m a c t*ecart m a c t+ecart m b c t*ecart m b c t)-ecart m a b t*ecart m a b t = 4*XXm a b c t.
Proof. intros _. assert (S: forall i j, ecart m i j t*ecart m i j t = (X m j t-X m i t)^2+(Y m j t-Y m i t)^2). { intros i j. unfold ecart. apply sqrt_sqrt. pose proof (pow2_ge_0 (X m j t-X m i t)). pose proof (pow2_ge_0 (Y m j t-Y m i t)). lra. } rewrite !S. unfold XXm,XX,px,py. field. Qed.
Lemma dXXm a b c t : perm3 a b c -> A<t -> is_derive (XXm a b c) t (2*GGm a b c t).
Proof. intros [Ca [Cb [Cc _]]] Ht. pose proof (N1 t Ht) as Hu. pose proof (NI (t+1)) as N. pose proof (Lien4.dX m A (t+1) N t a Hu Ca) as x1. pose proof (Lien4.dX m A (t+1) N t b Hu Cb) as x2. pose proof (Lien4.dX m A (t+1) N t c Hu Cc) as x3. pose proof (Lien4.dY m A (t+1) N t a Hu Ca) as y1. pose proof (Lien4.dY m A (t+1) N t b Hu Cb) as y2. pose proof (Lien4.dY m A (t+1) N t c Hu Cc) as y3.
 unfold XXm,XX,px,py. auto_derive. repeat split; eexists; eassumption. rewrite (UD _ t _ x1),(UD _ t _ x2),(UD _ t _ x3),(UD _ t _ y1),(UD _ t _ y2),(UD _ t _ y3). unfold GGm,GG,px,py,wx,wy. field. Qed.
End P.
(* la derivee de X4 le long d'une solution regularisee *)
Lemma dext (f g:R->R) t (l:R) : (forall u:R, f u = g u :> R) -> is_derive f t l -> is_derive g t l. Proof. intros E H. eapply is_derive_ext; [|exact H]. exact E. Qed.
Lemma dX4g (a1 a2 a3:R->R) t d1 d2 d3 : is_derive a1 t d1 -> is_derive a2 t d2 -> is_derive a3 t d3 ->
 is_derive (fun t => fx4 (a2 t*a2 t+a3 t*a3 t) (a1 t*a1 t+a3 t*a3 t) (a1 t*a1 t+a2 t*a2 t)) t (dXf (a2 t*a2 t+a3 t*a3 t) (a1 t*a1 t+a3 t*a3 t) (a1 t*a1 t+a2 t*a2 t) (a1 t*d1) (a2 t*d2) (a3 t*d3)).
Proof. intros H1 H2 H3. unfold fx4,dXf. auto_derive. repeat split; eexists; eassumption. rewrite (UD a1 t d1 H1),(UD a2 t d2 H2),(UD a3 t d3 H3). ring. Qed.
Lemma fx4_c a b c : fx4 a b c = fx4 b a c. Proof. unfold fx4. ring. Qed.
Lemma dXf_c a b c x y z : dXf a b c x y z = dXf b a c y x z. Proof. unfold dXf. ring. Qed.
Lemma dX4 (f:R->vec) A B t k : solB f A B -> A<t<B -> f t 6%nat = 1 -> f t 7%nat = 1 -> (k = 1 \/ k = 2 \/ k = 3)%nat -> is_derive (fun t => X4 k (f t)) t (dX k (f t)).
Proof. intros S Ht E6 E7 Hk. assert (D: forall i, (i<9)%nat -> is_derive (fun t => f t i) t (Ham.Fh (f t) i)) by (intros i Hi; rewrite <- Ham.F_h by auto; now apply (S t Ht)). pose proof (D 0%nat ltac:(lia)) as D0. pose proof (D 2%nat ltac:(lia)) as D2. pose proof (D 4%nat ltac:(lia)) as D4.
 destruct Hk as [->|[->| ->]]; unfold X4,dX,Qh,R1,R2,R3; cbn [Nat.mul Nat.add].
 - pose proof (dX4g (fun t => f t 2%nat) (fun t => f t 4%nat) (fun t => f t 0%nat) t _ _ _ D2 D4 D0) as K. cbv beta in K. eapply dval; [eapply dext; [|exact K]|]. intro u. cbv beta. unfold fx4. ring. unfold dXf. ring.
 - pose proof (dX4g (fun t => f t 4%nat) (fun t => f t 0%nat) (fun t => f t 2%nat) t _ _ _ D4 D0 D2) as K. cbv beta in K. eapply dval; [eapply dext; [|exact K]|]. intro u. cbv beta. unfold fx4. ring. unfold dXf. ring.
 - pose proof (dX4g (fun t => f t 0%nat) (fun t => f t 2%nat) (fun t => f t 4%nat) t _ _ _ D0 D2 D4) as K. cbv beta in K. eapply dval; [eapply dext; [|exact K]|]. intro u. cbv beta. unfold fx4. ring. unfold dXf. ring. Qed.
(* deux fonctions egales a droite de T ont la meme derivee en T *)
Lemma cote (p:R->R) T T' l : T<T' -> (forall u, T<=u<=T' -> p u = 0) -> is_derive p T l -> l = 0.
Proof. intros H0 E D. destruct (Req_dec l 0) as [|n]; auto. exfalso. apply is_derive_Reals in D. assert (e: 0<Rabs l) by now apply Rabs_pos_lt. destruct (D (Rabs l) e) as [d Hd]. set (h := Rmin (d/2) (T'-T)). pose proof (cond_pos d) as dp. assert (h0: 0<h) by (unfold h; apply Rmin_glb_lt; lra). assert (h1: h<=d/2) by apply Rmin_l. assert (h2: h<=T'-T) by apply Rmin_r.
 assert (K: Rabs ((p (T+h)-p T)/h-l)<Rabs l). { apply Hd. lra. rewrite Rabs_right; lra. } rewrite (E (T+h)),(E T) in K by lra. replace ((0-0)/h-l) with (-l) in K by (field; lra). rewrite Rabs_Ropp in K. lra. Qed.
Section V.
Variables (m:mouvement)(A:R). Hypotheses (A0:A<0)(NI:forall B, newton m A B)(Ar:arret m 0)(NA:~aligne m 0).
Definition pa_ (k:nat) := match k with 1%nat => 2%nat | 2%nat => 3%nat | _ => 1%nat end.
Definition pb_ (k:nat) := match k with 1%nat => 3%nat | 2%nat => 1%nat | _ => 2%nat end.
Lemma pp_ k : (k = 1 \/ k = 2 \/ k = 3)%nat -> perm3 (pa_ k) (pb_ k) k.
Proof. intros [->|[->| ->]]; unfold perm3,pa_,pb_; repeat split; auto using c1,c2,c3; lia. Qed.
Lemma alg (H X4 L G z:R) : 0<H -> 0<L -> 0<z -> 0<G -> 0<X4 -> 96*(H^2*(X4*(X4+z^2)*L^2))<z*((8*L*G)^2*(H^2*X4-1)) -> let X := X4/4 in /(2*H)*/(2*H)<X /\ 3*sqrt X/(X-/(2*H)*/(2*H))<G*G/(2*X).
Proof. intros H0 L0 z0 G0 X0 K. cbv zeta. set (X := X4/4). assert (Xp: 0<X) by (unfold X; lra). assert (E: X4 = 4*X) by (unfold X; field). set (s := sqrt X). assert (s0: 0<s) by now apply sqrt_lt_R0. assert (s2: s*s = X) by (apply sqrt_sqrt; lra). rewrite E in K. clearbody X. clear E X0 X4.
 assert (H2: 0<H*H) by nra. assert (L2: 0<L*L) by nra.
 assert (K1: 96*(H*H)*(4*X)*(4*X+z*z)<64*z*(G*G)*(4*(H*H)*X-1)). { apply Rmult_lt_reg_r with (L*L); auto. nra. }
 assert (P0: 0<(H*H)*X) by now apply Rmult_lt_0_compat.
 assert (K2: 4*z*s<=4*X+z*z) by (pose proof (Rle_0_sqr (2*s-z)) as Q; unfold Rsqr in Q; nra).
 assert (K3: 96*(H*H)*(4*X)*(4*z*s)<64*z*(G*G)*(4*(H*H)*X-1)). { eapply Rle_lt_trans; [|exact K1]. apply Rmult_le_compat_l; auto. nra. }
 assert (K4: 24*((H*H)*X)*s<(G*G)*(4*(H*H)*X-1)). { apply Rmult_lt_reg_r with (64*z); nra. }
 assert (G2: 0<G*G) by nra. assert (P1: 0<4*(H*H)*X-1). { assert (0<24*((H*H)*X)*s) by nra. apply Rnot_le_lt. intro Q. assert ((G*G)*(4*(H*H)*X-1)<=0) by nra. lra. }
 assert (C2: /(2*H)*/(2*H) = /(4*(H*H))) by (field; lra). rewrite C2. assert (P2: 0</(4*(H*H))) by (apply Rinv_0_lt_compat; lra). assert (C3: 4*(H*H)*/(4*(H*H)) = 1) by (field; lra). set (c := /(4*(H*H))) in *. clearbody c.
 assert (P3: c<X). { apply Rmult_lt_reg_l with (4*(H*H)). lra. lra. } split; auto. fold s.
 assert (K5: 6*X*s<(G*G)*(X-c)). { apply Rmult_lt_reg_l with (4*(H*H)). lra. replace (4*(H*H)*(G*G*(X-c))) with ((G*G)*(4*(H*H)*X-4*(H*H)*c)) by ring. rewrite C3. lra. }
 apply Rmult_lt_reg_r with ((X-c)*(2*X)). nra. replace (3*s/(X-c)*((X-c)*(2*X))) with (6*X*s) by (field; lra). replace (G*G/(2*X)*((X-c)*(2*X))) with ((G*G)*(X-c)) by (field; lra). exact K5. Qed.
Lemma ext9 (x y:vec) : eq9 x y -> R1 x = R1 y /\ R2 x = R2 y /\ R3 x = R3 y. Proof. intro E. unfold R1,R2,R3. rewrite !(E 0%nat),!(E 2%nat),!(E 4%nat) by lia. auto. Qed.
Theorem vers_newton k : (k = 1 \/ k = 2 \/ k = 3)%nat -> Fi_ (CritR k) (y0 m) -> part m k.
Proof. intros Hk [f [Af [Bf [T [D [HT C]]]]]]. set (T' := (T+Bf)/2). assert (HT': T<T'<Bf) by (unfold T'; lra). pose proof (pp_ k Hk) as PP. pose proof (Jf m f Af Bf D) as J.
 assert (tp: 0<=th f T'). { rewrite <- (th0 f). apply (th_mono m f Af Bf D); lra. } set (t5 := th f T'+1). set (B := t5+1). assert (T5: 0<t5<B) by (unfold B,t5; lra). assert (B0: 0<B) by lra. pose proof (NI B) as N.
 destruct (depart_ m A B N A0 B0 Ar NA f Af Bf D) as [ep [ps0 [Ep E0]]].
 assert (Pn: forall u, 0<=u<=T' -> Pk (f u)). { intros u Hu. apply (suivi m A B N A0 B0 Ar NA f Af Bf D ep ps0 Ep E0 t5 T5 T'); try lra. unfold t5; lra. }
 assert (RR: forall u, 0<=u<=T' -> R1 (f u) = ecart m 2 3 (th f u) /\ R2 (f u) = ecart m 1 3 (th f u) /\ R3 (f u) = ecart m 1 2 (th f u)).
 { intros u Hu. destruct (Req_dec u 0) as [->|n]. rewrite th0. destruct (ext9 _ _ (f0 m f Af Bf D)) as [-> [-> ->]]. apply (R0 m A B N A0 B0 NA). apply (egR m A B N A0 B0 Ar NA f Af Bf D ep ps0 Ep E0 t5 T5); try lra. apply Rle_trans with (th f T'). apply (th_mono m f Af Bf D); lra. unfold t5; lra. intros v Hv. apply Pn. lra. }
 set (t0 := th f T). assert (t00: 0<=t0). { unfold t0. rewrite <- (th0 f). apply (th_mono m f Af Bf D); lra. } assert (At: A<t0) by lra.
 assert (X4e: forall u, 0<=u<=T' -> X4 k (f u) = 4*XXm m (pa_ k) (pb_ k) k (th f u)).
 { intros u Hu. rewrite <- (quatre m _ _ _ _ PP). destruct (RR u Hu) as [r1 [r2 r3]]. destruct Hk as [->|[->| ->]]; unfold X4,fx4; cbn [pa_ pb_]; rewrite r1,r2,r3,?(ec_sym m 2 1),?(ec_sym m 3 1),?(ec_sym m 3 2); ring. }
 assert (Rke: Rk k (f T) = ecart m (pa_ k) (pb_ k) t0). { destruct (RR T ltac:(lra)) as [r1 [r2 r3]]. fold t0 in r1,r2,r3. destruct Hk as [->|[->| ->]]; unfold Rk; cbn [pa_ pb_]; rewrite ?r1,?r2,?r3,?(ec_sym m 3 1); reflexivity. }
 assert (F8: f T 8%nat = hh0 m). { rewrite (par_cst f Af Bf (Sol m f Af Bf D) T 0 8%nat) by (auto using Jf||lia||lra). rewrite (f0 m f Af Bf D) by lia. reflexivity. }
 assert (Dx: dX k (f T) = 8*GGm m (pa_ k) (pb_ k) k t0*lam (f T)).
 { assert (Q: dX k (f T)-4*(lam (f T)*(2*GGm m (pa_ k) (pb_ k) k t0)) = 0); [|lra]. apply (cote (fun u => X4 k (f u)-4*XXm m (pa_ k) (pb_ k) k (th f u)) T T'). lra. intros u Hu. rewrite X4e by lra. ring.
   apply dsub. apply (dX4 f Af Bf T k (Sol m f Af Bf D)); auto; try lra. apply (F6 m f Af Bf D); lra. apply (F7 m f Af Bf D); lra. apply dsca. pose proof (is_derive_comp (XXm m (pa_ k) (pb_ k) k) (th f) T _ _ (dXXm m A NI _ _ _ _ PP At) (dth m f Af Bf D T ltac:(lra))) as K. exact K. }
 destruct C as [z [z0 [c1' [c2' c3']]]]. rewrite F8 in c2',c3'. rewrite Rke in c2'. pose proof (hh0p m A A0 NI) as hp. destruct PP as [Ca [Cb [Cc [n1 [n2 n3]]]]]. destruct (RR T ltac:(lra)) as [r1 [r2 r3]]. fold t0 in r1,r2,r3.
 assert (p1: 0<R1 (f T)) by (rewrite r1; apply (pos_ m A NI); auto using c1,c2,c3; lia). assert (p2: 0<R2 (f T)) by (rewrite r2; apply (pos_ m A NI); auto using c1,c2,c3; lia). assert (p3: 0<R3 (f T)) by (rewrite r3; apply (pos_ m A NI); auto using c1,c2,c3; lia).
 set (L := R1 (f T)*R2 (f T)*R3 (f T)) in *. assert (L0: 0<L) by (unfold L; repeat apply Rmult_lt_0_compat; auto). assert (La: lam (f T) = 8*L) by (unfold lam,L; ring). rewrite La in Dx. set (G := GGm m (pa_ k) (pb_ k) k t0) in *.
 assert (G0: 0<G). { rewrite Dx in c1'. apply Rmult_lt_reg_r with (64*L); nra. } replace (dX k (f T)/8) with (8*L*G) in c3' by (rewrite Dx; field).
 pose proof (X4e T ltac:(lra)) as X4T. fold t0 in X4T. pose proof (pos_ m A NI t0 _ _ At Ca Cc n2) as e1. pose proof (pos_ m A NI t0 _ _ At Cb Cc n3) as e2. pose proof (pos_ m A NI t0 _ _ At Ca Cb n1) as e3.
 assert (XX0: 0<=XXm m (pa_ k) (pb_ k) k t0) by (unfold XXm,XX; apply Rplus_le_le_0_compat; exact (Rle_0_sqr _)).
 assert (X40: 0<X4 k (f T)). { destruct (Rle_lt_or_eq_dec 0 (X4 k (f T))) as [q|q]; auto. rewrite X4T; lra. exfalso. rewrite <- q in c3'. assert (0<=(8*L*G)^2) by apply pow2_ge_0. nra. }
 destruct (alg (hh0 m) (X4 k (f T)) L G z hp L0 z0 G0 X40 c3') as [a1 a2]. replace (X4 k (f T)/4) with (XXm m (pa_ k) (pb_ k) k t0) in a1,a2 by lra.
 assert (a0: ecart m (pa_ k) (pb_ k) t0<2*/(2*hh0 m)). { replace (2*/(2*hh0 m)) with (/hh0 m) by (field; lra). apply Rmult_lt_reg_r with (hh0 m); auto. rewrite Rinv_l by lra. exact c2'. }
 destruct (fait m A A0 NI Ar (pa_ k) (pb_ k) k (pp_ k Hk) t0 At a0 a1 G0 a2) as [v [v0 Hv]].
 exists t0,v,(/hh0 m). split; auto. intros t Ht a b Ha Hb na nb nab. destruct (Hv t Ht) as [h1 [h2 h3]].
 destruct Hk as [->|[->| ->]]; cbn [pa_ pb_] in *; destruct Ha as [->|[->| ->]]; destruct Hb as [->|[->| ->]]; try congruence; split; auto; try (rewrite ec_sym; assumption). Qed.
End V.
