(* Un mouvement qui existe aussi loin que l'on veut dans l'avenir ; recollement ; un seul mouvement pour tous les temps. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot FlotH Topo1 Vis Prog26 Outil26 Flot26 Base30 Chaine30 Euler30 Flot30 Conv30 Etat30 Limite30 Taille30 Triple30 Voisin30 Vol30 CasA30 Bornes30 Exact Infini30. Open Scope R_scope.
Notation Loc14 := (loc2 14 p_pl oq_ Oq_ Oqo Pq_).
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation ac := (acc m1 m2 m3 0). Notation nw := (nw m1 m2 m3). Notation e14 := (et14 m1 m2 m3). Notation Ms := (Ms m1 m2 m3).
Lemma nw_inc X V A B A' B' : A<=A' -> B'<=B -> nw X V A B -> nw X V A' B'. Proof. intros a b H t Ht. apply H. lra. Qed.
Section Z.
Variables (z:vec) (c ep:R). Hypotheses (c0 : 0<c) (Hz : forall e, (e<3)%nat -> 2*c<=ns e z) (ep0 : 0<ep) (epc : 4*ep<=c).
Notation pres_ := (pres_ z ep). Notation n1 := (n1 m1 m2 m3 c ep).
Theorem avance n x v B : n1<=n -> pres_ n x v -> 0<B -> exists h X V, 0<h /\ nw X V (-h) B /\ forall i, (i<4)%nat -> X 0 i = x i /\ V 0 i = v i.
Proof. intros Hn P B0. pose proof (Ca0 m1 m2 m3 M1 M2 M3 c c0) as ca. assert (n0: 1<=n) by (assert (0<6*(2*Ms/c^2)/ep) by (apply Rdiv_lt_0_compat; lra); unfold Infini30.n1 in Hn; lra).
 set (Z := Rabs (z 0%nat)+Rabs (z 1%nat)+Rabs (z 2%nat)+Rabs (z 3%nat)). assert (Zb: 0<=Z /\ forall i, (i<4)%nat -> Rabs (z i)<=Z). { pose proof (Rabs_pos (z 0%nat)). pose proof (Rabs_pos (z 1%nat)). pose proof (Rabs_pos (z 2%nat)). pose proof (Rabs_pos (z 3%nat)). split. unfold Z. lra. apply q4; unfold Z; lra. } destruct Zb as [Z0 Zb].
 assert (Nx: forall e, (e<3)%nat -> c<=ns e x). { intros e He. pose proof (ns_lip e x (fun i => n*z i) (ep/6*n) (fun i Hi => proj1 (P i Hi))) as l. assert (E: ns e (fun i => n*z i) = n*ns e z). { apply Rsqr_inj. apply ns0. apply Rmult_le_pos; [lra|apply ns0]. unfold Rsqr. rewrite ns2. replace (n*ns e z*(n*ns e z)) with (n^2*(ns e z*ns e z)) by ring. rewrite ns2. destruct e as [|[|e]]; cbn [s1 s2]; ring. } rewrite E in l. apply Rabs_le_between in l. assert (n*(2*c)<=n*ns e z) by (apply Rmult_le_compat_l; [lra|now apply Hz]). assert (4*(ep/6*n)<=c*n) by (replace (4*(ep/6*n)) with ((4*ep/6)*n) by field; apply Rmult_le_compat_r; lra). assert (c*1<=c*n) by (apply Rmult_le_compat_l; lra). lra. }
 set (M1_ := (n+B+1)*(Z+ep)+(Z+ep)+/c+m1+m2+m3). assert (ic: 0</c) by now apply Rinv_0_lt_compat. assert (Mp: 0<=(n+B+1)*(Z+ep)) by (apply Rmult_le_pos; lra).
 assert (Bs: forall X V A S t, nw X V A S -> A<0<S -> (forall i, (i<4)%nat -> X 0 i = x i /\ V 0 i = v i) -> S<=B+1 -> 0<=t<S -> forall i, (i<14)%nat -> Rabs (e14 (X t) (V t) i)<=M1_).
 { intros X V A S t H AS E HS Ht. assert (P': pres_ n (X 0) (V 0)) by (intros i Hi; destruct (E i Hi) as [-> ->]; now apply P). destruct (loin_inf m1 m2 m3 M1 M2 M3 z c ep c0 Hz ep0 epc n X V A S Hn H AS P' t Ht) as [q1 [q2 _]]. assert (cn: c*1<=c*(n+t)) by (apply Rmult_le_compat_l; lra). intros i Hi. eapply Rle_trans.
   apply (e14_b m1 m2 m3 M1 M2 M3 (X t) (V t) ((n+B+1)*(Z+ep)) (Z+ep) c); auto; try lra. intros e He. pose proof (q2 e He). lra. intros j Hj. destruct (q1 j Hj) as [a b]. pose proof (Zb j Hj) as zj. split.
   - replace (X t j) with ((X t j-(n+t)*z j)+(n+t)*z j) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite (Rabs_mult (n+t)),(Rabs_right (n+t)) by lra. assert ((n+t)*Rabs (z j)<=(n+t)*Z) by (apply Rmult_le_compat_l; lra). apply Rle_trans with ((n+t)*(Z+ep)). lra. apply Rmult_le_compat_r; lra.
   - replace (V t j) with ((V t j-z j)+z j) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. - unfold M1_. lra. }
 assert (E0b: forall i, (i<14)%nat -> Rabs (e14 x v i)<=M1_). { assert (n1_: ep*n<=(n+B+1)*ep) by (assert (0<=(B+1)*ep) by (apply Rmult_le_pos; lra); lra). intros i Hi. eapply Rle_trans. apply (e14_b m1 m2 m3 M1 M2 M3 x v ((n+B+1)*(Z+ep)) (Z+ep) c); auto; try lra. intros j Hj. destruct (P j Hj) as [a b]. pose proof (Zb j Hj) as zj. split.
   - replace (x j) with ((x j-n*z j)+n*z j) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite (Rabs_mult n),(Rabs_right n) by lra. assert (n*Rabs (z j)<=n*Z) by (apply Rmult_le_compat_l; lra). assert (0<=(B+1)*Z) by (apply Rmult_le_pos; lra). assert (0<ep*n) by (apply Rmult_lt_0_compat; lra). lra.
   - replace (v j) with ((v j-z j)+z j) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. - unfold M1_. lra. }
 assert (M1p: 0<=M1_) by (unfold M1_; lra). destruct (Loc14 M1_ M1p) as [h0 [C [h00 [_ Lo]]]]. destruct (Lo _ E0b) as [f0 [S0 [F0 Bf0]]]. destruct (prolonge 14 p_pl oq_ Oq_ Oqo Pq_ (M1_+1) ltac:(lra)) as [h' [h'0 Pr]].
 assert (Px: forall e, (e<3)%nat -> 0<ns e x) by (intros e He; pose proof (Nx e He); lra).
 assert (Pk: forall k:nat, exists f S, svq f (-h0) S /\ eqd 14 (f 0) (e14 x v) /\ 0<S<=B+1 /\ (B<=S \/ INR k*h'<=S)).
 { induction k as [|k [f [S [Sf [Ef [HS HB]]]]]].
   - exists f0,(Rmin h0 (B+1)). pose proof (Rmin_l h0 (B+1)). pose proof (Rmin_r h0 (B+1)). split. eapply sv_inc; [| |exact S0]; lra. split; auto. split. split; [apply Rmin_glb_lt; lra|lra]. right. simpl. rewrite Rmult_0_l. apply Rmin_glb; lra.
   - destruct (Rle_dec B S) as [L|L]. exists f,S. exact (conj Sf (conj Ef (conj HS (or_introl L)))).
     assert (Hnw: nw (pq f) (vq f) (-h0) S) by (apply (sv_nw m1 m2 m3 f (-h0) S x v); auto; lra). assert (Bd: forall t, -h0<t<S -> forall i, (i<14)%nat -> Rabs (f t i)<=M1_+1).
     { intros t Ht i Hi. destruct (Rlt_dec t 0) as [N|N].
       - assert (E: eqd 14 (f t) (f0 t)). { apply (sv_u 14 p_pl oq_ Oq_ Oqo Pq_ f f0 (-h0) (Rmin h0 S) 0). eapply sv_inc; [| |exact Sf]; [lra|apply Rmin_r]. eapply sv_inc; [| |exact S0]; [lra|apply Rmin_l]. split; [lra|apply Rmin_glb_lt; lra]. intros j Hj. now rewrite Ef,F0. split; [lra|apply Rmin_glb_lt; lra]. } rewrite (E i Hi). apply (Bf0 t ltac:(lra) i Hi).
       - assert (E: forall t, -h0<t<S -> eqd 14 (f t) (e14 (pq f t) (vq f t))). { intros s Hs. apply (sv_u 14 p_pl oq_ Oq_ Oqo Pq_ f (fun s => e14 (pq f s) (vq f s)) (-h0) S 0); auto; try lra. now apply nw_sv. intros j Hj. rewrite Ef by auto. symmetry. revert j Hj. apply (e14_ext m1 m2 m3). intros j Hj. unfold pq,vq. rewrite !Ef by lia. revert j Hj. apply q4; split; reflexivity. }
         rewrite (E t Ht i Hi). eapply Rle_trans; [apply (Bs (pq f) (vq f) (-h0) S t); auto; try lra|lra]. intros j Hj. unfold pq,vq. rewrite !Ef by lia. revert j Hj. apply q4; split; reflexivity. }
     destruct (Pr f (-h0) S ltac:(lra) Sf Bd) as [g [Sg Eg]]. exists g,(Rmin (S+h') (B+1)). pose proof (Rmin_l (S+h') (B+1)). pose proof (Rmin_r (S+h') (B+1)). split. eapply sv_inc; [| |exact Sg]; lra. split. intros i Hi. rewrite Eg by (auto; lra). now apply Ef. split. split; [apply Rmin_glb_lt; lra|lra]. rewrite S_INR. destruct HB as [HB|HB]; [lra|]. unfold Rmin. destruct (Rle_dec (S+h') (B+1)); [right; lra|left; lra]. }
 destruct (INR_grand ((B+1)/h'+1)) as [N HN]. specialize (HN N (le_n N)). destruct (Pk N) as [f [S [Sf [Ef [HS HB]]]]]. assert (BS: B<=S). { destruct HB as [HB|HB]; auto. assert ((B+1)/h'*h' = B+1) by (field; lra). assert (((B+1)/h'+1)*h'<=INR N*h') by (apply Rmult_le_compat_r; lra). lra. }
 exists h0,(pq f),(vq f). split; auto. split. apply (nw_inc (pq f) (vq f) (-h0) S); try lra. apply (sv_nw m1 m2 m3 f (-h0) S x v); auto; lra. intros i Hi. unfold pq,vq. rewrite !Ef by lia. revert i Hi. apply q4; split; reflexivity. Qed.
End Z.
Lemma nw_rev X V A B T : nw X V A B -> nw (fun t => X (T-t)) (fun t i => -V (T-t) i) (T-B) (T-A).
Proof. intros H t Ht. destruct (H (T-t) ltac:(lra)) as [Dx [Dv Ps]]. assert (Dt: is_derive (fun t => T-t) t (-1)) by (auto_derive; auto; ring). split; [|split; auto]; intros i Hi.
 - evar_last. apply (is_derive_comp (fun s => X s i) (fun t => T-t)). now apply Dx. exact Dt. unfold scal; simpl; unfold mult; simpl. eqR. ring.
 - evar_last. apply (is_derive_opp (V:=R_NormedModule)). apply (is_derive_comp (fun s => V s i) (fun t => T-t)). now apply Dv. exact Dt. unfold opp,scal; simpl; unfold mult; simpl. eqR. ring. Qed.
Lemma nw_dec X V A B T : nw X V A B -> nw (fun t => X (t+T)) (fun t => V (t+T)) (A-T) (B-T).
Proof. intros H t Ht. destruct (H (t+T) ltac:(lra)) as [Dx [Dv Ps]]. assert (Dt: is_derive (fun t => t+T) t 1) by (auto_derive; auto; ring). split; [|split; auto]; intros i Hi.
 - evar_last. apply (is_derive_comp (fun s => X s i) (fun t => t+T)). now apply Dx. exact Dt. unfold scal; simpl; unfold mult; simpl. eqR. ring.
 - evar_last. apply (is_derive_comp (fun s => V s i) (fun t => t+T)). now apply Dv. exact Dt. unfold scal; simpl; unfold mult; simpl. eqR. ring. Qed.
Lemma nw_colle X V X' V' A B T e : 0<e -> A<0<B -> A<T<B -> nw X V A (T+e) -> nw X' V' (T-e) B -> (forall i, (i<4)%nat -> X T i = X' T i /\ V T i = V' T i) -> exists X2 V2, nw X2 V2 A B /\ (forall t, t<=T -> forall i, (i<4)%nat -> X2 t i = X t i /\ V2 t i = V t i) /\ forall t, T<t -> forall i, (i<4)%nat -> X2 t i = X' t i /\ V2 t i = V' t i.
Proof. intros e0 AB HT H H' E. destruct (sv_colle 14 p_pl oq_ Oq_ Oqo Pq_ (fun t => e14 (X t) (V t)) (fun t => e14 (X' t) (V' t)) T A B e e0 HT (nw_sv m1 m2 m3 X V A (T+e) H) (nw_sv m1 m2 m3 X' V' (T-e) B H') (e14_ext m1 m2 m3 _ _ _ _ E)) as [k [Sk [K1 K2]]]. exists (pq k),(vq k). assert (R: forall x v i, (i<4)%nat -> e14 x v i = x i /\ e14 x v (4+i)%nat = v i) by (intros x v; apply q4; split; reflexivity). split; [|split].
 - destruct (Rle_dec 0 T) as [L|L]. apply (sv_nw m1 m2 m3 k A B (X 0) (V 0)); auto. apply (H 0). lra. intros i Hi. now rewrite K1. apply (sv_nw m1 m2 m3 k A B (X' 0) (V' 0)); auto. apply (H' 0). lra. intros i Hi. rewrite K2; auto. lra.
 - intros t Ht i Hi. unfold pq,vq. rewrite K1 by auto. now apply R. - intros t Ht i Hi. unfold pq,vq. rewrite K2 by auto. now apply R. Qed.
(* un seul mouvement, pour tous les temps *)
Theorem un_seul x v : (forall e, (e<3)%nat -> 0<ns e x) -> (forall B, 0<B -> exists X V, nw X V (-B) B /\ forall i, (i<4)%nat -> X 0 i = x i /\ V 0 i = v i) -> exists F, (forall B, svq F (-B) B) /\ eqd 14 (F 0) (e14 x v) /\ forall X V A B, nw X V A B -> A<0<B -> (forall i, (i<4)%nat -> X 0 i = x i /\ V 0 i = v i) -> forall t, A<t<B -> forall i, (i<4)%nat -> F t i = X t i /\ F t (4+i)%nat = V t i.
Proof. intros Px Ex. assert (Ex': forall B, 0<B -> exists f, svq f (-B) B /\ eqd 14 (f 0) (e14 x v)). { intros B B0. destruct (Ex B B0) as [X [V [H E]]]. exists (fun t => e14 (X t) (V t)). split. now apply nw_sv. now apply (e14_ext m1 m2 m3). }
 set (phi := fun t i y => exists f, svq f (-(Rabs t+1)) (Rabs t+1) /\ eqd 14 (f 0) (e14 x v) /\ y = f t i). set (F := fun t i => iota (phi t i)). assert (It: forall t, -(Rabs t+1)<t<Rabs t+1 /\ 0<Rabs t+1). { intro t. pose proof (Rle_abs t). pose proof (Rle_abs (-t)) as q. rewrite Rabs_Ropp in q. pose proof (Rabs_pos t). lra. }
 assert (U: forall t i, (i<14)%nat -> forall y y', phi t i y -> phi t i y' -> y = y'). { intros t i Hi y y' [f [Sf [Ef ->]]] [g [Sg [Eg ->]]]. destruct (It t). apply (sv_u 14 p_pl oq_ Oq_ Oqo Pq_ f g _ _ 0 Sf Sg); auto; try lra. intros j Hj. now rewrite Ef,Eg. }
 assert (Q: forall f A B, svq f A B -> A<0<B -> eqd 14 (f 0) (e14 x v) -> forall t, A<t<B -> eqd 14 (F t) (f t)).
 { intros f A B Sf AB Ef t Ht i Hi. destruct (It t) as [I1 I2]. assert (C: phi t i (F t i)). { change (phi t i (iota (phi t i))). apply (iota_correct (V:=R_CompleteNormedModule) (phi t i)). destruct (Ex' (Rabs t+1) I2) as [g [Sg Eg]]. exists (g t i). split. now exists g. intros y Hy. apply (U t i Hi); auto. now exists g. } destruct C as [g [Sg [Eg ->]]].
   set (a := Rmax A (-(Rabs t+1))). set (b := Rmin B (Rabs t+1)). apply (sv_u 14 p_pl oq_ Oq_ Oqo Pq_ g f a b 0). eapply sv_inc; [apply Rmax_r|apply Rmin_r|exact Sg]. eapply sv_inc; [apply Rmax_l|apply Rmin_l|exact Sf]. split; [apply Rmax_lub_lt; lra|apply Rmin_glb_lt; lra]. intros j Hj. now rewrite Ef,Eg. split; [apply Rmax_lub_lt; lra|apply Rmin_glb_lt; lra]. exact Hi. }
 exists F. split; [|split].
 - intro B. destruct (Rle_dec B 0) as [L|L]. intros t Ht. lra. destruct (Ex' B ltac:(lra)) as [f [Sf Ef]]. apply (sv_ext 14 p_pl oq_ Oq_ Oqo Pq_ f); auto. intros t Ht i Hi. symmetry. apply (Q f (-B) B); auto. lra.
 - destruct (Ex' 1 ltac:(lra)) as [f [Sf Ef]]. intros i Hi. rewrite (Q f (-1) 1 Sf ltac:(lra) Ef 0 ltac:(lra) i Hi). now apply Ef.
 - intros X V A B H AB E t Ht i Hi. pose proof (Q _ A B (nw_sv m1 m2 m3 X V A B H) AB (e14_ext m1 m2 m3 _ _ _ _ E) t Ht) as q. rewrite (q i ltac:(lia)),(q (4+i)%nat ltac:(lia)). revert i Hi. apply q4; split; reflexivity. Qed.
End C.
