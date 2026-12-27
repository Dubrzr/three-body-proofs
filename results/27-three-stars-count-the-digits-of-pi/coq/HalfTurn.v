(* Pendant la rencontre, la forme change de moins d'un demi-tour.
   Avec r = sqrt I, V = sqrt (2h), sin psi = r'/V : la vitesse w du point I^(-1/2) x sur la sphere verifie r^2 w^2 = V^2 cos^2 psi+2U, et r psi' = V cos psi+U/(V cos psi). Donc w <= psi', et psi reste entre -PI/2 et PI/2. *)
From Coq Require Import Reals Arith Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Bodies Crossing Meeting. Open Scope R_scope.
Lemma d_asin x : -1<x<1 -> is_derive asin x (/sqrt (1-x^2)).
Proof. intro H. apply is_derive_Reals. replace (/sqrt (1-x^2)) with (derive_pt asin x (derivable_pt_asin x H)). apply derive_pt_eq_1 with (pr:=derivable_pt_asin x H). reflexivity. rewrite derive_pt_asin. unfold Rdiv. rewrite Rmult_1_l. do 3 f_equal. unfold Rsqr. ring. Qed.
Lemma d_acos x : -1<x<1 -> is_derive acos x (-/sqrt (1-x^2)).
Proof. intro H. apply is_derive_Reals. replace (-/sqrt (1-x^2)) with (derive_pt acos x (derivable_pt_acos x H)). apply derive_pt_eq_1 with (pr:=derivable_pt_acos x H). reflexivity. rewrite derive_pt_acos. unfold Rdiv. rewrite <- Ropp_mult_distr_l,Rmult_1_l || idtac. unfold Rsqr. replace (1-x*x) with (1-x^2) by ring. try reflexivity; field; apply Rgt_not_eq,sqrt_lt_R0; nra. Qed.
(* une forme bilineaire positive *)
Section Bil.
Variables (N d:nat) (m:nat->R). Hypothesis Hm : forall i, (i<N)%nat -> 0<m i.
Definition bil (f g:nat->nat->R) := sum N (fun i => m i*sum d (fun j => f i j*g i j)).
Lemma bil_sym f g : bil f g = bil g f. Proof. apply sum_e. intros. f_equal. apply sum_e. intros. ring. Qed.
Lemma bil_l f g c k : bil (fun i j => f i j+c*g i j) k = bil f k+c*bil g k.
Proof. unfold bil. rewrite <- sum_c,<- sum_p. apply sum_e. intros i Hi. replace (m i*sum d (fun j => f i j*k i j)+c*(m i*sum d (fun j => g i j*k i j))) with (m i*(sum d (fun j => f i j*k i j)+c*sum d (fun j => g i j*k i j))) by ring. f_equal. rewrite <- sum_c,<- sum_p. apply sum_e. intros. ring. Qed.
Lemma bil_pos f : 0<=bil f f. Proof. apply sum_pos. intros i Hi. pose proof (Hm i Hi). apply Rmult_le_pos. lra. apply sum_pos. intros. nra. Qed.
Lemma bil_cs f g : bil f g^2<=bil f f*bil g g.
Proof. set (F := bil f f). set (G := bil g g). set (P := bil f g).
 assert (H: forall c, 0<=F+2*c*P+c^2*G). { intro c. pose proof (bil_pos (fun i j => f i j+c*g i j)) as Q. rewrite bil_l,(bil_sym f (fun i j => f i j+c*g i j)),(bil_sym g (fun i j => f i j+c*g i j)),!bil_l,(bil_sym g f) in Q. fold F G P in Q. lra. }
 pose proof (bil_pos f) as F0. pose proof (bil_pos g) as G0. fold F in F0. fold G in G0. destruct (Req_dec G 0) as [E|E].
 - rewrite E in H |- *. assert (P0: P = 0). { destruct (Req_dec P 0) as [Z|Z]; auto. exfalso. specialize (H (-(F+1)/(2*P))). replace (F+2*(-(F+1)/(2*P))*P+(-(F+1)/(2*P))^2*0) with (-1) in H by (field; auto). lra. } rewrite P0. lra.
 - assert (G1: 0<G) by lra. specialize (H (-P/G)). replace (F+2*(-P/G)*P+(-P/G)^2*G) with ((F*G-P^2)/G) in H by (field; auto). assert (0<=F*G-P^2); [|lra]. replace (F*G-P^2) with ((F*G-P^2)/G*G) by (field; auto). apply Rmult_le_pos; lra. Qed.
(* trois vecteurs : les projections sur l'orthogonal de x *)
Lemma gram a x v : 0<bil x x -> (bil a v*bil x x-bil a x*bil x v)^2<=(bil a a*bil x x-bil a x^2)*(bil v v*bil x x-bil x v^2).
Proof. intro X. set (I := bil x x) in *. set (T := bil a x). set (S := bil x v). set (u := fun i j => a i j+-(T/I)*x i j). set (w := fun i j => v i j+-(S/I)*x i j). pose proof (bil_cs u w) as Q.
 assert (E1: bil u w = bil a v-T*S/I). { unfold u. rewrite bil_l. rewrite (bil_sym a w),(bil_sym x w). unfold w. rewrite !bil_l. rewrite (bil_sym v a),(bil_sym v x),(bil_sym x a). fold T S I. field. lra. }
 assert (E2: bil u u = bil a a-T^2/I). { unfold u at 1. rewrite bil_l. rewrite (bil_sym a u),(bil_sym x u). unfold u. rewrite !bil_l. rewrite (bil_sym x a). fold T I. field. lra. }
 assert (E3: bil w w = bil v v-S^2/I). { unfold w at 1. rewrite bil_l. rewrite (bil_sym v w),(bil_sym x w). unfold w. rewrite !bil_l. rewrite (bil_sym v x). fold S I. field. lra. }
 rewrite E1,E2,E3 in Q. assert (I2: 0<I^2) by now apply pow_lt. apply Rmult_le_compat_r with (r:=I^2) in Q; [|lra]. replace ((bil a v-T*S/I)^2*I^2) with ((bil a v*I-T*S)^2) in Q by (field; lra). replace ((bil a a-T^2/I)*(bil v v-S^2/I)*I^2) with ((bil a a*I-T^2)*(bil v v*I-S^2)) in Q by (field; lra). exact Q. Qed.
End Bil.
Section DT.
Variables (N d:nat) (m:nat->R) (q:motion) (h:R).
Hypotheses (HN2 : (2<=N)%nat) (Hm:forall i, (i<N)%nat -> 0<m i) (HN:newton N d m q) (HC:no_collision N d q) (Hh : 0<h) (HE:forall t, kinetic N d m q t-potential N d m q t = h).
Notation x := (pos q). Notation v := (vel q). Notation U := (potential N d m q).
Notation I := (size N d m q). Notation S := (swelling N d m q). Notation V2 := (2*h).
Definition pt t := fun i j => x i t j. Definition vt t := fun i j => v i t j.
Lemma I_bil t : I t = bil N d m (pt t) (pt t). Proof. unfold size,bil,pt. apply sum_e. intros. f_equal. apply sum_e. intros. ring. Qed.
Lemma S_bil t : S t = bil N d m (pt t) (vt t). Proof. reflexivity. Qed.
Lemma W_bil t : bil N d m (vt t) (vt t) = V2+2*U t. Proof. pose proof (HE t) as E. unfold kinetic in E. transitivity (sum N (fun i => m i*sum d (fun j => v i t j^2))). unfold bil,vt. apply sum_e. intros. f_equal. apply sum_e. intros. ring. lra. Qed.
Lemma I0 t : 0<I t.
Proof. rewrite I_bil. pose proof (bil_pos N d m Hm (pt t)) as P. destruct (Req_dec (bil N d m (pt t) (pt t)) 0) as [E|E]; [|lra]. exfalso.
 assert (Z: forall i, (i<N)%nat -> forall j, (j<d)%nat -> x i t j = 0).
 { assert (G: forall n f, (forall k, (k<n)%nat -> 0<=f k) -> sum n f = 0 -> forall k, (k<n)%nat -> f k = 0). { induction n as [|n IH]; intros f F0 F1 k Hk. lia. cbn in F1. pose proof (F0 n ltac:(lia)). assert (0<=sum n f) by (apply sum_pos; intros; apply F0; lia). destruct (Nat.eq_dec k n) as [->|K]. lra. apply (IH f); try lia; try lra. intros; apply F0; lia. }
   intros i Hi j Hj. pose proof (G N _ (fun k Hk => Rmult_le_pos _ _ (Rlt_le _ _ (Hm k Hk)) (sum_pos d (fun j => pt t k j*pt t k j) (fun j _ => ltac:(nra)))) E i Hi) as Q. cbv beta in Q. pose proof (Hm i Hi). apply Rmult_integral in Q. destruct Q as [Q|Q]; [lra|]. pose proof (G d (fun j => pt t i j*pt t i j) (fun j _ => ltac:(cbv beta; nra)) Q j Hj) as R. cbv beta in R. unfold pt in R. nra. }
 pose proof (HC t 0%nat 1%nat ltac:(lia) ltac:(lia) ltac:(lia)) as D. unfold dist in D. rewrite (sum_e d _ (fun _ => 0)) in D. rewrite sum_0,sqrt_0 in D. lra. intros j Hj. rewrite !Z by lia. ring. Qed.
Lemma U0 t : 0<=U t.
Proof. unfold potential. apply sum_pos. intros k Hk. apply sum_pos. intros i Hi. pose proof (Hm k Hk). pose proof (Hm i ltac:(lia)). pose proof (HC t i k ltac:(lia) Hk ltac:(lia)). apply Rlt_le,Rdiv_lt_0_compat; auto. now apply Rmult_lt_0_compat. Qed.
Lemma dI t : is_derive I t (2*S t).
Proof. evar_last. exact (dI1 N d m q HN t). unfold In1,swelling. rewrite <- sum_c. apply sum_e. intros i Hi. transitivity (m i*(2*sum d (fun j => x i t j*v i t j))); [|ring]. f_equal. rewrite <- sum_c. apply sum_e. intros. ring. Qed.
Lemma dS t : is_derive S t (V2+U t).
Proof. assert (HE': forall t, kinetic N d m q t-potential N d m q t = --h) by (intro s; rewrite HE; ring). pose proof (lagrange_jacobi N d m q (-h) HC HE' t) as LJ. pose proof (dI2 N d m q HN t) as D. apply (is_derive_scal _ _ (/2)) in D. rewrite LJ in D. evar_last. eapply is_derive_ext; [|exact D]. 2: { change scal with Rmult || idtac. unfold mult; cbn. field. }
 intro s. unfold mult; cbn. unfold In1,swelling. rewrite <- sum_c. apply sum_e. intros i Hi. transitivity (m i*(/2*sum d (fun j => 2*x i s j*v i s j))). ring. f_equal. rewrite <- sum_c. apply sum_e. intros. field. Qed.
(* une seule rencontre *)
Definition Ec t := S t^2-V2*I t.
Lemma dEc t : is_derive Ec t (2*S t*U t).
Proof. unfold Ec. evar_last. apply (is_derive_minus (fun t => S t^2) (fun t => V2*I t)). apply (is_derive_pow S 2 t _ (dS t)). apply (is_derive_scal I t V2 _ (dI t)). unfold minus,plus,opp; cbn. ring. Qed.
Lemma S_croit s t : s<=t -> S s+V2*(t-s)<=S t.
Proof. intro H. pose proof (accb S (fun t => V2+U t) s t V2 H (fun r _ => dS r)) as A. assert (V2*(t-s)<=S t-S s); [|lra]. apply A. intros r _. pose proof (U0 r). lra. Qed.
Lemma meet_iff t : meeting N d m q h t <-> Ec t<0. Proof. unfold meeting,Ec. split; intro; lra. Qed.
Lemma intervalle s t u : s<=t<=u -> meeting N d m q h s -> meeting N d m q h u -> meeting N d m q h t.
Proof. rewrite !meet_iff. intros H A B. destruct (Rle_or_lt 0 (S t)) as [P|P].
 - assert (0*(u-t)<=Ec u-Ec t); [|lra]. apply (accb Ec (fun r => 2*S r*U r)). lra. intros r _. apply dEc. intros r Hr. pose proof (S_croit t r ltac:(lra)) as C. pose proof (U0 r). assert (0<=V2*(r-t)) by (apply Rmult_le_pos; lra). apply Rmult_le_pos; lra.
 - assert (Ec t-Ec s<=0*(t-s)); [|lra]. apply (Outil26.acc Ec (fun r => 2*S r*U r)). lra. intros r _. apply dEc. intros r Hr. pose proof (S_croit r t ltac:(lra)) as C. pose proof (U0 r). assert (0<=V2*(t-r)) by (apply Rmult_le_pos; lra). assert (0<=-(2*S r)*U r) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma plus_petit : exists t, S t = 0.
Proof. assert (C: Ranalysis1.continuity S) by (intro t; apply continuity_pt_filterlim,(cont_d S t _ (dS t))). set (a := -Rabs (S 0)/V2). set (b := Rabs (S 0)/V2). pose proof (Rabs_pos (S 0)) as p. assert (b0: 0<=b) by (unfold b; apply Rmult_le_pos; [auto|apply Rlt_le,Rinv_0_lt_compat; lra]). assert (ab: a = -b) by (unfold a,b; field; lra). assert (Vb: V2*b = Rabs (S 0)) by (unfold b; field; lra).
 pose proof (S_croit a 0 ltac:(lra)) as A. pose proof (S_croit 0 b b0) as B. rewrite ab in *. replace (V2*(0--b)) with (Rabs (S 0)) in A by lra. replace (V2*(b-0)) with (Rabs (S 0)) in B by lra. pose proof (Rle_abs (S 0)). pose proof (Rle_abs (-S 0)). rewrite Rabs_Ropp in *.
 destruct (IVT_gen S (-b) b 0 C) as [t [_ E]]. { unfold Rmin,Rmax. destruct (Rle_dec (S (-b)) (S b)); lra. } now exists t. Qed.
Lemma non_vide : exists t, meeting N d m q h t.
Proof. destruct plus_petit as [t E]. exists t. unfold meeting. rewrite E. pose proof (I0 t). assert (0<V2*I t) by (apply Rmult_lt_0_compat; lra). lra. Qed.
(* la rencontre commence et finit : U sqrt I est borne inferieurement, donc E = S^2-V^2 I finit par etre positif *)
Lemma sum_un n f i : (forall j, (j<n)%nat -> 0<=f j) -> (i<n)%nat -> f i<=sum n f.
Proof. induction n as [|n IH]; intros F Hi. lia. cbn [sum]. pose proof (F n ltac:(lia)). assert (0<=sum n f) by (apply sum_pos; intros; apply F; lia). destruct (Nat.eq_dec i n) as [->|K]. lra. assert (f i<=sum n f) by (apply IH; try lia; intros; apply F; lia). lra. Qed.
Lemma U_bas : exists c, 0<c /\ forall t, c<=U t*sqrt (I t).
Proof. pose proof (Hm 0%nat ltac:(lia)) as a0. pose proof (Hm 1%nat ltac:(lia)) as a1. set (K := 2*(/m 0%nat+/m 1%nat)). assert (i0: 0</m 0%nat) by now apply Rinv_0_lt_compat. assert (i1: 0</m 1%nat) by now apply Rinv_0_lt_compat. assert (K0: 0<K) by (unfold K; lra). assert (sK: 0<sqrt K) by now apply sqrt_lt_R0. assert (mm: 0<m 0%nat*m 1%nat) by now apply Rmult_lt_0_compat.
 exists (m 0%nat*m 1%nat/sqrt K). split. now apply Rdiv_lt_0_compat. intro t. pose proof (HC t 0%nat 1%nat ltac:(lia) ltac:(lia) ltac:(lia)) as D0. set (r := dist d (x 0%nat t) (x 1%nat t)) in *. pose proof (I0 t) as It. assert (sI: 0<sqrt (I t)) by now apply sqrt_lt_R0.
 assert (Pi: forall i, (i<N)%nat -> sum d (fun j => x i t j^2)<=/m i*I t). { intros i Hi. pose proof (Hm i Hi) as mi. assert (Q: m i*sum d (fun j => x i t j^2)<=I t). { apply (sum_un N (fun i => m i*sum d (fun j => x i t j^2)) i); auto. intros j Hj. pose proof (Hm j Hj). apply Rmult_le_pos. lra. apply sum_pos. intros. apply pow2_ge_0. } apply Rmult_le_reg_l with (m i); auto. rewrite <- Rmult_assoc,Rinv_r,Rmult_1_l by lra. exact Q. }
 assert (R2: r*r<=K*I t). { unfold r. rewrite dist2. apply Rle_trans with (sum d (fun j => 2*x 0%nat t j^2+2*x 1%nat t j^2)). apply sum_le. intros j _. pose proof (pow2_ge_0 (x 0%nat t j+x 1%nat t j)). lra. rewrite sum_p,!sum_c. pose proof (Pi 0%nat ltac:(lia)). pose proof (Pi 1%nat ltac:(lia)). unfold K. lra. }
 assert (R1: r<=sqrt K*sqrt (I t)). { rewrite <- sqrt_mult by lra. rewrite <- (sqrt_square r) by lra. now apply sqrt_le_1_alt. }
 assert (U1: m 0%nat*m 1%nat/r<=U t). { unfold potential. set (F := fun k => sum k (fun i => m i*m k/dist d (x i t) (x k t))). assert (Fp: forall k, (k<N)%nat -> 0<=F k). { intros k Hk. apply sum_pos. intros i Hi. pose proof (Hm k Hk). pose proof (Hm i ltac:(lia)). pose proof (HC t i k ltac:(lia) Hk ltac:(lia)). apply Rlt_le,Rdiv_lt_0_compat; auto. now apply Rmult_lt_0_compat. } pose proof (sum_un N F 1 Fp ltac:(lia)) as Q. unfold F at 1 in Q. cbn [sum] in Q. fold r in Q. lra. }
 apply Rle_trans with (m 0%nat*m 1%nat/r*sqrt (I t)). 2: { apply Rmult_le_compat_r; lra. } apply Rmult_le_reg_r with (r*sqrt K). now apply Rmult_lt_0_compat. replace (m 0%nat*m 1%nat/sqrt K*(r*sqrt K)) with (m 0%nat*m 1%nat*r) by (field; lra). replace (m 0%nat*m 1%nat/r*sqrt (I t)*(r*sqrt K)) with (m 0%nat*m 1%nat*(sqrt K*sqrt (I t))) by (field; lra). apply Rmult_le_compat_l; lra. Qed.
Section Bouts.
Variables (c t0:R). Hypotheses (c0 : 0<c) (Hc : forall t, c<=U t*sqrt (I t)) (St : S t0 = 0).
Lemma U_pos t : 0<U t. Proof. pose proof (Hc t) as H. pose proof (I0 t) as i. assert (0<sqrt (I t)) by now apply sqrt_lt_R0. apply Rnot_le_lt. intro L. assert (U t*sqrt (I t)<=0*sqrt (I t)) by (apply Rmult_le_compat_r; lra). lra. Qed.
Lemma S_sg t : (t0<=t -> V2*(t-t0)<=S t) /\ (t<=t0 -> S t<=V2*(t-t0)).
Proof. split; intro H. pose proof (S_croit t0 t H). lra. pose proof (S_croit t t0 H). lra. Qed.
(* une fonction qui decroit avant t0 et croit apres *)
Lemma creux (f f':R->R) : (forall t, is_derive f t (f' t)) -> (forall t, (t0<=t -> 0<=f' t) /\ (t<=t0 -> f' t<=0)) -> forall t, f t0<=f t.
Proof. intros F H t. destruct (Rle_or_lt t0 t) as [L|L]. assert (0*(t-t0)<=f t-f t0); [|lra]. apply (accb f f'); auto. intros s Hs. apply H. lra. assert (f t0-f t<=0*(t0-t)); [|lra]. apply (Outil26.acc f f'); auto. lra. intros s Hs. apply H. lra. Qed.
Lemma I_par t : I t0+V2*(t-t0)^2<=I t.
Proof. assert (Q: I t0-V2*(t0-t0)^2<=I t-V2*(t-t0)^2); [|lra]. apply (creux (fun t => I t-V2*(t-t0)^2) (fun t => 2*S t-2*V2*(t-t0))).
 - intro s. apply (is_derive_minus I (fun t => V2*(t-t0)^2)). apply dI. auto_derive; auto. ring. - intro s. destruct (S_sg s) as [A B]. split; intro H; [specialize (A H)|specialize (B H)]; lra. Qed.
Lemma E_par t : Ec t0+2*c*(sqrt (I t)-sqrt (I t0))<=Ec t.
Proof. assert (Q: Ec t0-2*c*sqrt (I t0)<=Ec t-2*c*sqrt (I t)); [|lra]. apply (creux (fun t => Ec t-2*c*sqrt (I t)) (fun t => 2*S t*U t-2*c*(S t/sqrt (I t)))).
 - intro s. pose proof (I0 s) as i. assert (s0: 0<sqrt (I s)) by now apply sqrt_lt_R0. apply (is_derive_minus Ec (fun t => 2*c*sqrt (I t))). apply dEc. apply (is_derive_scal (fun t => sqrt (I t)) s (2*c)). evar_last. apply (is_derive_sqrt I s _ (dI s) i). field. lra.
 - intro s. pose proof (I0 s) as i. assert (s0: 0<sqrt (I s)) by now apply sqrt_lt_R0. assert (E: 2*S s*U s-2*c*(S s/sqrt (I s)) = 2*S s*((U s*sqrt (I s)-c)/sqrt (I s))) by (field; lra). rewrite E. assert (P: 0<=(U s*sqrt (I s)-c)/sqrt (I s)) by (apply Rmult_le_pos; [pose proof (Hc s); lra|apply Rlt_le; now apply Rinv_0_lt_compat]).
   destruct (S_sg s) as [A B]. split; intro H. specialize (A H). assert (0<=V2*(s-t0)) by (apply Rmult_le_pos; lra). apply Rmult_le_pos; lra. specialize (B H). assert (0<=V2*(t0-s)) by (apply Rmult_le_pos; lra). assert (0<=-(2*S s)*((U s*sqrt (I s)-c)/sqrt (I s))) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma loin : exists T, 0<T /\ forall t, T<=Rabs (t-t0) -> 0<Ec t.
Proof. pose proof (I0 t0) as i. set (V := sqrt V2). assert (v0: 0<V) by (apply sqrt_lt_R0; lra). assert (vv: V*V = V2) by (apply sqrt_sqrt; lra). set (A0_ := Rabs (Ec t0)+2*c*sqrt (I t0)+1). assert (a0: 0<A0_) by (unfold A0_; pose proof (Rabs_pos (Ec t0)); pose proof (sqrt_pos (I t0)); assert (0<=2*c*sqrt (I t0)) by (apply Rmult_le_pos; lra); lra). assert (cv: 0<2*c*V) by (apply Rmult_lt_0_compat; lra).
 exists (A0_/(2*c*V)). split. now apply Rdiv_lt_0_compat. intros t Ht. pose proof (E_par t) as E. assert (Q: V*Rabs (t-t0)<=sqrt (I t)). { pose proof (I_par t) as J. pose proof (Rabs_pos (t-t0)). rewrite <- (sqrt_square (V*Rabs (t-t0))) by (apply Rmult_le_pos; lra). apply sqrt_le_1_alt. replace (V*Rabs (t-t0)*(V*Rabs (t-t0))) with ((V*V)*(Rabs (t-t0))^2) by ring. rewrite vv,pow2_abs. lra. }
 assert (Q2: A0_<=2*c*sqrt (I t)). { apply Rle_trans with (2*c*V*(A0_/(2*c*V))). right. field. lra. replace (2*c*sqrt (I t)) with (2*c*(sqrt (I t))) by ring. rewrite Rmult_assoc with (r2:=V). apply Rmult_le_compat_l. lra. eapply Rle_trans; [|exact Q]. apply Rmult_le_compat_l; lra. } pose proof (Rle_abs (-Ec t0)) as Z. rewrite Rabs_Ropp in Z. unfold A0_ in Q2. lra. Qed.
Lemma E_t0 : Ec t0<0. Proof. unfold Ec. rewrite St. pose proof (I0 t0). assert (0<V2*I t0) by (apply Rmult_lt_0_compat; lra). lra. Qed.
Lemma E_strict s t : (t0<=s<t \/ t<s<=t0) -> Ec s<Ec t.
Proof. intros [H|H].
 - destruct (tac Ec (fun r => 2*S r*U r) s t ltac:(lra) (fun r _ => dEc r)) as [z [Hz E]]. destruct (Req_dec s z) as [Es|Es]. 2: { assert (0<2*S z*U z*(t-s)). { apply Rmult_lt_0_compat; [|lra]. apply Rmult_lt_0_compat; [|apply U_pos]. destruct (S_sg z) as [A _]. specialize (A ltac:(lra)). assert (0<V2*(z-t0)) by (apply Rmult_lt_0_compat; lra). lra. } lra. }
   (* z = s : on coupe au milieu *) set (w := (s+t)/2). destruct (tac Ec (fun r => 2*S r*U r) w t ltac:(unfold w; lra) (fun r _ => dEc r)) as [y [Hy F]]. assert (0<2*S y*U y*(t-w)). { apply Rmult_lt_0_compat; [|unfold w; lra]. apply Rmult_lt_0_compat; [|apply U_pos]. destruct (S_sg y) as [A _]. unfold w in Hy. specialize (A ltac:(lra)). assert (0<V2*(y-t0)) by (apply Rmult_lt_0_compat; lra). lra. }
   assert (0*(w-s)<=Ec w-Ec s). { apply (accb Ec (fun r => 2*S r*U r)). unfold w; lra. intros r _. apply dEc. intros r Hr. destruct (S_sg r) as [A _]. specialize (A ltac:(lra)). assert (0<=V2*(r-t0)) by (apply Rmult_le_pos; lra). pose proof (U_pos r). apply Rmult_le_pos; lra. } lra.
 - set (w := (s+t)/2). destruct (tac Ec (fun r => 2*S r*U r) t w ltac:(unfold w; lra) (fun r _ => dEc r)) as [y [Hy F]]. assert (0< -(2*S y)*U y*(w-t)). { apply Rmult_lt_0_compat; [|unfold w; lra]. apply Rmult_lt_0_compat; [|apply U_pos]. destruct (S_sg y) as [_ B]. unfold w in Hy. specialize (B ltac:(lra)). assert (0<V2*(t0-y)) by (apply Rmult_lt_0_compat; lra). lra. }
   assert (Ec s-Ec w<=0*(s-w)). { apply (Outil26.acc Ec (fun r => 2*S r*U r)). unfold w; lra. intros r _. apply dEc. intros r Hr. destruct (S_sg r) as [_ B]. unfold w in Hr. specialize (B ltac:(lra)). assert (0<=V2*(t0-r)) by (apply Rmult_le_pos; lra). pose proof (U_pos r). assert (0<=-(2*S r)*U r) by (apply Rmult_le_pos; lra). lra. } lra. Qed.
Lemma cE : Ranalysis1.continuity Ec. Proof. intro t. apply continuity_pt_filterlim,(cont_d Ec t _ (dEc t)). Qed.
Theorem bouts : exists b e, b<e /\ forall t, meeting N d m q h t <-> b<t<e.
Proof. destruct loin as [T [T0 HT]]. pose proof E_t0 as e0.
 assert (Ex: forall T', Rabs (T'-t0) = T -> exists z, Rmin t0 T'<=z<=Rmax t0 T' /\ Ec z = 0). { intros T' HT'. pose proof (HT T' ltac:(lra)) as P. destruct (IVT_gen Ec t0 T' 0 cE) as [z [Hz E]]. rewrite Rmin_left,Rmax_right by lra. lra. now exists z. }
 destruct (Ex (t0+T)) as [e [He Ee]]. replace (t0+T-t0) with T by ring. apply Rabs_right. lra. destruct (Ex (t0-T)) as [b [Hb Eb]]. replace (t0-T-t0) with (-T) by ring. rewrite Rabs_Ropp. apply Rabs_right. lra.
 rewrite Rmin_left,Rmax_right in He by lra. rewrite Rmin_right,Rmax_left in Hb by lra. assert (e1: t0<e) by (destruct (Req_dec t0 e) as [<-|K]; lra). assert (b1: b<t0) by (destruct (Req_dec t0 b) as [<-|K]; lra). exists b,e. split. lra. intro t. rewrite meet_iff. split; intro H.
 - split; apply Rnot_le_lt; intro L. destruct L as [L| ->]; [|lra]. pose proof (E_strict b t ltac:(right; lra)). lra. destruct L as [L| <-]; [|lra]. pose proof (E_strict e t ltac:(left; lra)). lra.
 - destruct (Rle_or_lt t0 t) as [L|L]. pose proof (E_strict t e ltac:(left; lra)). lra. pose proof (E_strict t b ltac:(right; lra)). lra. Qed.
End Bouts.
(* l'angle psi *)
Definition G t := sqrt (V2*I t). Definition psi t := asin (S t/G t).
Lemma G0 t : 0<G t /\ G t*G t = V2*I t. Proof. pose proof (I0 t). assert (0<V2*I t) by (apply Rmult_lt_0_compat; lra). split. now apply sqrt_lt_R0. apply sqrt_sqrt. lra. Qed.
Lemma x_b t : meeting N d m q h t -> -1<S t/G t<1.
Proof. intro M. destruct (G0 t) as [g0 gg]. unfold meeting in M. assert (Q: Rabs (S t)<G t). { apply Rnot_le_lt. intro L. assert (G t*G t<=Rabs (S t)*Rabs (S t)) by (apply Rmult_le_compat; lra). rewrite <- Rabs_mult,Rabs_right in H by nra. nra. } apply Rabs_lt_between in Q. split; apply Rmult_lt_reg_r with (G t); auto; replace (S t/G t*G t) with (S t) by (field; lra); lra. Qed.
Definition D t := sqrt (V2*I t-S t^2).
Lemma D0 t : meeting N d m q h t -> 0<D t /\ D t*D t = V2*I t-S t^2. Proof. unfold meeting. intro M. split. apply sqrt_lt_R0. lra. apply sqrt_sqrt. lra. Qed.
Lemma dG t : is_derive G t (V2*S t/G t).
Proof. destruct (G0 t) as [g0 gg]. evar_last. apply (is_derive_sqrt (fun t => V2*I t) t (V2*(2*S t))). apply (is_derive_scal I t V2 _ (dI t)). rewrite <- gg. now apply Rmult_lt_0_compat. fold (G t). field. lra. Qed.
Lemma dpsi t : meeting N d m q h t -> is_derive psi t ((D t*D t+U t*I t)/(I t*D t)).
Proof. intro M. pose proof (x_b t M) as X. destruct (G0 t) as [g0 gg]. destruct (D0 t M) as [d0 dd]. pose proof (I0 t) as i0.
 assert (Q: is_derive (fun t => S t/G t) t (((V2+U t)*G t-S t*(V2*S t/G t))/G t^2)). { evar_last. apply (is_derive_div S G t _ _ (dS t) (dG t)). lra. cbn. field. lra. }
 evar_last. apply (is_derive_comp asin (fun t => S t/G t) t _ _ (d_asin _ X) Q). assert (E: sqrt (1-(S t/G t)^2) = D t/G t). { replace (1-(S t/G t)^2) with ((D t/G t)^2). apply sqrt_pow2. apply Rlt_le,Rdiv_lt_0_compat; auto. replace ((D t/G t)^2) with ((D t*D t)/(G t*G t)) by (field; lra). replace (1-(S t/G t)^2) with ((G t*G t-S t^2)/(G t*G t)) by (field; lra). rewrite dd,gg. reflexivity. }
 rewrite E. unfold scal; cbn; unfold mult; cbn. rewrite dd. transitivity (((V2+U t)*(G t*G t)-V2*S t^2)/((G t*G t)*D t)). field. split; lra. rewrite gg. field. split; lra. Qed.
(* le cosinus de l'angle entre la forme a l'instant a et la forme a l'instant t *)
Section Un.
Variable a : R.
Notation T := (together N d m q a). Definition Tp t := bil N d m (pt a) (vt t).
Lemma T_bil t : T t = bil N d m (pt a) (pt t). Proof. reflexivity. Qed.
Lemma dT t : is_derive T t (Tp t).
Proof. unfold together,Tp,bil. apply (der_sum N (fun i t => m i*sum d (fun j => x i a j*x i t j)) (fun i t => m i*sum d (fun j => pt a i j*vt t i j))). intros i Hi. apply (is_derive_scal (fun t => sum d (fun j => x i a j*x i t j)) t (m i)). apply (der_sum d (fun j t => x i a j*x i t j) (fun j t => pt a i j*vt t i j)). intros j Hj. apply (is_derive_scal (fun t => x i t j) t (x i a j)). now destruct (HN t i j Hi Hj). Qed.
Definition A t := sqrt (I a)*sqrt (I t).
Lemma A0 t : 0<A t /\ A t*A t = I a*I t.
Proof. pose proof (I0 a) as i1. pose proof (I0 t) as i2. assert (s1: 0<sqrt (I a)) by now apply sqrt_lt_R0. assert (s2: 0<sqrt (I t)) by now apply sqrt_lt_R0. split. now apply Rmult_lt_0_compat. unfold A. replace (sqrt (I a)*sqrt (I t)*(sqrt (I a)*sqrt (I t))) with ((sqrt (I a)*sqrt (I a))*(sqrt (I t)*sqrt (I t))) by ring. rewrite !sqrt_sqrt by lra. reflexivity. Qed.
Lemma dA t : is_derive A t (A t*S t/I t).
Proof. pose proof (I0 t) as i2. assert (s2: 0<sqrt (I t)) by now apply sqrt_lt_R0. unfold A. evar_last. apply (is_derive_scal (fun t => sqrt (I t)) t (sqrt (I a))). apply (is_derive_sqrt I t _ (dI t) i2). assert (E: I t = sqrt (I t)*sqrt (I t)) by (rewrite sqrt_sqrt; lra). transitivity (sqrt (I a)*(S t/sqrt (I t))). field. lra. transitivity (sqrt (I a)*sqrt (I t)*S t/(sqrt (I t)*sqrt (I t))). field. lra. now rewrite <- E. Qed.
Lemma c_b t : T t^2<=A t*A t. Proof. destruct (A0 t) as [_ E]. rewrite E,T_bil,!I_bil. apply bil_cs. auto. Qed.
Lemma theta_ la t : 0<la<1 -> meeting N d m q h t -> exists l, is_derive (fun t => acos (la*(T t/A t))) t l /\ Rabs l<=(D t*D t+U t*I t)/(I t*D t).
Proof. intros Hla M. destruct (A0 t) as [a0 aa]. destruct (D0 t M) as [d0 dd]. pose proof (I0 t) as i0. pose proof (U0 t) as u0. pose proof (c_b t) as cb.
 set (c := T t/A t). assert (Ec_: c*A t = T t) by (unfold c; field; lra). assert (c2: c^2<=1). { apply Rmult_le_reg_r with (A t*A t). now apply Rmult_lt_0_compat. replace (c^2*(A t*A t)) with ((c*A t)^2) by ring. rewrite Ec_. lra. }
 assert (la2: la^2<1) by nra. assert (lc: (la*c)^2<1). { replace ((la*c)^2) with (la^2*c^2) by ring. assert (la^2*c^2<=la^2*1) by (apply Rmult_le_compat_l; nra). lra. } assert (B: -1<la*c<1) by nra.
 set (s := sqrt (1-(la*c)^2)). assert (s0: 0<s) by (apply sqrt_lt_R0; lra). assert (ss: s*s = 1-(la*c)^2) by (apply sqrt_sqrt; lra).
 set (X := Tp t*I t-T t*S t). exists (-/s*(la*(X/(A t*I t)))). split.
 - evar_last. apply (is_derive_comp acos (fun t => la*(T t/A t)) t). apply d_acos. exact B. apply (is_derive_scal (fun t => T t/A t) t la). apply (is_derive_div T A t _ _ (dT t) (dA t)). lra. fold c. fold s. unfold scal; cbn; unfold mult; cbn. unfold X. field. repeat split; lra.
 - pose proof (gram N d m Hm (pt a) (pt t) (vt t) ltac:(rewrite <- I_bil; auto)) as Q. rewrite <- !I_bil,<- S_bil,W_bil in Q. change (bil N d m (pt a) (vt t)) with (Tp t) in Q. change (bil N d m (pt a) (pt t)) with (T t) in Q. fold X in Q.
   set (P := D t*D t+U t*I t). assert (ui: 0<=U t*I t) by (apply Rmult_le_pos; lra). assert (dp: 0<D t*D t) by now apply Rmult_lt_0_compat. assert (P0: 0<P) by (unfold P; lra).
   assert (Y: (V2+2*U t)*I t-S t^2 = D t*D t+2*(U t*I t)) by (rewrite dd; ring). rewrite Y,<- aa in Q.
   (* (la |X| D)^2 <= (P A s)^2 *)
   assert (K: (la*Rabs X*D t)^2<=(P*A t*s)^2).
   { replace ((la*Rabs X*D t)^2) with (la^2*(Rabs X)^2*(D t*D t)) by ring. rewrite pow2_abs. replace ((P*A t*s)^2) with (P^2*((A t*A t)*(s*s))) by ring. rewrite ss.
     assert (K1: la^2*X^2*(D t*D t)<=la^2*((A t*A t-T t^2)*(D t*D t+2*(U t*I t)))*(D t*D t)). { apply Rmult_le_compat_r. lra. apply Rmult_le_compat_l. nra. exact Q. }
     assert (K2: (D t*D t+2*(U t*I t))*(D t*D t)<=P^2) by (unfold P; pose proof (pow2_ge_0 (U t*I t)); nra).
     assert (K3: la^2*(A t*A t-T t^2)<=A t*A t*(1-(la*c)^2)). { replace (A t*A t*(1-(la*c)^2)) with (A t*A t-la^2*(c*A t)^2) by ring. rewrite Ec_. assert (la^2*(A t*A t)<=1*(A t*A t)) by (apply Rmult_le_compat_r; nra). lra. }
     eapply Rle_trans. exact K1. replace (la^2*((A t*A t-T t^2)*(D t*D t+2*(U t*I t)))*(D t*D t)) with ((la^2*(A t*A t-T t^2))*((D t*D t+2*(U t*I t))*(D t*D t))) by ring. rewrite Rmult_comm. apply Rmult_le_compat; auto. apply Rmult_le_pos; lra. apply Rmult_le_pos; [nra|lra]. }
   assert (K': la*Rabs X*D t<=P*A t*s). { apply Rnot_lt_le. intro L. assert (0<=P*A t*s) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). assert ((P*A t*s)^2<(la*Rabs X*D t)^2) by (simpl; rewrite !Rmult_1_r; apply Rmult_le_0_lt_compat; auto). lra. }
   assert (E: Rabs (-/s*(la*(X/(A t*I t)))) = la*Rabs X/(s*(A t*I t))). { assert (p1: 0<A t*I t) by now apply Rmult_lt_0_compat. replace (-/s*(la*(X/(A t*I t)))) with (-(la*X/(s*(A t*I t)))) by (field; repeat split; lra). rewrite Rabs_Ropp. unfold Rdiv. rewrite !Rabs_mult,(Rabs_right la) by lra. rewrite (Rabs_right (/(s*(A t*I t)))). auto. apply Rle_ge,Rlt_le,Rinv_0_lt_compat. now apply Rmult_lt_0_compat. }
   rewrite E. fold P. assert (p1: 0<A t*I t) by now apply Rmult_lt_0_compat. assert (p2: 0<s*(A t*I t)) by now apply Rmult_lt_0_compat. apply Rmult_le_reg_r with (s*(A t*I t)*D t). now apply Rmult_lt_0_compat. replace (la*Rabs X/(s*(A t*I t))*(s*(A t*I t)*D t)) with (la*Rabs X*D t) by (field; repeat split; lra). replace (P/(I t*D t)*(s*(A t*I t)*D t)) with (P*A t*s) by (field; repeat split; lra). exact K'. Qed.
End Un.
Lemma psi_b t : meeting N d m q h t -> -(PI/2)<psi t<PI/2. Proof. intro M. apply asin_bound_lt. now apply x_b. Qed.
Lemma psi_m s t : s<=t -> meeting N d m q h s -> meeting N d m q h t -> psi s<=psi t.
Proof. intros H Ms Mt. assert (0*(t-s)<=psi t-psi s); [|lra]. apply (accb psi (fun r => (D r*D r+U r*I r)/(I r*D r))); auto. intros r Hr. apply dpsi. now apply (intervalle s r t). intros r Hr. pose proof (intervalle s r t Hr Ms Mt) as M. destruct (D0 r M) as [d0 _]. pose proof (I0 r). pose proof (U0 r). apply Rmult_le_pos. assert (0<D r*D r) by now apply Rmult_lt_0_compat. assert (0<=U r*I r) by (apply Rmult_le_pos; lra). lra. apply Rlt_le,Rinv_0_lt_compat. now apply Rmult_lt_0_compat. Qed.
Theorem arc s t : s<=t -> meeting N d m q h s -> meeting N d m q h t -> angle N d m q s t<=psi t-psi s.
Proof. intros H Ms Mt. pose proof PI_RGT_0 as pi0. pose proof (psi_b s Ms) as b1. pose proof (psi_b t Mt) as b2. pose proof (psi_m s t H Ms Mt) as mo. set (de := psi t-psi s). assert (d0: 0<=de<PI) by (unfold de; lra).
 set (c := together N d m q s t/A s t). change (angle N d m q s t) with (acos c). pose proof (c_b s t) as cb. destruct (A0 s t) as [a0 aa]. assert (Ec_: c*A s t = together N d m q s t) by (unfold c; field; lra). assert (c2: c^2<=1). { apply Rmult_le_reg_r with (A s t*A s t). now apply Rmult_lt_0_compat. replace (c^2*(A s t*A s t)) with ((c*A s t)^2) by ring. rewrite Ec_. lra. } assert (cB: -1<=c<=1) by nra.
 (* pour tout petit e, cos (de+e) <= cos e * c *)
 assert (K: forall e, 0<e -> e<PI/2 -> de+e<=PI -> cos (de+e)<=cos e*c).
 { intros e e0 e1 e2. assert (ce: 0<cos e<1). { split. apply cos_gt_0; lra. rewrite <- cos_0. apply cos_decreasing_1; lra. }
   set (f := fun r => acos (cos e*(together N d m q s r/A s r))). assert (L: Rabs (f t-f s)<=psi t-psi s).
   { set (f' := fun r => Derive f r). apply (accg f f' psi (fun r => (D r*D r+U r*I r)/(I r*D r)) s t H).
     - intros r Hr. pose proof (intervalle s r t Hr Ms Mt) as M. destruct (theta_ s (cos e) r ce M) as [l [L1 _]]. unfold f'. apply Derive_correct. now exists l.
     - intros r Hr. apply dpsi. now apply (intervalle s r t). - intros r Hr. pose proof (intervalle s r t Hr Ms Mt) as M. destruct (theta_ s (cos e) r ce M) as [l [L1 L2]]. unfold f'. replace (Derive f r) with l. exact L2. symmetry. now apply is_derive_unique. }
   assert (Fs: f s = e). { unfold f. destruct (A0 s s) as [p1 p2]. assert (E: together N d m q s s = A s s). { assert (Z: together N d m q s s = I s) by (rewrite I_bil; reflexivity). rewrite Z. pose proof (I0 s). nra. } rewrite E. replace (A s s/A s s) with 1 by (field; lra). rewrite Rmult_1_r. apply acos_cos. lra. }
   rewrite Fs in L. fold de in L. apply Rabs_le_between in L. unfold f in L. fold c in L. assert (cc: -1<=cos e*c<=1) by nra. rewrite <- (cos_acos (cos e*c) cc). pose proof (acos_bound (cos e*c)) as ab. destruct (Req_dec (acos (cos e*c)) (de+e)) as [E|E]. rewrite E. lra. apply Rlt_le. apply cos_decreasing_1; lra. }
 assert (F: cos de<=c). { apply Rnot_lt_le. intro G0_. set (g := fun e => cos (de+e)-cos e*c). assert (Cg: continuous g 0). { apply (cont_d g 0 (-sin (de+0)+sin 0*c)). unfold g. auto_derive; auto. ring. }
   assert (g0: g 0 = cos de-c) by (unfold g; rewrite Rplus_0_r,cos_0; ring). destruct (proj1 (filterlim_locally g (g 0)) Cg (mkposreal (g 0) ltac:(rewrite g0; lra))) as [r Hr]. pose proof (cond_pos r) as r0. set (e := Rmin (r/2) (Rmin (PI/4) (PI-de))). assert (He: 0<e /\ e<=r/2 /\ e<=PI/4 /\ e<=PI-de). { unfold e. pose proof (Rmin_l (r/2) (Rmin (PI/4) (PI-de))). pose proof (Rmin_r (r/2) (Rmin (PI/4) (PI-de))). pose proof (Rmin_l (PI/4) (PI-de)). pose proof (Rmin_r (PI/4) (PI-de)). split. repeat apply Rmin_glb_lt; lra. lra. } destruct He as [h1 [h2 [h3 h4]]].
   specialize (K e h1 ltac:(lra) ltac:(lra)). assert (Bl: ball 0 r e) by (change (Rabs (e-0)<r); rewrite Rminus_0_r,Rabs_right; lra). specialize (Hr e Bl). change (Rabs (g e-g 0)<g 0) in Hr. apply Rabs_lt_between in Hr. unfold g in Hr at 1 2. unfold g in Hr. lra. }
 apply Rnot_lt_le. intro L. pose proof (acos_bound c) as ab. assert (cos (acos c)<cos de) by (apply cos_decreasing_1; lra). rewrite cos_acos in H0 by auto. lra. Qed.
Theorem total n (t:nat->R) : (forall k, (k<n)%nat -> t k<=t (Datatypes.S k)) -> (forall k, (k<=n)%nat -> meeting N d m q h (t k)) -> sum n (fun k => angle N d m q (t k) (t (Datatypes.S k)))<=psi (t n)-psi (t 0%nat).
Proof. induction n as [|n IH]; intros H M. cbn. lra. cbn [sum]. pose proof (IH ltac:(intros; apply H; lia) ltac:(intros; apply M; lia)) as Q. pose proof (arc (t n) (t (Datatypes.S n)) (H n ltac:(lia)) (M n ltac:(lia)) (M (Datatypes.S n) ltac:(lia))). lra. Qed.
End DT.
Theorem half_turn : half_turn_statement.
Proof. intros N d m q h HN2 Hm HN HC Hh HE. split.
 - destruct (U_bas N d m q HN2 Hm HC) as [c [c0 Hc]]. destruct (plus_petit N d m q h HN2 Hm HN HC Hh HE) as [t0 St]. now apply (bouts N d m q h HN2 Hm HN HC Hh HE c t0).
 - intros n t H M. pose proof (total N d m q h HN2 Hm HN HC Hh HE n t H M) as T. pose proof (psi_b N d m q h HN2 Hm HC Hh _ (M 0%nat ltac:(lia))). pose proof (psi_b N d m q h HN2 Hm HC Hh _ (M n (le_n n))). lra. Qed.
