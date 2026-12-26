(* Le programme de calcul, pour une algebre d'encadrements quelconque, et sa justesse. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2. Import ListNotations. Open Scope R_scope.
Fixpoint sp (l l':list R) := match l,l' with x::l,y::l' => x*y+sp l l' | _,_ => 0 end.
Lemma rev_map_seq (g:nat->R) n : rev (map g (seq 0 (S n))) = map (fun k => g (n-k)%nat) (seq 0 (S n)).
Proof. induction n as [|n IH]. reflexivity. transitivity (g (S n)::rev (map g (seq 0 (S n)))). rewrite seq_S,map_app,rev_app_distr. reflexivity.
 rewrite IH. change (seq 0 (S (S n))) with (0%nat::seq 1 (S n)). rewrite map_cons,<- (seq_shift (S n) 0),map_map. reflexivity. Qed.
Lemma sp_map a b n : sp (map a (seq 0 (S n))) (map b (seq 0 (S n))) = sum_f_R0 (fun k => a k*b k) n.
Proof. assert (G: forall n m, sp (map a (seq m n)) (map b (seq m n)) = sp (map (fun k => a (m+k)%nat) (seq 0 n)) (map (fun k => b (m+k)%nat) (seq 0 n))). { intros k m. rewrite <- (map_map (fun k => (m+k)%nat) a),<- (map_map (fun k => (m+k)%nat) b). replace (map (fun k => (m+k)%nat) (seq 0 k)) with (seq m k). reflexivity. clear. revert m. induction k as [|k IH]; intro m. reflexivity. cbn [seq map]. rewrite Nat.add_0_r. f_equal. rewrite IH. rewrite <- (seq_shift k 0),map_map. apply map_ext. intro. lia. }
 clear G. assert (A: forall l l' x y, length l = length l' -> sp (l++[x]) (l'++[y]) = sp l l'+x*y). { induction l as [|u l IH]; intros [|v l'] x y H; simpl in *; try discriminate. ring. rewrite IH by lia. ring. }
 induction n as [|n IH]. simpl. ring. rewrite seq_S,!map_app. cbn [map plus]. rewrite A by (now rewrite !map_length). rewrite IH. simpl. ring. Qed.
Lemma sp_rev f g n : sp (rev (map g (seq 0 (S n)))) (map f (seq 0 (S n))) = PS_mult f g n.
Proof. rewrite rev_map_seq,sp_map. unfold PS_mult. apply sum_eq. intros. ring. Qed.
Fixpoint map2 {A B C} (f:A->B->C) l l' := match l,l' with x::l,y::l' => f x y::map2 f l l' | _,_ => [] end.
Lemma map2_nth {A B C} (f:A->B->C) l l' a b z i : (i<length l)%nat -> length l = length l' -> nth i (map2 f l l') z = f (nth i l a) (nth i l' b).
Proof. revert l' i. induction l as [|x l IH]; intros [|y l'] i Hi L; simpl in *; try lia. destruct i; auto. apply IH; lia. Qed.
Lemma map2_len {A B C} (f:A->B->C) l l' : length l = length l' -> length (map2 f l l') = length l. Proof. revert l'. induction l as [|x l IH]; intros [|y l'] L; simpl in *; try lia. now rewrite IH by lia. Qed.
Section Moteur.
Variables T U : Type.
Variables (tad tsu:T->T->T)(tfa:Z->T->T)(tdot:list T->list T->T)(tnx:nat->T->T)(tno:T->U)(t0:T).
Variables (uad umu:U->U->U)(ufa:Z->U->U)(u0:U)(unx:nat->U->U)(ule:U->U->bool).
Record nd := Nd { fw:list T; rv:list T }.
Definition n0 := Nd [] [].
Definition ext (x:nd) (c:T) := Nd (fw x++[c]) (c::rv x).
Definition der (x:nd) := match rv x with c::_ => c | [] => t0 end.
Definition cof (o:op) (E:list nd) : T := match o with
 | Ad i j => tad (der (nth i E n0)) (der (nth j E n0)) | Su i j => tsu (der (nth i E n0)) (der (nth j E n0))
 | Mu i j | Mx i j | My i j => tdot (rv (nth j E n0)) (fw (nth i E n0)) | Fa c i => tfa c (der (nth i E n0)) end.
Fixpoint pass (p:list op) (old E:list nd) : list nd*list nd := match p with [] => (E,[]) | o::p =>
 let x := ext (List.hd n0 old) (cof o E) in let (F,ns) := pass p (List.tl old) (x::E) in (F,x::ns) end.
Section Prog.
Variables (p:list op)(outs:list nat).
Definition nxv n (F V:list nd) := map2 (fun v o => ext v (tnx n (der (nth o F n0)))) V outs.
Fixpoint boucle k n old V := let (F,ns) := pass p old V in match k with O => (F,ns,V) | S k => boucle k (S n) ns (nxv n F V) end.
End Prog.
(* queues *)
Record nn := Nn { nf:list U; nr:list U; nh:U }.
Definition mkn (x:nd) := let f := map tno (fw x) in Nn f (map tno (rv x)) (fold_left uad f u0).
Fixpoint qp (la lr:list U) (s t:U) := match la,lr with a::la,b::lr => let s := uad s b in qp la lr s (uad t (umu a s)) | _,_ => t end.
Definition nn0 := Nn [] [] u0.
Definition prepo (o:op) (E:list nn) := match o with Mu i j | Mx i j | My i j => let a := nth i E nn0 in let b := nth j E nn0 in (o,(qp (List.tl (nf a)) (nr b) u0 u0,(nh a,nh b))) | _ => (o,(u0,(u0,u0))) end.
Fixpoint prep (p:list op) (ns E:list nn) := match p,ns with o::p,x::ns => prepo o E::prep p ns (x::E) | _,_ => [] end.
Definition opw (q:op*(U*(U*U))) (W:list U) : U := let (o,r) := q in match o with
 | Ad i j | Su i j => uad (nth i W u0) (nth j W u0) | Fa c i => ufa c (nth i W u0)
 | Mu i j | Mx i j | My i j => let (Q,H) := r in let (a,b) := H in uad Q (uad (umu (nth i W u0) (uad b (nth j W u0))) (umu a (nth j W u0))) end.
Fixpoint tw (l:list (op*(U*(U*U)))) (W:list U) := match l with [] => W | q::l => tw l (opw q W::W) end.
Definition GG (N:nat) (l:list (op*(U*(U*U)))) (outs:list nat) (la:list U) (w:list U) := let W := tw l w in map2 (fun a o => unx N (uad a (nth o W u0))) la outs.
Fixpoint tous (l l':list U) := match l,l' with x::l,y::l' => ule x y && tous l l' | [],[] => true | _,_ => false end.
Fixpoint cherche (G:list U->list U) k w := let g := G w in if tous g w then Some w else match k with O => None | S k => cherche G k (map (fun x => uad x x) g) end.
Definition un (b:T) := Nd [b] [b].
Definition lan (F:list nd) (o:nat) := tno (der (nth o F n0)).
Definition moteur (p:list op) (outs:list nat) (N K:nat) (X:list T) :=
 let '(F,ns,V) := boucle p outs N 0 [] (map un X) in
 let l := prep p (map mkn ns) (map mkn V) in let la := map (lan F) outs in
 let G := GG N l outs la in match cherche G K (map (fun x => uad x x) (G (map (fun _ => u0) X))) with Some w => Some (V,w) | None => None end.
(* ---- justesse ---- *)
Variables (dans:R->T->Prop)(vu:U->R)(h:R).
Hypothesis h0 : 0<=h.
Hypothesis d_ad : forall x y a b, dans x a -> dans y b -> dans (x+y) (tad a b).
Hypothesis d_su : forall x y a b, dans x a -> dans y b -> dans (x-y) (tsu a b).
Hypothesis d_fa : forall c x a, dans x a -> dans (IZR c*x) (tfa c a).
Hypothesis d_dot : forall l l' a b, Forall2 dans l a -> Forall2 dans l' b -> dans (sp l l') (tdot a b).
Hypothesis d_nx : forall n x a, dans x a -> dans (h*x/INR (S n)) (tnx n a).
Hypothesis d_no : forall x a, dans x a -> Rabs x<=vu (tno a).
Hypothesis v_0 : vu u0 = 0.
Hypothesis v_ad : forall a b, vu a+vu b<=vu (uad a b).
Hypothesis v_pos : forall a, 0<=vu a.
Hypothesis v_mu : forall a b, vu a*vu b<=vu (umu a b).
Hypothesis v_fa : forall c a, Rabs (IZR c)*vu a<=vu (ufa c a).
Hypothesis v_nx : forall n a, h*vu a/INR (S n)<=vu (unx n a).
Hypothesis v_le : forall a b, ule a b = true -> vu a<=vu b.
Definition okm (m:nat) (x:nd) (f:nat->R) := Forall2 dans (map f (seq 0 m)) (fw x) /\ rv x = rev (fw x).
Lemma F2_rev {A B} (P:A->B->Prop) l l' : Forall2 P l l' -> Forall2 P (rev l) (rev l').
Proof. induction 1; simpl; auto. apply Forall2_app; auto. Qed.
Lemma ok0 f : okm 0 n0 f. Proof. split; constructor. Qed.
Lemma ok_ext m x c f : okm m x f -> dans (f m) c -> okm (S m) (ext x c) f.
Proof. intros [H R] D. split; cbn [fw rv ext]. - rewrite seq_S,map_app. apply Forall2_app; auto. cbn. auto. - rewrite rev_app_distr,R. reflexivity. Qed.
Lemma ok_der m x f : okm (S m) x f -> dans (f m) (der x).
Proof. intros [H R]. unfold der. rewrite R. apply F2_rev in H. rewrite seq_S,map_app,rev_app_distr in H. cbn in H. inversion H; subst. auto. Qed.
Lemma ok_dot m x y f g : okm (S m) x f -> okm (S m) y g -> dans (PS_mult f g m) (tdot (rv y) (fw x)).
Proof. intros [H _] [K R]. rewrite <- sp_rev. apply d_dot; auto. rewrite R. now apply F2_rev. Qed.
Definition okE len m (E:list nd) (e:env (nat->R)) := forall i s, (i<len)%nat -> okm m (nth i E n0) (e i s).
Lemma cof_ok len m o E e s : okop len o -> okE len (S m) E e -> dans (opS o e s m) (cof o E).
Proof. intros O H. destruct o; cbn in O |- *; try destruct O as [O1 O2]. apply d_ad; apply (ok_der m); auto. apply d_su; apply (ok_der m); auto. apply ok_dot; auto. apply ok_dot; auto. apply ok_dot; auto. apply d_fa. apply (ok_der m); auto. Qed.
Fixpoint trace (p:list op) (e:env (nat->R)) : list (bool->nat->R) := match p with [] => [] | o::p => opS o e::trace p (cs (opS o e) e) end.
Definition z0 : bool->nat->R := fun _ _ => 0.
Lemma trace_len p : forall e, length (trace p e) = length p. Proof. induction p; simpl; auto. Qed.
Lemma ok_cs len m x E e o : okE len m E e -> (forall s, okm m x (opS o e s)) -> okE (S len) m (x::E) (cs (opS o e) e).
Proof. intros H K [|i] s Hi. apply K. apply H. lia. Qed.
Lemma pass_ok p : forall len m old E e, okp len p -> okE len (S m) E e -> (forall r s, (r<length p)%nat -> okm m (nth r old n0) (nth r (trace p e) z0 s)) ->
  let (F,ns) := pass p old E in okE (length p+len) (S m) F (evS p e) /\ (forall r s, (r<length p)%nat -> okm (S m) (nth r ns n0) (nth r (trace p e) z0 s)) /\ length ns = length p.
Proof. induction p as [|o p IH]; intros len m old E e O H K. - cbn. split; auto. split; auto. intros; lia.
 - destruct O as [O1 O2]. cbn [pass]. set (x := ext (List.hd n0 old) (cof o E)). assert (X: forall s, okm (S m) x (opS o e s)). { intro s. apply ok_ext. pose proof (K 0%nat s ltac:(simpl; lia)) as K0. cbn in K0. destruct old; auto. eapply cof_ok; eauto. }
   specialize (IH (S len) m (List.tl old) (x::E) (cs (opS o e) e) O2). destruct (pass p (List.tl old) (x::E)) as [F ns]. destruct IH as [I1 [I2 I3]].
   + now apply ok_cs. + intros r s Hr. pose proof (K (S r) s ltac:(simpl; lia)) as Kr. cbn [trace nth] in Kr. destruct old as [|y old]; cbn [List.tl nth] in *; auto. destruct r; auto.
   + split; [|split]. * simpl length. replace (S (length p)+len)%nat with (length p+S len)%nat by lia. exact I1. * intros [|r] s Hr. apply X. cbn [nth trace]. apply I2. simpl in Hr. lia. * simpl. auto. Qed.
Section Run.
(* normes *)
Variable N:nat.
Definition okq (x:nn) (f:nat->R) := Forall2 (fun a b => Rabs a<=vu b) (map f (seq 0 (S N))) (nf x) /\ nr x = rev (nf x) /\ Nf f N<=vu (nh x).
Lemma v_pos_no x a : dans x a -> 0<=vu (tno a). Proof. intro H. eapply Rle_trans; [apply Rabs_pos|eapply d_no; eauto]. Qed.
Lemma fold_ok l : forall lu s x, Forall2 (fun a b => Rabs a<=vu b) l lu -> x<=vu s -> x+fold_right (fun a r => Rabs a+r) 0 l<=vu (fold_left uad lu s).
Proof. induction l as [|a l IH]; intros lu s x H K; inversion H; subst; simpl. lra. rewrite <- Rplus_assoc. apply IH; auto. eapply Rle_trans; [|apply v_ad]. lra. Qed.
Lemma Nf_fold f n : Nf f n = fold_right (fun a r => Rabs a+r) 0 (map f (seq 0 (S n))).
Proof. assert (A: forall l l', fold_right (fun a r => Rabs a+r) 0 (l++l') = fold_right (fun a r => Rabs a+r) 0 l+fold_right (fun a r => Rabs a+r) 0 l') by (induction l; intros; simpl; [ring|rewrite IHl; ring]).
 induction n as [|n IH]. unfold Nf. simpl. ring. rewrite seq_S,map_app,A,<- IH. unfold Nf. simpl. ring. Qed.
Lemma mkn_ok x f : okm (S N) x f -> okq (mkn x) f.
Proof. intros [H R]. assert (G: Forall2 (fun a b => Rabs a<=vu b) (map f (seq 0 (S N))) (map tno (fw x))). { revert H. generalize (map f (seq 0 (S N))) as l. generalize (fw x) as l'. induction 1; simpl; constructor; auto. }
 unfold mkn,okq; cbn [nf nr nh]. split; [exact G|]. split. rewrite R,map_rev. reflexivity. rewrite Nf_fold. pose proof (fold_ok _ _ u0 0 G ltac:(rewrite v_0; lra)). lra. Qed.
(* somme double au dela de l'ordre N *)
Definition su (g:nat->R) i := sum_f_R0 (fun j => if Nat.ltb N (i+j) then Rabs (g j) else 0) N.
Lemma su_S g i : (i<=N)%nat -> su g (S i) = su g i+Rabs (g (N-i)%nat).
Proof. intro H. unfold su. rewrite (sum_eq (fun j => if Nat.ltb N (S i+j) then Rabs (g j) else 0) (fun j => (if Nat.ltb N (i+j) then Rabs (g j) else 0)+(if Nat.eqb j (N-i) then Rabs (g j) else 0))).
 - rewrite plus_sum. f_equal. assert (E: forall n, sum_f_R0 (fun j => if Nat.eqb j (N-i) then Rabs (g j) else 0) n = if Nat.leb (N-i) n then Rabs (g (N-i)%nat) else 0).
   { induction n as [|n IH]. simpl. destruct (N-i)%nat; reflexivity. rewrite tech5,IH. destruct (Nat.leb_spec (N-i) n). replace (Nat.eqb (S n) (N-i)) with false by (symmetry; apply Nat.eqb_neq; lia). replace (Nat.leb (N-i) (S n)) with true by (symmetry; apply Nat.leb_le; lia). ring.
     destruct (Nat.eqb_spec (S n) (N-i)) as [e|e]. rewrite <- e. rewrite Nat.leb_refl. ring. replace (Nat.leb (N-i) (S n)) with false by (symmetry; apply Nat.leb_gt; lia). ring. }
   rewrite E. now replace (Nat.leb (N-i) N) with true by (symmetry; apply Nat.leb_le; lia).
 - intros j Hj. destruct (Nat.ltb_spec N (S i+j)),(Nat.ltb_spec N (i+j)),(Nat.eqb_spec j (N-i)); try lia; ring. Qed.
Lemma su_0 g : su g 0 = 0. Proof. unfold su. rewrite (sum_eq _ (fun _ => 0)). rewrite sum_cte. ring. intros j Hj. replace (Nat.ltb N (0+j)) with false by (symmetry; apply Nat.ltb_ge; lia). reflexivity. Qed.
Lemma su_pos g i : 0<=su g i. Proof. apply sum_pos. intros j _. destruct (Nat.ltb N (i+j)). apply Rabs_pos. lra. Qed.
Lemma qp_ok f g : forall m i la lr s t, (m+i = N)%nat -> Forall2 (fun a b => Rabs a<=vu b) (map f (seq (S i) m)) la -> Forall2 (fun a b => Rabs a<=vu b) (map (fun k => g (N-k)%nat) (seq i (S m))) lr ->
  su g i<=vu s -> sum_f_R0 (fun k => Rabs (f k)*su g k) i<=vu t -> sum_f_R0 (fun k => Rabs (f k)*su g k) N<=vu (qp la lr s t).
Proof. induction m as [|m IH]; intros i la lr s t E A B S0 T0. - simpl in E. subst i. simpl in A. inversion A; subst. exact T0.
 - cbn [seq map] in A,B. inversion A as [|a1 b1 l1 l1' A1 A2]; subst. inversion B as [|a2 b2 l2 l2' B1 B2]; subst. cbn [qp].
   assert (S1: su g (Datatypes.S i)<=vu (uad s b2)). { rewrite su_S by lia. eapply Rle_trans; [|apply v_ad]. lra. }
   apply (IH (Datatypes.S i)); auto; [lia|]. rewrite tech5. eapply Rle_trans; [|apply v_ad]. apply Rplus_le_compat; auto.
   pose proof (Rabs_pos (f (Datatypes.S i))). pose proof (su_pos g (Datatypes.S i)). eapply Rle_trans; [|apply v_mu]. apply Rmult_le_compat; auto. Qed.
Lemma QQ_su f g : QQ N f g = sum_f_R0 (fun k => Rabs (f k)*su g k) N. Proof. reflexivity. Qed.
Lemma q_ok x y f g : okq x f -> okq y g -> QQ N f g<=vu (qp (List.tl (nf x)) (nr y) u0 u0).
Proof. intros [H1 _] [K1 [K2 _]]. rewrite QQ_su. apply (qp_ok f g N 0). lia.
 - change (seq 0 (S N)) with (0%nat::seq 1 N) in H1. cbn [map] in H1. inversion H1; subst. assumption.
 - rewrite K2. apply F2_rev in K1. rewrite rev_map_seq in K1. exact K1. - rewrite su_0,v_0. lra. - simpl. rewrite su_0,v_0. lra. Qed.
Variables (p:list op)(outs:list nat)(d:nat)(x0:env R).
Hypotheses (Op:okp d p)(Lo:length outs = d)(Oo:forall i, (i<d)%nat -> (nth i outs 0%nat<length p+d)%nat).
Notation out := (fun i => nth i outs 0%nat). Notation c := (coef d p out h x0).
Lemma nxv_ok n F V : length V = d -> okE d (S n) V c -> okE (length p+d) (S n) F (evS p c) -> okE d (S (S n)) (nxv outs n F V) c /\ length (nxv outs n F V) = d.
Proof. intros L H K. unfold nxv. split; [|rewrite map2_len; lia]. intros i s Hi. rewrite (map2_nth _ V outs n0 0%nat) by lia. apply ok_ext; auto. rewrite coef_S by auto. apply d_nx. apply (ok_der n). apply K. now apply Oo. Qed.
Lemma boucle_ok k : forall n old V, length V = d -> okE d (S n) V c -> (forall r s, (r<length p)%nat -> okm n (nth r old n0) (nth r (trace p c) z0 s)) ->
  let '(F,ns,V') := boucle p outs k n old V in okE (length p+d) (S (n+k)) F (evS p c) /\ (forall r s, (r<length p)%nat -> okm (S (n+k)) (nth r ns n0) (nth r (trace p c) z0 s)) /\ okE d (S (n+k)) V' c /\ length V' = d /\ length ns = length p.
Proof. induction k as [|k IH]; intros n old V L H K; cbn [boucle]; pose proof (pass_ok p d n old V c Op H K) as P; destruct (pass p old V) as [F ns]; destruct P as [P1 [P2 P3]].
 - rewrite Nat.add_0_r. auto. - destruct (nxv_ok n F V L H P1) as [Q1 Q2]. specialize (IH (S n) ns (nxv outs n F V) Q2 Q1 P2). replace (n+S k)%nat with (S n+k)%nat by lia. exact IH. Qed.
Definition okQ len (E:list nn) (e:env (nat->R)) := forall i s, (i<len)%nat -> okq (nth i E nn0) (e i s).
Definition okW len M (W:list U) (e:env (nat->R)) := forall i s, (i<len)%nat -> Nf (tl N (e i s)) M<=vu (nth i W u0).
Lemma tl_plus f g M : Nf (tl N (sad f g)) M<=Nf (tl N f) M+Nf (tl N g) M.
Proof. rewrite (Nf_ext _ (fun k => tl N f k+tl N g k)). apply Nf_plus. intros k _. unfold tl,sad. destruct (Nat.leb k N); ring. Qed.
Lemma tl_moins f g M : Nf (tl N (ssu f g)) M<=Nf (tl N f) M+Nf (tl N g) M.
Proof. rewrite (Nf_ext _ (fun k => tl N f k-tl N g k)). apply Nf_moins. intros k _. unfold tl,ssu. destruct (Nat.leb k N); ring. Qed.
Lemma tl_fa a f M : Nf (tl N (sfa a f)) M = Rabs (IZR a)*Nf (tl N f) M.
Proof. rewrite <- Nf_scal. apply Nf_ext. intros k _. unfold tl,sfa. destruct (Nat.leb k N); ring. Qed.
Lemma prod_w f g M A B Ha Hb Q : Nf (tl N f) M<=vu A -> Nf (tl N g) M<=vu B -> Nf f N<=vu Ha -> Nf g N<=vu Hb -> QQ N f g<=vu Q -> Nf (tl N (PS_mult f g)) M<=vu (uad Q (uad (umu A (uad Hb B)) (umu Ha B))).
Proof. intros a b ha hb q. eapply Rle_trans; [apply prod_tl|]. pose proof (tete_tete N f g M). pose proof (Nf_pos (tl N f) M). pose proof (Nf_pos (tl N g) M). pose proof (Nf_pos f N). pose proof (Nf_pos g N).
 pose proof (v_ad Hb B) as s1. eapply Rle_trans; [|apply v_ad]. rewrite Rplus_assoc. apply Rplus_le_compat. lra. eapply Rle_trans; [|apply v_ad]. apply Rplus_le_compat; (eapply Rle_trans; [|apply v_mu]); apply Rmult_le_compat; lra. Qed.
Lemma opw_ok len M o E W e s : okop len o -> okQ len E e -> okW len M W e -> Nf (tl N (opS o e s)) M<=vu (opw (prepo o E) W).
Proof. intros O H K. destruct o; cbn [okop] in O; try destruct O as [O1 O2]; cbn [prepo opw opS opA].
 - eapply Rle_trans; [apply tl_plus|]. eapply Rle_trans; [|apply v_ad]. apply Rplus_le_compat; apply K; auto. - eapply Rle_trans; [apply tl_moins|]. eapply Rle_trans; [|apply v_ad]. apply Rplus_le_compat; apply K; auto.
 - apply prod_w; try (apply K; auto). apply (H i s O1). apply (H j s O2). eapply q_ok; apply H; auto. - apply prod_w; try (apply K; auto). apply (H i false O1). apply (H j s O2). eapply q_ok; apply H; auto.
 - apply prod_w; try (apply K; auto). apply (H i s O1). apply (H j true O2). eapply q_ok; apply H; auto.
 - rewrite tl_fa. eapply Rle_trans; [|apply v_fa]. apply Rmult_le_compat_l. apply Rabs_pos. apply K; auto. Qed.
Lemma tw_ok M q : forall len ns E W e, okp len q -> length ns = length q -> (forall r s, (r<length q)%nat -> okq (nth r ns nn0) (nth r (trace q e) z0 s)) -> okQ len E e -> okW len M W e -> okW (length q+len) M (tw (prep q ns E) W) (evS q e).
Proof. induction q as [|o q IH]; intros len ns E W e O L K H J. - exact J. - destruct ns as [|x ns]; [discriminate|]. destruct O as [O1 O2]. cbn [prep tw]. simpl length. replace (S (length q)+len)%nat with (length q+S len)%nat by lia. unfold evS. cbn [ev]. apply (IH (S len)); auto.
 - intros r s Hr. apply (K (S r) s). simpl; lia. - intros [|i] s Hi. apply (K 0%nat s). simpl; lia. apply H. lia. - intros [|i] s Hi. cbn [nth cs]. apply (opw_ok len); auto. apply J. lia. Qed.
Lemma tous_ok l : forall l', tous l l' = true -> length l = length l' /\ forall i, vu (nth i l u0)<=vu (nth i l' u0).
Proof. induction l as [|x l IH]; intros [|y l'] H; simpl in H; try discriminate. split; auto. intros [|i]; lra. apply andb_true_iff in H as [H1 H2]. destruct (IH _ H2) as [I1 I2]. split. simpl; lia. intros [|i]; simpl; auto. Qed.
Lemma nxt_tl i s M : (i<d)%nat -> Nf (tl N (c i s)) (S M)<=h*(Rabs (evS p c (out i) s N)+Nf (tl N (evS p c (out i) s)) M)/INR (S N).
Proof. intro Hi. set (o := evS p c (out i) s). pose proof (lt_0_INR (S N) ltac:(lia)) as I0.
 unfold Nf at 1. rewrite decomp_sum by lia. simpl pred. replace (Rabs (tl N (c i s) 0)) with 0 by (unfold tl; simpl; now rewrite Rabs_R0). rewrite Rplus_0_l.
 apply Rle_trans with (h/INR (S N)*sum_f_R0 (fun k => if Nat.leb N k then Rabs (o k) else 0) M).
 - rewrite scal_sum. apply sum_Rle. intros k _. unfold tl. destruct (Nat.leb_spec (S k) N) as [H|H]. rewrite Rabs_R0. replace (Nat.leb N k) with false by (symmetry; apply Nat.leb_gt; lia). lra.
   replace (Nat.leb N k) with true by (symmetry; apply Nat.leb_le; lia). rewrite coef_S by auto. fold o. pose proof (lt_0_INR (S k) ltac:(lia)) as I1. unfold Rdiv. rewrite !Rabs_mult,(Rabs_right h),(Rabs_right (/INR (S k))) by (try apply Rle_ge; auto; apply Rlt_le,Rinv_0_lt_compat; auto).
   replace (Rabs (o k)*(h*/INR (S N))) with (h*Rabs (o k)*/INR (S N)) by ring. apply Rmult_le_compat_l. apply Rmult_le_pos; auto. apply Rabs_pos. apply Rinv_le_contravar; auto. apply le_INR. lia.
 - replace (h*(Rabs (o N)+Nf (tl N o) M)/INR (S N)) with (h/INR (S N)*(Rabs (o N)+Nf (tl N o) M)) by (unfold Rdiv; ring). apply Rmult_le_compat_l. apply Rmult_le_pos; auto. apply Rlt_le,Rinv_0_lt_compat; auto.
   unfold Nf. assert (E: forall m, sum_f_R0 (fun k => if Nat.leb N k then Rabs (o k) else 0) m = (if Nat.leb N m then Rabs (o N) else 0)+sum_f_R0 (fun k => Rabs (tl N o k)) m).
   { induction m as [|m IH]. - cbn [sum_f_R0]. replace (tl N o 0) with 0 by reflexivity. rewrite Rabs_R0. destruct (Nat.leb_spec N 0) as [e|e]; [replace N with 0%nat by lia|]; ring.
     - rewrite !tech5,IH. change (tl N o (S m)) with (if Nat.leb (S m) N then 0 else o (S m)). destruct (Nat.leb_spec N (S m)),(Nat.leb_spec N m),(Nat.leb_spec (S m) N); try lia; rewrite ?Rabs_R0; try ring. replace N with (S m) by lia. ring. }
   rewrite E. destruct (Nat.leb N M). lra. pose proof (Rabs_pos (o N)). lra. Qed.
Theorem moteur_ok K X V w : length X = d -> (forall i s, (i<d)%nat -> dans (x0 i s) (nth i X t0)) -> moteur p outs N K X = Some (V,w) ->
  okE d (S N) V c /\ length V = d /\ length w = d /\ (forall i s M, (i<d)%nat -> Nf (tl N (c i s)) M<=vu (nth i w u0)) /\ bde d c.
Proof. intros LX HX. unfold moteur. set (V0 := map un X).
 pose proof (boucle_ok N 0 [] V0 ltac:(unfold V0; now rewrite map_length)) as B. destruct (boucle p outs N 0 [] V0) as [[F ns] V'].
 assert (S0: okE d 1 V0 c). { intros i s Hi. unfold V0. rewrite (nth_indep _ n0 (un t0)) by (rewrite map_length; lia). rewrite map_nth. split; [|reflexivity]. cbn. constructor; [apply HX; auto|constructor]. }
 assert (S1: forall r s, (r<length p)%nat -> okm 0 (nth r [] n0) (nth r (trace p c) z0 s)) by (intros r s _; destruct r; apply ok0). specialize (B S0 S1). destruct B as [B1 [B2 [B3 [B4 B5]]]]. simpl plus in B1,B2,B3.
 set (l := prep p (map mkn ns) (map mkn V')). set (la := map (lan F) outs). set (G := GG N l outs la).
 assert (Lla: length la = length outs) by (unfold la; now rewrite map_length).
 assert (Ck: forall k w0 w1, cherche G k w0 = Some w1 -> tous (G w1) w1 = true). { induction k as [|k IH]; intros w0 w1; cbn [cherche]; destruct (tous (G w0) w0) eqn:E; try discriminate; intro H; try (injection H as <-; exact E). now apply IH in H. }
 destruct (cherche G K _) as [w1|] eqn:Ew; [|discriminate]. intro H. injection H as <- <-. apply Ck in Ew. destruct (tous_ok _ _ Ew) as [Lw Le]. assert (Lw1: length w1 = d) by (rewrite <- Lw; unfold G,GG; rewrite map2_len; lia).
 assert (HQ: okQ d (map mkn V') c). { intros i s Hi. rewrite (nth_indep _ nn0 (mkn n0)) by (rewrite map_length; lia). rewrite map_nth. apply mkn_ok. now apply B3. }
 assert (HN: forall r s, (r<length p)%nat -> okq (nth r (map mkn ns) nn0) (nth r (trace p c) z0 s)). { intros r s Hr. rewrite (nth_indep _ nn0 (mkn n0)) by (rewrite map_length; lia). rewrite map_nth. apply mkn_ok. now apply B2. }
 assert (Main: forall M, okW d M w1 c).
 { induction M as [|M IH]; intros i s Hi. - unfold Nf. simpl. unfold tl. simpl. rewrite Rabs_R0. apply v_pos.
   - eapply Rle_trans; [now apply nxt_tl|]. pose proof (tw_ok M p d (map mkn ns) (map mkn V') w1 c Op ltac:(rewrite map_length; lia) HN HQ IH) as TW. fold l in TW.
     eapply Rle_trans; [|apply Le]. unfold G,GG. rewrite (map2_nth _ la outs u0 0%nat) by lia. eapply Rle_trans; [|apply v_nx]. unfold Rdiv. apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat,lt_0_INR; lia. apply Rmult_le_compat_l; auto.
     eapply Rle_trans; [|apply v_ad]. apply Rplus_le_compat. + unfold la. rewrite (nth_indep _ u0 (lan F 0%nat)) by (rewrite map_length; lia). rewrite map_nth. apply d_no. apply (ok_der N). apply B1. now apply Oo.
     + apply TW. now apply Oo. }
 split; [exact B3|]. split; [exact B4|]. split; [exact Lw1|]. split. - intros i s M Hi. now apply Main.
 - intros i s Hi. exists (Nf (c i s) N+vu (nth i w1 u0)). intro M. eapply Rle_trans; [apply (Nf_tout N)|]. pose proof (Main M i s Hi). lra. Qed.
End Run.
End Moteur.
