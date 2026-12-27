(* Si, au meme instant, le visiteur s'arrete et la paire a une vitesse radiale nulle, la suite du mouvement est le passe rejoue a l'envers. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen5 ModRing Flot Outils Topo1 Vis Appr Deux Speciale Limite23 Famille Contin Depuis Faible Seuil Retour Pol3 Pas3 Pas3P Cert3 Capture CertA CertB. Import ListNotations. Open Scope R_scope.
Lemma bons : forallb bon mors = true. Proof. vm_compute. reflexivity. Qed.
Lemma bon_ q : In q mors -> bon q = true. Proof. pose proof bons as H. rewrite forallb_forall in H. apply H. Qed.
Theorem capture e : 0<e<1/2 -> capt e 2.
Proof. intro He. assert (Q: forall n:Z, IZR (n*2^51)/Num.un P = IZR n/16). { intro n. unfold Num.un. change (zz P) with 55%Z. rewrite mult_IZR. replace (2^55)%Z with (2^51*16)%Z by reflexivity. rewrite mult_IZR. field. apply IZR_neq. discriminate. }
 assert (M0: iz (me0 mor0)/Num.un P = 1/16 /\ iz (med mor0)/Num.un P = 1/16) by (split; [exact (Q 1%Z)|exact (Q 1%Z)]). assert (M1: iz (me0 mor1)/Num.un P = 3/16 /\ iz (med mor1)/Num.un P = 1/16) by (split; [exact (Q 3%Z)|exact (Q 1%Z)]).
 assert (M2: iz (me0 mor2)/Num.un P = 5/16 /\ iz (med mor2)/Num.un P = 1/16) by (split; [exact (Q 5%Z)|exact (Q 1%Z)]). assert (M3: iz (me0 mor3)/Num.un P = 7/16 /\ iz (med mor3)/Num.un P = 1/16) by (split; [exact (Q 7%Z)|exact (Q 1%Z)]).
 destruct (Rle_dec e (1/8)). apply (un_morceau e He _ _ _ mor0 (bon_ _ ltac:(cbn; auto)) cs0). rewrite (proj1 M0),(proj2 M0). apply Rabs_le. lra.
 destruct (Rle_dec e (1/4)). apply (un_morceau e He _ _ _ mor1 (bon_ _ ltac:(cbn; auto)) cs1). rewrite (proj1 M1),(proj2 M1). apply Rabs_le. lra.
 destruct (Rle_dec e (3/8)). apply (un_morceau e He _ _ _ mor2 (bon_ _ ltac:(cbn; auto)) cs2). rewrite (proj1 M2),(proj2 M2). apply Rabs_le. lra.
 apply (un_morceau e He _ _ _ mor3 (bon_ _ ltac:(cbn; auto)) cs3). rewrite (proj1 M3),(proj2 M3). apply Rabs_le. lra. Qed.
Lemma dcm (g:R->R) c t l : is_derive g t l -> is_derive (fun t => c-g t) t (-l). Proof. intro H. dv. ring. Qed.
Section E.
Variable e : R. Hypothesis He : 0<e<1/2.
Notation Inv := (Inv e). Notation sg := (sg e). Notation Y := (Y e).
Definition ret (x:vec) (c:R) : vec := fun i => match i with 1%nat|3%nat => -x i | 7%nat => 2*c-x 7%nat | _ => x i end.
Theorem retour x : Inv x -> x 1%nat = 0 -> x 3%nat = 0 -> forall s i, (i<8)%nat -> mv x (-s) i = ret (mv x s) (x 7%nat) i.
Proof. intros J P1 W1 s i Hi. set (A := Rabs s+1). assert (HA: -A < -s < A) by (unfold A; pose proof (Rle_abs s); pose proof (Rle_abs (-s)); rewrite Rabs_Ropp in *; lra). replace (ret (mv x s) (x 7%nat) i) with ((fun s => ret (mv x (-s)) (x 7%nat)) (-s) i) by (cbv beta; now rewrite Ropp_involutive).
 apply (mv_u e He x (fun s => ret (mv x (-s)) (x 7%nat)) (-A) A J); auto; try (unfold A; pose proof (Rabs_pos s); lra).
 - apply svp_2. intros t _ j Hj. assert (D: forall j, (j<8)%nat -> is_derive (fun t => mv x (-t) j) t (-df (mv x (-t)) j)). { intros l Hl. evar_last. apply (is_derive_comp (fun t => mv x t l) (fun t => -t) t (df (mv x (-t)) l) (-1)). now apply (mv_d e He). auto_derive; auto. unfold scal; simpl; unfold mult; simpl. ring. }
   assert (Op: forall g l, is_derive g t l -> is_derive (fun t => -g t) t (-l)) by (intros g l H; apply (is_derive_opp (V:=R_NormedModule) g t l H)).
   revert j Hj. apply c8.
   + evar_last. exact (D 0%nat ltac:(lia)). cbn [df ret]. ring. + evar_last. exact (Op _ _ (D 1%nat ltac:(lia))). cbn [df ret]. ring.
   + evar_last. exact (D 2%nat ltac:(lia)). cbn [df ret]. ring. + evar_last. exact (Op _ _ (D 3%nat ltac:(lia))). cbn [df ret]. ring.
   + evar_last. exact (D 4%nat ltac:(lia)). cbn [df ret]. ring. + evar_last. exact (D 5%nat ltac:(lia)). cbn [df ret]. ring. + evar_last. exact (D 6%nat ltac:(lia)). cbn [df ret]. ring.
   + evar_last. exact (dcm (fun t => mv x (-t) 7%nat) (2*x 7%nat) t _ (D 7%nat ltac:(lia))). cbn [df ret]. ring.
 - intros j Hj. rewrite Ropp_0. pose proof (mv_0 e He x J) as M. revert j Hj. apply c8; cbn [ret]; rewrite M by lia; lra. Qed.
(* une infinite de masses : le visiteur repart exactement comme il est venu *)
Theorem visiteur : exists a, e/20<=a<2 /\ forall d, 0<d -> exists m T, a<m<a+d /\ m<2 /\ 0<T /\ mv (Y m) T 1%nat = 0 /\ mv (Y m) T 3%nat = 0 /\ 0<mv (Y m) T 2%nat /\ (forall t, 0<=t<T -> 0<mv (Y m) t 3%nat).
Proof. destruct (seuil e He (capture e He)) as [a [Ha [Pa Ca]]]. exists a. split; auto. intros d d0. destruct (zeros e He a ltac:(lra) Pa Ca d d0) as [m [Hm [Hm2 Ep]]]. destruct (Ts_ok e He m ltac:(lra) (Ca m ltac:(lra))) as [[T0 [T1 T2]] ZT]. exists m,(Ts e m). repeat (split; auto); lra. Qed.
End E.
