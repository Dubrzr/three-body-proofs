(* La variation d'un mouvement sur un pas ; assemblage des pas. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3. Import ListNotations. Open Scope R_scope.
Lemma lin_nul (w c:R->R) A B t0 : (forall t, A<t<B -> is_derive w t (c t*w t) /\ continuous c t) -> A<t0<B -> w t0 = 0 -> forall t, A<t<B -> w t = 0.
Proof. intros H H0 W0 t Ht. set (a := Rmin t0 t). set (b := Rmax t0 t). assert (Hab: A<a /\ b<B /\ a<=b /\ a<=t0<=b /\ a<=t<=b) by (unfold a,b,Rmin,Rmax; destruct (Rle_dec t0 t); lra). destruct Hab as [Aa [Bb [ab [t0ab tab]]]].
 destruct (majf c a b ab) as [K [K0 HK]]. { intros z Hz. apply H. lra. }
 pose proof (gron (fun t => w t*w t) (fun t => 2*c t*(w t*w t)) (2*K) a b t0 t ltac:(lra) t0ab tab) as Q. cbv beta in Q.
 assert (P: w t*w t<=0). { apply Q. - intros z Hz. destruct (H z ltac:(lra)) as [D _]. eapply dval. apply (dmul w w); exact D. ring.
   - intros z Hz. pose proof (HK z Hz) as h1. assert (h2: 0<=w z*w z) by nra. rewrite !Rabs_mult,(Rabs_right 2) by lra. rewrite <- Rabs_mult,(Rabs_right (w z*w z)) by lra. apply Rmult_le_compat_r; auto. lra. - rewrite W0. ring. }
 nra. Qed.
Lemma cplus (f g:R->R) t : continuous f t -> continuous g t -> continuous (fun t => f t+g t) t. Proof. intros. now apply (continuous_plus (V:=R_NormedModule) f g). Qed.
Lemma cmult (f g:R->R) t : continuous f t -> continuous g t -> continuous (fun t => f t*g t) t. Proof. intros. now apply (continuous_mult f g). Qed.
Lemma ccst (c:R) t : continuous (fun _:R => c) t. Proof. apply continuous_const. Qed.
(* la variation de 1/r reste celle qui decoule de la variation des positions *)
Lemma var_paire (g x y u v dg dx dy du dv:R->R) A B t0 : (forall t, A<t<B -> is_derive g t (-((x t*u t+y t*v t)*(g t*(g t*g t)))) /\ is_derive x t (u t) /\ is_derive y t (v t) /\ is_derive dx t (du t) /\ is_derive dy t (dv t) /\
   is_derive dg t (-(pr (x t*u t+y t*v t) (pr (x t) (dx t) (u t) (du t)+pr (y t) (dy t) (v t) (dv t)) (g t*(g t*g t)) (g t*(g t*dg t+dg t*g t)+dg t*(g t*g t)))) /\ continuous u t /\ continuous v t) ->
  A<t0<B -> (forall t, A<t<B -> 0<g t) -> dg t0 = pen (g t0) (g t0) (x t0) (x t0) (y t0) (y t0) (dx t0) (dy t0) -> forall t, A<t<B -> dg t = pen (g t) (g t) (x t) (x t) (y t) (y t) (dx t) (dy t).
Proof. intros H H0 G E0 t1 H1. assert (PE: forall t, A<t<B -> pen (g t) (g t) (x t) (x t) (y t) (y t) (dx t) (dy t) = -(g t*(g t*g t)*(x t*dx t+y t*dy t))) by (intros t Ht; pose proof (G t Ht); unfold pen; field; lra).
 rewrite PE in E0 |- * by auto. set (w := fun t => dg t+g t*(g t*g t)*(x t*dx t+y t*dy t)). set (c := fun t => (-3)*(g t*g t*(x t*u t+y t*v t))). assert (W: w t1 = 0). 2: unfold w in W; lra.
 apply (lin_nul w c A B t0); auto. 2: unfold w; lra. intros t Ht. destruct (H t Ht) as [d1 [d2 [d3 [d4 [d5 [d6 [c1 c2]]]]]]]. split.
 - unfold w. eapply dval. apply (dadd dg (fun t => g t*(g t*g t)*(x t*dx t+y t*dy t))). exact d6. apply (dmul (fun t => g t*(g t*g t)) (fun t => x t*dx t+y t*dy t)). apply (dmul g (fun t => g t*g t)). exact d1. apply (dmul g g); exact d1. apply (dadd (fun t => x t*dx t) (fun t => y t*dy t)). apply (dmul x dx); eassumption. apply (dmul y dy); eassumption. unfold pr,c. ring.
 - pose proof (cont_der _ _ _ d1). pose proof (cont_der _ _ _ d2). pose proof (cont_der _ _ _ d3). unfold c. apply (cmult (fun _ => -3)). apply ccst. apply (cmult (fun t => g t*g t) (fun t => x t*u t+y t*v t)). now apply (cmult g g). apply (cplus (fun t => x t*u t) (fun t => y t*v t)). now apply (cmult x u). now apply (cmult y v). Qed.
Lemma var_rel f d A B t0 : solB f A B -> solV f f d A B -> A<t0<B -> bonG (f t0) -> (forall i, (i<11)%nat -> d t0 i = ext (f t0) (f t0) (d t0) i) -> forall t, A<t<B -> forall i, (i<11)%nat -> d t i = ext (f t) (f t) (d t) i.
Proof. intros H K H0 B0 E t Ht. pose proof (bon_flot f A B t0 H H0 B0) as Bt. assert (Fu: forall t, A<t<B -> forall i, f t i = full (f t) i) by (intros z Hz; apply bon_full; auto). assert (Gp: forall t, A<t<B -> 0<f t 8%nat /\ 0<f t 9%nat /\ 0<f t 10%nat) by (intros z Hz; destruct (Bt z Hz) as [[p1 _] [[p2 _] [p3 _]]]; auto).
 assert (C: forall t i, A<t<B -> (i<11)%nat -> continuous (fun t => f t i) t) by (intros; eapply solB_cont; eauto).
 assert (R8: d t 8%nat = ext (f t) (f t) (d t) 8%nat).
 { pose proof (E 8%nat ltac:(lia)) as E8. cbn [ext] in *. rewrite <- !Fu in * by auto. apply (var_paire (fun t => f t 8%nat) (fun t => f t 0%nat) (fun t => f t 1%nat) (fun t => f t 4%nat) (fun t => f t 5%nat) (fun t => d t 8%nat) (fun t => d t 0%nat) (fun t => d t 1%nat) (fun t => d t 4%nat) (fun t => d t 5%nat) A B t0); auto. 2: intros; now apply Gp.
   intros z Hz. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]; try (apply C; auto; lia). eapply dval. apply (H z Hz 8%nat). lia. cbn [F]. unfold facR,s3,G3,q3. ring. apply (H z Hz 0%nat); lia. apply (H z Hz 1%nat); lia. apply (K z Hz 0%nat); lia. apply (K z Hz 1%nat); lia. eapply dval. apply (K z Hz 8%nat). lia. cbn [L]. unfold facR,pr,s3,dG3,dq3,G3,q3. ring. }
 assert (R9: d t 9%nat = ext (f t) (f t) (d t) 9%nat).
 { pose proof (E 9%nat ltac:(lia)) as E8. cbn [ext] in *. rewrite <- !Fu in * by auto. apply (var_paire (fun t => f t 9%nat) (fun t => f t 2%nat) (fun t => f t 3%nat) (fun t => f t 6%nat) (fun t => f t 7%nat) (fun t => d t 9%nat) (fun t => d t 2%nat) (fun t => d t 3%nat) (fun t => d t 6%nat) (fun t => d t 7%nat) A B t0); auto. 2: intros; now apply Gp.
   intros z Hz. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]; try (apply C; auto; lia). eapply dval. apply (H z Hz 9%nat). lia. cbn [F]. unfold facR,s2,G2,q2. ring. apply (H z Hz 2%nat); lia. apply (H z Hz 3%nat); lia. apply (K z Hz 2%nat); lia. apply (K z Hz 3%nat); lia. eapply dval. apply (K z Hz 9%nat). lia. cbn [L]. unfold facR,pr,s2,dG2,dq2,G2,q2. ring. }
 assert (R10: d t 10%nat = ext (f t) (f t) (d t) 10%nat).
 { pose proof (E 10%nat ltac:(lia)) as E8. cbn [ext] in *. rewrite <- !Fu in * by auto. apply (var_paire (fun t => f t 10%nat) (fun t => X1 (f t)) (fun t => Y1 (f t)) (fun t => U1 (f t)) (fun t => V1 (f t)) (fun t => d t 10%nat) (fun t => X1 (d t)) (fun t => Y1 (d t)) (fun t => U1 (d t)) (fun t => V1 (d t)) A B t0); auto. 2: intros; now apply Gp.
   intros z Hz. unfold X1,Y1,U1,V1. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
   - eapply dval. apply (H z Hz 10%nat). lia. cbn [F]. unfold facR,s1,G1,q1,X1,Y1,U1,V1. ring. - apply (dadd (fun t => f t 0%nat) (fun t => f t 2%nat)). apply (H z Hz 0%nat); lia. apply (H z Hz 2%nat); lia. - apply (dadd (fun t => f t 1%nat) (fun t => f t 3%nat)). apply (H z Hz 1%nat); lia. apply (H z Hz 3%nat); lia.
   - apply (dadd (fun t => d t 0%nat) (fun t => d t 2%nat)). apply (K z Hz 0%nat); lia. apply (K z Hz 2%nat); lia. - apply (dadd (fun t => d t 1%nat) (fun t => d t 3%nat)). apply (K z Hz 1%nat); lia. apply (K z Hz 3%nat); lia.
   - eapply dval. apply (K z Hz 10%nat). lia. cbn [L]. unfold facR,pr,s1,dG1,dq1,G1,q1,X1,Y1,U1,V1. ring. - apply (cplus (fun t => f t 4%nat) (fun t => f t 6%nat)); apply C; auto; lia. - apply (cplus (fun t => f t 5%nat) (fun t => f t 7%nat)); apply C; auto; lia. }
 intros i Hi. cas i 11%nat; try lia; auto. Qed.
(* une variation le long d'un mouvement, sur un voisinage de [0,T] *)
Definition volV (f:R->vec) (T e:R) (u:vec) (w:vec) (d:R->vec) := solV f f d (-e) (T+e) /\ (forall i, (i<11)%nat -> d 0 i = u i) /\ (forall i, (i<11)%nat -> d T i = w i).
Lemma ext_ext2 s s' t t' d i : (forall k, (k<8)%nat -> s k = t k) -> (forall k, (k<8)%nat -> s' k = t' k) -> (i<11)%nat -> ext s s' d i = ext t t' d i.
Proof. intros H H' Hi. assert (E: full s i = full t i) by (now apply full_ext). assert (E': full s' i = full t' i) by (now apply full_ext). cas i 11%nat; try lia; cbn [ext]; try reflexivity; rewrite E,E'; unfold X1,Y1; rewrite ?H,?H' by lia; reflexivity. Qed.
Theorem pas_var a N K X V s : (0<zz a)%Z -> length X = 99%nat -> runb p_plein o_plein N K a 48 X = Some V -> dansX X s s -> exists M:nat->nat->R, (forall i j, (i<8)%nat -> (j<8)%nat -> inb (M i j) (nth (11+11*j+i) V b0)) /\
  exists f e, vole (full s) (TT a) (full (Phi a s)) f e /\ forall d:vec, exists dd, volV f (TT a) e (ext s s d) (ext (Phi a s) (Phi a s) (fun i => som 8 (fun j => d j*M i j))) dd.
Proof. intros Ha LX HR D. exists (fun i j => dz a s s j (TT a) i). split. - intros i j Hi Hj. unfold dz. rewrite (zT a Ha). apply (run_ a N K X V Ha LX HR s s D); auto. lia.
 - set (f := fz a s s). exists f,(HH a-TT a). pose proof (T0 a Ha) as [t1 t2]. pose proof (sol_f a N K X V Ha LX HR s s D) as Sf. pose proof (I0 a Ha) as i0. pose proof (IT a Ha) as iT. pose proof (Phi_bon a N K X V Ha LX HR s D) as [Pn Pf]. assert (Ff: forall i, (i<11)%nat -> f (TT a) i = Phi a s i) by (intros; apply (Phi_f a N K X V Ha LX HR s s D D); auto).
   split. { split; [lra|]. split; [|split]. intros t Ht. apply Sf. lra. intros; now apply (f0 a s s). intros i Hi. rewrite Ff by auto. now apply Pf. }
   intro d. set (u := fun t k => som 8 (fun j => d j*dz a s s j t k)). assert (SV: solV f f u (-HH a) (HH a)).
   { intros t Ht k Hk. assert (Eg: forall r k, (k<11)%nat -> -HH a<r<HH a -> gz a s s r k = f r k). { intros r l Hl Hr. apply (uniB _ _ _ _ 0 (sol_g a N K X V Ha LX HR s s D) Sf i0); auto. intros m Hm. unfold f. rewrite (g0 a s s),(f0 a s s) by auto. reflexivity. }
     unfold u. rewrite L_som. apply (som_der 8 (fun t j => d j*dz a s s j t k)). intros j Hj. apply dsca. rewrite <- (L_ext2 (f t) (gz a s s t) (f t) (f t)) by (intros; try apply Eg; auto). apply (sol_d a N K X V Ha LX HR s s D j Hj t Ht k Hk). }
   assert (U0: forall k, (k<11)%nat -> u 0 k = ext s s d k). { intros k Hk. rewrite (ext_base s s d k Hk). unfold u. cbn [som]. rewrite !(d0 a s s) by auto. reflexivity. }
   exists u. split; [|split].
   + intros t Ht. apply SV. lra. + exact U0.
   + intros i Hi. assert (Bf: bonG (f 0)). { destruct (full_bon s (proj1 D)) as [p1 [p2 p3]]. unfold bonG,r3,r2,r1,X1,Y1,f. rewrite !(f0 a s s) by lia. auto. }
     rewrite (var_rel f u (-HH a) (HH a) 0 Sf SV i0 Bf) with (t := TT a) (i := i); auto.
     * rewrite (ext_ext2 (f (TT a)) (f (TT a)) (Phi a s) (Phi a s)); auto; try (intros; apply Ff; lia).
     * intros k Hk. rewrite U0 by auto. rewrite (ext_ext2 (f 0) (f 0) s s) by (auto; intros r Hr; unfold f; rewrite (f0 a s s) by lia; now apply full_lt). apply ext_ext; auto. intros r Hr. rewrite U0 by lia. symmetry. now apply ext_lt. Qed.
