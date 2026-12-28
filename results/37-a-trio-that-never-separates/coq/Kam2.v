(* LE THEOREME : pres d'un point fixe elliptique en forme normale, avec torsion, les departs au repos dont le mouvement reste borne pour toujours ne forment pas un ensemble negligeable. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List ClassicalChoice. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat Iter Tore Echelle Init Init2 Init3 Init4 Dioph Couv Petit Mauvais Mauvais2 Kam1. Import ListNotations. Open Scope R_scope.
(* une fonction de norme M varie au plus de M fois l'ecart des rayons *)
Lemma bd_lip D r F M l l' x : 0<=r -> @bd (Lam D) (cb D) r F M -> Rabs (F (l,x)-F (l',x))<=M*dist D l l'.
Proof. intros r0 [s [O [H [W [HW E]]]]]. pose proof (dist0 D l l') as d0. assert (T: forall s, @okl _ (cb D) s -> Rabs (evl s (l,x)-evl s (l',x))<=dist D l l'*wl r s).
 { clear -d0 r0. induction s as [|t s IH]; intro O. cbn. rewrite Rminus_eq_0,Rabs_R0. lra. unfold evl,wl. cbn [fold_right]. fold (evl s (l,x)) (evl s (l',x)) (wl r s). specialize (IH (fun u Hu => O u (or_intror Hu))). destruct (O t (or_introl eq_refl)) as [m [n [[m0 [_ Hm]] [[n0 [_ Hn]] E]]]]. specialize (Hm l l l'). specialize (Hn l l l'). rewrite Rmult_1_l in Hm,Hn.
   assert (p1: 0<=dist D l l'*Rabs (ta t l)) by (apply Rmult_le_pos; auto; apply Rabs_pos). assert (p2: 0<=dist D l l'*Rabs (tb t l)) by (apply Rmult_le_pos; auto; apply Rabs_pos).
   replace (ev t (l,x)+evl s (l,x)-(ev t (l',x)+evl s (l',x))) with ((ev t (l,x)-ev t (l',x))+(evl s (l,x)-evl s (l',x))) by ring. eapply Rle_trans. apply Rabs_triang. rewrite Rmult_plus_distr_l. apply Rplus_le_compat; auto.
   unfold ev. cbn [fst snd]. set (y := ph (tk t) x). replace (ta t l*cos y+tb t l*sin y-(ta t l'*cos y+tb t l'*sin y)) with ((ta t l-ta t l')*cos y+(tb t l-tb t l')*sin y) by ring. eapply Rle_trans. apply Rabs_triang. rewrite !Rabs_mult. assert (c1: Rabs (cos y)<=1) by (apply Rabs_le; apply COS_bound). assert (s1: Rabs (sin y)<=1) by (apply Rabs_le; apply SIN_bound). pose proof (Rabs_pos (ta t l-ta t l')). pose proof (Rabs_pos (tb t l-tb t l')).
   assert (Rabs (ta t l-ta t l')*Rabs (cos y)<=Rabs (ta t l-ta t l')*1) by (apply Rmult_le_compat_l; auto). assert (Rabs (tb t l-tb t l')*Rabs (sin y)<=Rabs (tb t l-tb t l')*1) by (apply Rmult_le_compat_l; auto). assert (e1: 1<=exp (r*nf (tk t))) by (apply exp1; apply Rmult_le_pos; auto; apply nf0).
   assert (Q: (m+n)*dist D l l'<=tm t*dist D l l') by (apply Rmult_le_compat_r; auto). assert (t0: 0<=tm t) by lra. assert (tm t*dist D l l'*1<=tm t*dist D l l'*exp (r*nf (tk t))) by (apply Rmult_le_compat_l; auto; now apply Rmult_le_pos). lra. }
 apply Rle_trans with (dist D l l'*W). 2:{ rewrite (Rmult_comm M). now apply Rmult_le_compat_l. } apply (ser_dom (fun n => evl (s n) (l,x)-evl (s n) (l',x)) (fun n => dist D l l'*wl r (s n))). intro n. now apply T. apply ser_moins; apply H. now apply ser_scal. Qed.
(* carres ouverts (x,y,h) : ]x,x+h[ x ]y,y+h[ ; recouvrir A par une suite de carres d'aire totale e *)
Definition recouvre (c:nat->R*R*R) (A:R*R->Prop) := (forall n, 0<=snd (c n)) /\ forall z, A z -> exists n, let '(x,y,h) := c n in x<fst z<x+h /\ y<snd z<y+h.
(* le mouvement : P mene d'une section a l'autre, puis le film se deroule a l'envers en miroir *)
Definition mir (X:vec) : vec := fun i => sig i*X i.
Definition repos (z:R*R) : vec := fun i => match i with 0%nat => fst z | 1%nat => snd z | _ => 0 end.
Definition reste (P:vec->nat->R) (eps:R) (z:R*R) := exists Y:nat->vec, (forall i, Y 0%nat i = repos z i) /\ forall n i, (i<4)%nat -> Rabs (Y n i)<=eps /\ P (mir (Y (S n))) i = sig i*P (Y n) i.
Section K.
Variables (al:R*R)(b bi:nat->nat->R)(q g:nat->nat->list mot)(rho:R)(Wq V:nat->R)(Wm Vm:R).
Hypotheses (Hbi:forall c c', (c<2)%nat -> (c'<2)%nat -> b c 0%nat*bi 0%nat c'+b c 1%nat*bi 1%nat c' = dl c c').
Hypotheses (r0:0<rho)(Hq:forall j, ser (fun n => wps rho (q j n)) (Wq j))(HWm:forall j, Wq j<=Wm)(Hg:forall j, ser (fun n => wps rho (g j n)) (V j))(HV:forall j, V j<=Vm)(H5:forall j, ord5 (g j)).
Hypothesis NF : forall j X, (j<4)%nat -> bv X rho -> val (q j) X = RR al b j X+val (g j) X.
Notation A1 := (A1 b).
Definition P (X:vec) (i:nat) : R := val (q i) X.
Section S.
Variables (gam s eps:R). Hypotheses (Hgam:0<gam)(Heps:0<eps).
Notation D := (DD al b s gam 3). Notation Cc := (Ccst b bi rho Wm Vm gam 3).
Hypotheses (Hs:0<s<=scst b bi rho Wm Vm gam 3)(He:s*(A1+1)<=eps)(Hc:2*(s*(Cc*s))<=1/8).
Lemma tores : exists T0:nat->Lam D*(R*R)->R, (forall l, reste P eps (s*T0 0%nat (l,(0,0)),s*T0 1%nat (l,(0,0)))) /\ forall l l', dist D l l'<=2*(Rabs (T0 0%nat (l,(0,0))-T0 0%nat (l',(0,0)))+Rabs (T0 1%nat (l,(0,0))-T0 1%nat (l',(0,0)))).
Proof. destruct (kam1 al b bi q g rho Wq V Wm Vm gam 3 Hbi r0 Hq HWm Hg HV H5 NF Hgam ltac:(lia) s Hs) as [T0 [T1 [H1 [H2 [H3 H4]]]]].
 pose proof (scst0 b bi q g rho Wq V Wm Vm gam 3 r0 Hq HWm Hg HV Hgam) as [c0 c1]. pose proof (A3 b) as a3. assert (s2: s*(A1+1)<=rho/2). { apply Rle_trans with (rho/(2*(A1+1))*(A1+1)). apply Rmult_le_compat_r. lra. eapply Rle_trans; [apply Hs|]. unfold scst. eapply Rle_trans; [apply Rmin_r|apply Rmin_l]. right. field. lra. }
 exists T0. split.
 - intro l. set (w := omL al b s D l). set (th := fun n:nat => (INR n*fst w,INR n*snd w)). exists (fun n i => s*at4 T0 (l,th n) i).
   assert (P0: forall i x, (i<4)%nat -> T0 i (l,ref (0,0) x) = sig i*T0 i (l,x)) by (intros i x Hi; apply (H4 i Hi)). assert (P1: forall i x, (i<4)%nat -> T1 i (l,ref w x) = sig i*T1 i (l,x)) by (intros i x Hi; apply (H4 i Hi)).
   assert (Pv: forall x j, (j<4)%nat -> P (fun i => s*at4 T0 (l,x) i) j = s*T1 j (l,x)). { intros x j Hj. unfold P. rewrite (val_sc s ltac:(lra) (q j) rho (Wq j)); auto. rewrite <- H3 by auto. reflexivity. intro i. apply (at4_all _ (fun z => Rabs (s*z)<=rho)). intros i' Hi'. rewrite Rabs_mult,(Rabs_right s) by lra. apply Rle_trans with (s*(A1+1)); [|lra]. apply Rmult_le_compat_l; [lra|auto]. rewrite Rmult_0_r,Rabs_R0. lra. }
   split.
   + intro i. unfold th. replace (INR 0*fst w) with 0 by (cbn; ring). replace (INR 0*snd w) with 0 by (cbn; ring). assert (Z: forall i, (i<4)%nat -> sig i = -1 -> T0 i (l,(0,0)) = 0). { intros j Hj Sj. pose proof (P0 j (0,0) Hj) as Q. rewrite Sj in Q. replace (ref (0,0) (0,0)) with (0,0) in Q by (unfold ref; cbn; f_equal; ring). lra. }
     destruct i as [|[|[|[|i]]]]; unfold at4; cbn [Nat.ltb Nat.leb repos fst snd]; auto; try (rewrite Z; [ring|lia|reflexivity]). ring.
   + intros n i Hi. split. rewrite at4_lt by auto. rewrite Rabs_mult,(Rabs_right s) by lra. apply Rle_trans with (s*(A1+1)); auto. apply Rmult_le_compat_l; [lra|auto].
     rewrite Pv by auto. assert (E: forall j, mir (fun i => s*at4 T0 (l,th (S n)) i) j = s*at4 T0 (l,ref w (th n)) j). { intro j. unfold mir,at4. destruct (j<?4)%nat eqn:Ej; [|ring]. apply Nat.ltb_lt in Ej. replace (ref w (th n)) with (ref (0,0) (th (S n))) by (unfold ref,th; rewrite S_INR; cbn; f_equal; ring). rewrite P0 by auto. ring. }
     unfold P. rewrite (val_ext (q i) _ _ E). fold (P (fun j => s*at4 T0 (l,ref w (th n)) j) i). rewrite Pv,P1 by auto. ring.
 - intros l l'. set (M := 2*(s*(Cc*s))) in *. assert (Dl: forall c, (c<2)%nat -> Rabs ((T0 c (l,(0,0))-rad D c l)-(T0 c (l',(0,0))-rad D c l'))<=1/8*dist D l l').
   { intros c Hc'. pose proof (bd_lip D (1/2) _ _ l l' (0,0) ltac:(lra) (H1 c ltac:(lia))) as Q. cbv beta in Q. assert (E: forall l, KK (rad D) (h0 D) c (l,(0,0)) = rad D c l). { intro l1. destruct c as [|[|c]]; try lia; cbn [KK]; unfold ev2,h0; cbn [fst snd co]; rewrite cos_0,sin_0; ring. } rewrite !E in Q. eapply Rle_trans; [exact Q|]. apply Rmult_le_compat_r; auto. apply dist0. }
   pose proof (Dl 0%nat ltac:(lia)) as d0. pose proof (Dl 1%nat ltac:(lia)) as d1. unfold rad in d0,d1. cbn [co] in d0,d1. unfold dist in *. set (x := fst (pr D l)-fst (pr D l')) in *. set (y := snd (pr D l)-snd (pr D l')) in *.
   set (u := T0 0%nat (l,(0,0))-T0 0%nat (l',(0,0))) in *. set (v := T0 1%nat (l,(0,0))-T0 1%nat (l',(0,0))) in *.
   assert (X: Rabs x<=Rabs u+1/8*(Rabs x+Rabs y)). { replace x with (u-((T0 0%nat (l,(0,0))-fst (pr D l))-(T0 0%nat (l',(0,0))-fst (pr D l')))) at 1 by (unfold u,x; ring). eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp. lra. }
   assert (Y: Rabs y<=Rabs v+1/8*(Rabs x+Rabs y)). { replace y with (v-((T0 1%nat (l,(0,0))-snd (pr D l))-(T0 1%nat (l',(0,0))-snd (pr D l')))) at 1 by (unfold v,y; ring). eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp. lra. }
   pose proof (Rabs_pos u). pose proof (Rabs_pos v). lra. Qed.
End S.
Theorem kam_final : forall eps, 0<eps -> exists c, 0<c /\ forall (C:nat->R*R*R) e, recouvre C (reste P eps) -> ser (fun n => snd (C n)*snd (C n)) e -> c<=e.
Proof. intros eps Heps. destruct (INR_unbounded (2*Bb b+3)) as [K0 HK0]. set (Kc := 1728*INR K0*Bi bi). pose proof (Bi1 b bi Hbi) as bi1. assert (Kc0: 0<=Kc) by (unfold Kc; repeat apply Rmult_le_pos; try lra; apply pos_INR).
 set (gam := /(4*(Kc+1))). assert (Hgam: 0<gam) by (unfold gam; apply Rinv_0_lt_compat; lra). assert (Kg: Kc*gam<=1/4). { unfold gam. apply Rmult_le_reg_r with (4*(Kc+1)). lra. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 set (Cc := Ccst b bi rho Wm Vm gam 3). pose proof (Ccst0 b bi q g rho Wq V Wm Vm gam 3 r0 Hq HWm Hg HV Hgam) as cc0. fold Cc in cc0. pose proof (scst0 b bi q g rho Wq V Wm Vm gam 3 r0 Hq HWm Hg HV Hgam) as [sc0 sc1]. pose proof (A3 b) as a3.
 set (s := Rmin (scst b bi rho Wm Vm gam 3) (Rmin (eps/(A1+1)) (/(16*(Cc+1))))). assert (s0: 0<s). { unfold s. apply Rmin_glb_lt; auto. apply Rmin_glb_lt. apply Rdiv_lt_0_compat; lra. apply Rinv_0_lt_compat. lra. }
 assert (s1: s<=scst b bi rho Wm Vm gam 3) by apply Rmin_l. assert (He: s*(A1+1)<=eps). { apply Rle_trans with (eps/(A1+1)*(A1+1)). apply Rmult_le_compat_r. lra. unfold s. eapply Rle_trans; [apply Rmin_r|apply Rmin_l]. right. field. lra. }
 assert (Hc: 2*(s*(Cc*s))<=1/8). { assert (Q: (Cc+1)*s<=1/16). { apply Rle_trans with ((Cc+1)*/(16*(Cc+1))). apply Rmult_le_compat_l. lra. unfold s. eapply Rle_trans; [apply Rmin_r|apply Rmin_r]. right. field. lra. } assert (0<=Cc*s) by (apply Rmult_le_pos; lra). assert (s*(Cc*s)<=1*(Cc*s)) by (apply Rmult_le_compat_r; lra). lra. }
 destruct (tores gam s eps Hgam (conj s0 s1) He Hc) as [T0 [Re Li]]. exists (3/400*(s*s)). assert (ss: 0<s*s) by now apply Rmult_lt_0_compat. split. lra.
 intros C e [Hp Hr] HC. set (D := DD al b s gam 3) in *.
 (* a chaque carre correspond un rectangle qui contient tous les rayons concernes *)
 assert (X: forall n, exists m:R*R, forall l:Lam D, (let '(x,y,h) := C n in x<s*T0 0%nat (l,(0,0))<x+h /\ y<s*T0 1%nat (l,(0,0))<y+h) -> Rabs (fst (pr D l)-fst m)<5*(snd (C n)/s) /\ Rabs (snd (pr D l)-snd m)<5*(snd (C n)/s)).
 { intro n. destruct (C n) as [[x y] h] eqn:En. cbn [snd]. destruct (Classical_Prop.classic (exists l:Lam D, x<s*T0 0%nat (l,(0,0))<x+h /\ y<s*T0 1%nat (l,(0,0))<y+h)) as [[l0 [a1 a2]]|N]; [|exists (0,0); intros l Hl; exfalso; apply N; now exists l]. exists (pr D l0). intros l [b1 b2]. assert (h0': 0<h) by lra.
   assert (F: forall u v z, z<s*u<z+h -> z<s*v<z+h -> Rabs (u-v)<=h/s). { intros u v z hu hv. apply Rmult_le_reg_l with s; auto. replace (s*(h/s)) with h by (field; lra). rewrite <- (Rabs_right s) at 1 by lra. rewrite <- Rabs_mult. apply Rabs_le. lra. }
   pose proof (F _ _ _ b1 a1) as f0. pose proof (F _ _ _ b2 a2) as f1. pose proof (Li l l0) as Q. unfold dist in Q. pose proof (Rabs_pos (fst (pr D l)-fst (pr D l0))). pose proof (Rabs_pos (snd (pr D l)-snd (pr D l0))). assert (0<h/s) by now apply Rdiv_lt_0_compat. lra. }
 apply choice in X as [m Hm]. set (R0 := fun n => let h := 5*(snd (C n)/s) in (fst (m n)-h,fst (m n)+h,snd (m n)-h,snd (m n)+h)).
 assert (PD: petit D (100/(s*s)*e)). { exists (fun n => [R0 n]). split.
   - intros z Hz. set (l := exist _ z Hz : Lam D). destruct (Hr _ (Re l)) as [n Hn]. exists n,(R0 n). split. now left. destruct (Hm n l Hn) as [k1 k2]. change (pr D l) with z in k1,k2. unfold R0,intr. apply Rabs_lt_between in k1,k2. lra.
   - exists (100/(s*s)*e). split; [|lra]. apply (ser_ext (fun n => 100/(s*s)*(snd (C n)*snd (C n)))); [|now apply ser_scal]. intro n. unfold arl,R0. cbn [fold_right ar]. specialize (Hp n). assert (0<=snd (C n)/s) by (apply Rmult_le_pos; [auto|apply Rlt_le,Rinv_0_lt_compat; auto]). rewrite !Rmax_right by lra. field. lra. }
 pose proof (mauvais b bi K0 Hbi ltac:(lra) al s gam ltac:(lra) Hgam) as PM. fold Kc in PM. fold D in PM.
 pose proof (petit_carre 1 1 1 _ _ _ _ Rlt_0_1 PD PM) as Z. assert (Z': 1*1<=100/(s*s)*e+Kc*gam). { apply Z. intros z h1 h2. destruct (Classical_Prop.classic (D z)) as [h|h]; auto. right. split; auto. unfold carre. lra. }
 apply Rmult_le_reg_l with (100/(s*s)). apply Rdiv_lt_0_compat; lra. replace (100/(s*s)*(3/400*(s*s))) with (3/4) by (field; lra). lra. Qed.
End K.
Print Assumptions kam_final.
