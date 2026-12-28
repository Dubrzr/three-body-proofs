(* Stabilite lineaire en coordonnees relatives : tous les multiplicateurs sont sur le cercle. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Geo2 Alg2 Nomb2 Red2. Import ListNotations. Open Scope R_scope.
Section Stab.
Variables (Q:R->vec)(T:R)(p pT:vec)(D:mat).
Hypotheses (T0:0<T)(SQ:forall A B, solB Q A B)(QP:forall t i, (i<11)%nat -> Q (t+(T+T)) i = Q t i)(Q0:forall i, (i<11)%nat -> Q 0 i = full p i)(QT:forall i, (i<11)%nat -> Q T i = full pT i)(QR:forall t i, (i<11)%nat -> Q (-t) i = trv (Q t) i).
Hypotheses (Np:net p)(NT:net pT)(Rp:forall i, (4<=i<8)%nat -> p i = 0)(RT:forall i, (4<=i<8)%nat -> pT i = 0).
Definition sol_ (u:R->vec) := (forall A B, solV Q Q u A B) /\ (forall i, (i<11)%nat -> u 0 i = ext p p (u 0) i).
Hypothesis HD : forall u, sol_ u -> forall i, (i<8)%nat -> u T i = ap D (u 0) i.
Notation e := (eE (full p) (full pT) D).
Notation f_ g := (g R Rplus Rminus Rmult fcR e) (only parsing).
Lemma fp i : (4<=i<8)%nat -> full p i = 0. Proof. intro H. rewrite full_lt by lia. now apply Rp. Qed.
Lemma fT i : (4<=i<8)%nat -> full pT i = 0. Proof. intro H. rewrite full_lt by lia. now apply RT. Qed.
Lemma sol_t : sol_ (fun t => tourne (Q t)).
Proof. split. intros. now apply sol_tourne. intros i Hi. cas i 11%nat; try lia; cbn [tourne ext]; try reflexivity; unfold pen,X1,Y1; cbn [tourne]; rewrite !Q0 by lia; cbn [full]; change R0 with 0; ring. Qed.
Lemma sol_T : sol_ (fun t => F (Q t)).
Proof. split. intros. now apply sol_temps. intros i Hi. assert (Z: forall k, (4<=k<8)%nat -> Q 0 k = 0) by (intros k Hk; rewrite Q0 by lia; now apply fp). cas i 11%nat; try lia; cbn [F ext]; try reflexivity; unfold pen,s3,s2,s1,X1,Y1,U1,V1,facR; cbn [F]; rewrite ?(Z 4%nat ltac:(lia)),?(Z 5%nat ltac:(lia)),?(Z 6%nat ltac:(lia)),?(Z 7%nat ltac:(lia)); ring. Qed.
Lemma H1 i : (i<8)%nat -> ap D (tourne (full p)) i = tourne (full pT) i.
Proof. intro Hi. pose proof (HD _ sol_t i Hi) as h. cbv beta in h. transitivity (tourne (Q T) i). rewrite h. apply ap_ext; auto. intros j Hj. cas j 8%nat; try lia; cbn [tourne]; rewrite Q0 by lia; reflexivity. cas i 8%nat; try lia; cbn [tourne]; rewrite QT by lia; reflexivity. Qed.
Lemma H2 i : (i<8)%nat -> ap D (F (full p)) i = F (full pT) i.
Proof. intro Hi. pose proof (HD _ sol_T i Hi) as h. cbv beta in h. transitivity (F (Q T) i). rewrite h. apply ap_ext; auto. intros j Hj. apply F_ext. intros; symmetry; now apply Q0. now apply F_ext. Qed.
(* solution renversee *)
Lemma sol_r u : sol_ u -> sol_ (fun t => trv (u (-t))).
Proof. intros [S E]. split. - intros A B. apply (solV_base (fun t => trv (Q (-t))) Q). intros t _ i Hi. rewrite <- QR by auto. now rewrite Ropp_involutive. pose proof (solV_trv Q u (-B) (-A) (S _ _)) as K. rewrite !Ropp_involutive in K. exact K.
 - intros i Hi. rewrite Ropp_0. cas i 11%nat; try lia; cbn [trv ext]; try reflexivity; rewrite E by lia; reflexivity. Qed.
Lemma arriere u : sol_ u -> forall i, (i<8)%nat -> u (-T) i = trv (ap D (trv (u 0))) i.
Proof. intros S i Hi. rewrite <- (trv_trv (u (-T)) i). pose proof (HD _ (sol_r u S)) as h. cbv beta in h. rewrite Ropp_0 in h. cas i 8%nat; try lia; cbn [trv]; rewrite <- h by lia; reflexivity. Qed.
Lemma av u i : sol_ u -> (i<8)%nat -> u T i = Pp D (u 0) i+Rr D (u 0) i.
Proof. intros S Hi. rewrite (HD u S i Hi). unfold ap,Pp,Rr. cbn [som]. ring. Qed.
Lemma ar u i : sol_ u -> (i<8)%nat -> u (-T) i = if Nat.ltb i 4 then Pp D (u 0) i-Rr D (u 0) i else Rr D (u 0) i-Pp D (u 0) i.
Proof. intros S Hi. rewrite (arriere u S i Hi). cas i 8%nat; try lia; cbn [trv Nat.ltb Nat.leb]; unfold ap,Pp,Rr; cbn [som trv]; ring. Qed.
(* constantes : nulles pour un multiplicateur autre que 1 *)
Lemma nul a b x y : ~(a = 1 /\ b = 0) -> x = a*x-b*y -> y = b*x+a*y -> x = 0 /\ y = 0.
Proof. intros N H K. assert (P: 0<(a-1)^2+b^2). { pose proof (pow2_ge_0 (a-1)). pose proof (pow2_ge_0 b). destruct (Req_dec b 0) as [B|B]. - destruct (Req_dec a 1) as [A|A]; [exfalso; auto|]. assert (0<(a-1)^2) by (apply pow2_gt_0; lra). lra. - assert (0<b^2) by (now apply pow2_gt_0). lra. }
 split; apply Rmult_eq_reg_l with ((a-1)^2+b^2); try lra.
 - transitivity ((a-1)*((a*x-b*y)-x)+b*((b*x+a*y)-y)). ring. rewrite <- H,<- K. ring. - transitivity ((a-1)*((b*x+a*y)-y)-b*((a*x-b*y)-x)). ring. rewrite <- H,<- K. ring. Qed.
Section Mult.
Variables (a b:R)(u v:R->vec).
Hypotheses (Su:sol_ u)(Sv:sol_ v)(Ru:forall t i, (i<11)%nat -> u (t+(T+T)) i = a*u t i-b*v t i)(Rv:forall t i, (i<11)%nat -> v (t+(T+T)) i = b*u t i+a*v t i).
Hypothesis N1 : ~(a = 1 /\ b = 0).
Lemma lin_cst (g:vec->vec->R) : (forall x x' d d', (forall i, (i<11)%nat -> x i = x' i) -> (forall i, (i<11)%nat -> d i = d' i) -> g x d = g x' d') -> (forall x d d' r s, g x (fun k => r*d k+s*d' k) = r*g x d+s*g x d') ->
 (forall w, sol_ w -> g (Q 0) (w 0) = g (Q (0+(T+T))) (w (0+(T+T)))) -> g (Q 0) (u 0) = 0 /\ g (Q 0) (v 0) = 0.
Proof. intros E L C. apply (nul a b); auto.
 - rewrite (C u Su) at 1. rewrite (E _ (Q 0) _ (fun k => a*u 0 k+(-b)*v 0 k)). rewrite L. ring. intros; now apply QP. intros i Hi. rewrite Ru by auto. ring.
 - rewrite (C v Sv) at 1. rewrite (E _ (Q 0) _ (fun k => b*u 0 k+a*v 0 k)). rewrite L. ring. intros; now apply QP. intros i Hi. rewrite Rv by auto. ring. Qed.
Lemma C_En : dEn (Q 0) (u 0) = 0 /\ dEn (Q 0) (v 0) = 0.
Proof. apply (lin_cst dEn). - intros x x' d d' Hx Hd. unfold dEn,U1,V1. rewrite !Hx,!Hd by lia. reflexivity. - intros. unfold dEn,U1,V1. ring. - intros w [Sw _]. apply (dEn_cst Q w (-1) (T+T+1)); auto; lra. Qed.
Lemma C_Lq : dLq (Q 0) (u 0) = 0 /\ dLq (Q 0) (v 0) = 0.
Proof. apply (lin_cst dLq). - intros x x' d d' Hx Hd. unfold dLq,X1,Y1,U1,V1. rewrite !Hx,!Hd by lia. reflexivity. - intros. unfold dLq,X1,Y1,U1,V1. ring. - intros w [Sw _]. apply (dLq_cst Q w (-1) (T+T+1)); auto; lra. Qed.
(* en complexes : (l-1) P = (l+1) R pour les positions, (l+1) P = (l-1) R pour les vitesses *)
Lemma rel i : (i<8)%nat -> if Nat.ltb i 4 then (a-1)*Pp D (u 0) i-b*Pp D (v 0) i = (a+1)*Rr D (u 0) i-b*Rr D (v 0) i /\ (a-1)*Pp D (v 0) i+b*Pp D (u 0) i = (a+1)*Rr D (v 0) i+b*Rr D (u 0) i
 else (a+1)*Pp D (u 0) i-b*Pp D (v 0) i = (a-1)*Rr D (u 0) i-b*Rr D (v 0) i /\ (a+1)*Pp D (v 0) i+b*Pp D (u 0) i = (a-1)*Rr D (v 0) i+b*Rr D (u 0) i.
Proof. intro Hi. pose proof (Ru (-T) i ltac:(lia)) as h. pose proof (Rv (-T) i ltac:(lia)) as k. replace (-T+(T+T)) with T in h,k by ring. rewrite !av,!ar in h,k by auto. destruct (Nat.ltb i 4); split; lra. Qed.
End Mult.
Lemma V_p d : (forall i, (i<11)%nat -> d i = ext p p d i) -> dEn (Q 0) d = 0 -> vv0 R Rplus Rmult fcR e*d 0%nat+vv1 R Rplus Rmult fcR e*d 1%nat+vv2 R Rplus Rmult fcR e*d 2%nat+vv3 R Rplus Rmult fcR e*d 3%nat = 0.
Proof. intros E H. pose proof (E 8%nat ltac:(lia)) as h8. pose proof (E 9%nat ltac:(lia)) as h9. pose proof (E 10%nat ltac:(lia)) as h10. cbn [ext] in h8,h9,h10. destruct (full_bon p Np) as [[g3 _] [[g2 _] [g1 _]]].
 unfold dEn,U1,V1 in H. assert (Z: forall k, (4<=k<8)%nat -> Q 0 k = 0) by (intros k Hk; rewrite Q0 by lia; now apply fp). rewrite ?(Z 4%nat ltac:(lia)),?(Z 5%nat ltac:(lia)),?(Z 6%nat ltac:(lia)),?(Z 7%nat ltac:(lia)) in H.
 assert (H': 10*d 8%nat+8*d 9%nat+15*d 10%nat = 0) by lra. rewrite h8,h9,h10 in H'. unfold pen,X1,Y1 in H'. set (g := full p 8%nat) in *. set (g' := full p 9%nat) in *. set (g'' := full p 10%nat) in *.
 assert (P3: forall g X, 0<g -> g*g*(g*g)/(g+g)*(X+X) = g*(g*g)*X) by (intros; field; lra). match goal with |- ?l = 0 => cut (-l = 0); [intro K; rewrite <- (Ropp_involutive l),K; apply Ropp_0|] end. rewrite <- H'. unfold vv0,vv1,vv2,vv3,fX,fY,cu,fcR. cbn [eE Nat.add Nat.ltb Nat.leb]. fold g g' g''. change (full p 0%nat) with (p 0%nat). change (full p 1%nat) with (p 1%nat). change (full p 2%nat) with (p 2%nat). change (full p 3%nat) with (p 3%nat). replace (-(g*g*(g*g)/(g+g))*(p 0%nat+p 0%nat)) with (-(g*(g*g)*p 0%nat)) by (rewrite <- P3 by auto; ring). replace (-(g*g*(g*g)/(g+g))*(p 1%nat+p 1%nat)) with (-(g*(g*g)*p 1%nat)) by (rewrite <- P3 by auto; ring).
 replace (-(g'*g'*(g'*g')/(g'+g'))*(p 2%nat+p 2%nat)) with (-(g'*(g'*g')*p 2%nat)) by (rewrite <- P3 by auto; ring). replace (-(g'*g'*(g'*g')/(g'+g'))*(p 3%nat+p 3%nat)) with (-(g'*(g'*g')*p 3%nat)) by (rewrite <- P3 by auto; ring).
 replace (-(g''*g''*(g''*g'')/(g''+g''))*(p 0%nat+p 2%nat+(p 0%nat+p 2%nat))) with (-(g''*(g''*g'')*(p 0%nat+p 2%nat))) by (rewrite <- P3 by auto; ring). replace (-(g''*g''*(g''*g'')/(g''+g''))*(p 1%nat+p 3%nat+(p 1%nat+p 3%nat))) with (-(g''*(g''*g'')*(p 1%nat+p 3%nat))) by (rewrite <- P3 by auto; ring).
 ring. Qed.
Lemma L_p d : dLq (Q 0) d = 0 -> l0 R Rplus fcR e 0*d 4%nat+l1 R Rplus fcR e 0*d 5%nat+l2 R Rplus fcR e 0*d 6%nat+l3 R Rplus fcR e 0*d 7%nat = 0.
Proof. intro H. unfold dLq,X1,Y1,U1,V1 in H. assert (Z: forall k, (4<=k<8)%nat -> Q 0 k = 0) by (intros k Hk; rewrite Q0 by lia; now apply fp). rewrite ?(Z 4%nat ltac:(lia)),?(Z 5%nat ltac:(lia)),?(Z 6%nat ltac:(lia)),?(Z 7%nat ltac:(lia)) in H. rewrite (Q0 0%nat),(Q0 1%nat),(Q0 2%nat),(Q0 3%nat) in H by lia.
 rewrite <- H. unfold l0,l1,l2,l3,fX,fY,fcR. cbn [eE Nat.add Nat.ltb Nat.leb]. ring. Qed.
End Stab.
(* ---- conclusion ---- *)
Definition signes (e:nat->R) := forall k, (k<15)%nat -> 0<eR e (nth k sgnes (Va 0)).
Lemma Cp (a b x y:R) : Cmult (a,b) (x,y) = (a*x-b*y,a*y+b*x). Proof. reflexivity. Qed.
Lemma Cq (A0 A1 x x' y y':R) : Cplus (Cmult (RtoC A0) (x,x')) (Cmult (RtoC A1) (y,y')) = (x*A0+y*A1,x'*A0+y'*A1). Proof. unfold Cplus,Cmult,RtoC. cbn [fst snd]. f_equal; ring. Qed.
Lemma C0 (x y:R) : (x,y) = RtoC 0 -> x = 0 /\ y = 0. Proof. unfold RtoC. intro H. injection H. auto. Qed.
Lemma pj_lin e r (h k g l:nat->R) s t s' t' : (forall i, (i<4)%nat -> s*h i-t*k i = s'*g i-t'*l i) -> s*pj R Rminus Rmult fcR e r h-t*pj R Rminus Rmult fcR e r k = s'*pj R Rminus Rmult fcR e r g-t'*pj R Rminus Rmult fcR e r l.
Proof. intro H. pose proof (H 0%nat ltac:(lia)) as h0. pose proof (H 1%nat ltac:(lia)) as h1. pose proof (H 3%nat ltac:(lia)) as h3. destruct r as [|r]; unfold pj; set (z := jt0 R fcR e).
 - transitivity ((s*h 0%nat-t*k 0%nat)*e 11%nat-(s*h 1%nat-t*k 1%nat)*z). ring. rewrite h0,h1. ring. - transitivity ((s*h 0%nat-t*k 0%nat)*e 13%nat-(s*h 3%nat-t*k 3%nat)*z). ring. rewrite h0,h3. ring. Qed.
Lemma pa_lin e r (h k g l:nat->R) s t s' t' : (forall i, (4<=i<8)%nat -> s*h i-t*k i = s'*g i-t'*l i) -> s*pa R Rplus Rminus Rmult fcR e r h-t*pa R Rplus Rminus Rmult fcR e r k = s'*pa R Rplus Rminus Rmult fcR e r g-t'*pa R Rplus Rminus Rmult fcR e r l.
Proof. intro H. pose proof (H 4%nat ltac:(lia)) as h4. pose proof (H 5%nat ltac:(lia)) as h5. pose proof (H 6%nat ltac:(lia)) as h6. pose proof (H 7%nat ltac:(lia)) as h7. destruct r as [|r]; unfold pa; set (z0 := ac0 R Rplus Rminus Rmult fcR e 11); set (z1 := ac1 R Rplus Rminus Rmult fcR e 11); set (z2 := ac2 R Rplus Rminus Rmult fcR e 11); set (z3 := ac3 R Rplus Rminus Rmult fcR e 11).
 - transitivity ((s*h 4%nat-t*k 4%nat)*z2-(s*h 6%nat-t*k 6%nat)*z0). ring. rewrite h4,h6. ring. - transitivity ((s*h 5%nat-t*k 5%nat)*z3-(s*h 7%nat-t*k 7%nat)*z1). ring. rewrite h5,h7. ring. Qed.
Section Fin.
Variables (Q:R->vec)(T:R)(p pT:vec)(D:mat).
Hypotheses (T0:0<T)(SQ:forall A B, solB Q A B)(QP:forall t i, (i<11)%nat -> Q (t+(T+T)) i = Q t i)(Q0:forall i, (i<11)%nat -> Q 0 i = full p i)(QT:forall i, (i<11)%nat -> Q T i = full pT i)(QR:forall t i, (i<11)%nat -> Q (-t) i = trv (Q t) i).
Hypotheses (Np:net p)(NT:net pT)(Rp:forall i, (4<=i<8)%nat -> p i = 0)(RT:forall i, (4<=i<8)%nat -> pT i = 0).
Hypothesis HD : forall u, sol_ Q p u -> forall i, (i<8)%nat -> u T i = ap D (u 0) i.
Hypothesis SG : signes (eE (full p) (full pT) D).
Notation e := (eE (full p) (full pT) D).
Notation A_ := (cxA (full p) (full pT) D). Notation B_ := (cxB (full p) (full pT) D). Notation C_ := (cxC (full p) (full pT) D). Notation D_ := (cxD (full p) (full pT) D).
Definition K0 := k0 (A_ 0 0)%nat (A_ 0 1)%nat (A_ 1 0)%nat (A_ 1 1)%nat (D_ 0 0)%nat (D_ 0 1)%nat (D_ 1 0)%nat (D_ 1 1)%nat.
Definition K2 := k2 (B_ 0 0)%nat (B_ 0 1)%nat (B_ 1 0)%nat (B_ 1 1)%nat (C_ 0 0)%nat (C_ 0 1)%nat (C_ 1 0)%nat (C_ 1 1)%nat.
Definition K1 := k1 (A_ 0 0)%nat (A_ 0 1)%nat (A_ 1 0)%nat (A_ 1 1)%nat (B_ 0 0)%nat (B_ 0 1)%nat (B_ 1 0)%nat (B_ 1 1)%nat (C_ 0 0)%nat (C_ 0 1)%nat (C_ 1 0)%nat (C_ 1 1)%nat (D_ 0 0)%nat (D_ 0 1)%nat (D_ 1 0)%nat (D_ 1 1)%nat.
Lemma s1 : 0<IZR (-1)*l3 R Rplus fcR e 11. Proof. exact (SG 0%nat ltac:(lia)). Qed. Lemma s2_ : 0<IZR (-1)*full p 2%nat. Proof. exact (SG 1%nat ltac:(lia)). Qed. Lemma s3_ : 0<IZR (-1)*full p 1%nat. Proof. exact (SG 2%nat ltac:(lia)). Qed.
Lemma s4 : 0<IZR (-1)*vv2 R Rplus Rmult fcR e. Proof. exact (SG 3%nat ltac:(lia)). Qed. Lemma s5 : 0<ac1 R Rplus Rminus Rmult fcR e 0. Proof. exact (SG 4%nat ltac:(lia)). Qed. Lemma s6 : 0<l0 R Rplus fcR e 0. Proof. exact (SG 5%nat ltac:(lia)). Qed.
Lemma s7 : 0<ac0 R Rplus Rminus Rmult fcR e 11. Proof. exact (SG 6%nat ltac:(lia)). Qed. Lemma s8 : 0<IZR (-1)*full pT 2%nat. Proof. exact (SG 7%nat ltac:(lia)). Qed.
Definition dD := dt2 (D_ 0 0)%nat (D_ 0 1)%nat (D_ 1 0)%nat (D_ 1 1)%nat. Lemma s9 : 0<dD*dD. Proof. exact (SG 8%nat ltac:(lia)). Qed.
Lemma s10 : 0<K0*K2. Proof. exact (SG 9%nat ltac:(lia)). Qed. Lemma s11_ : 0<IZR (-1)*(K1*K2). Proof. exact (SG 10%nat ltac:(lia)). Qed.
Definition po n d := K2*(IZR (n*n)*K2+IZR (n*d)*K1+IZR (d*d)*K0).
Lemma s12_ : 0<po 2673 17327. Proof. exact (SG 11%nat ltac:(lia)). Qed. Lemma s13 : 0<IZR (-1)*po 2674 17326. Proof. exact (SG 12%nat ltac:(lia)). Qed. Lemma s14 : 0<IZR (-1)*po 14010 5990. Proof. exact (SG 13%nat ltac:(lia)). Qed. Lemma s15 : 0<po 14011 5989. Proof. exact (SG 14%nat ltac:(lia)). Qed.
Lemma po_ n d : IZR d<>0 -> K2*(K2*(IZR n/IZR d)^2+K1*(IZR n/IZR d)+K0) = po n d/(IZR d)^2. Proof. intro H. unfold po. rewrite !mult_IZR. field. auto. Qed.
Theorem multiplicateurs : exists c1 c2, -7327/10000 < c1 < -7326/10000 /\ 4010/10000 < c2 < 4011/10000 /\ forall a b u v, sol_ Q p u -> sol_ Q p v ->
 (forall t i, (i<11)%nat -> u (t+(T+T)) i = a*u t i-b*v t i) -> (forall t i, (i<11)%nat -> v (t+(T+T)) i = b*u t i+a*v t i) -> ~(forall i, (i<8)%nat -> u 0 i = 0 /\ v 0 i = 0) ->
 (a = 1 /\ b = 0) \/ (a^2+b^2 = 1 /\ (a = c1 \/ a = c2)).
Proof. assert (d2: forall x, IZR x<>0 -> 0<(IZR x)^2) by (intros; now apply pow2_gt_0). pose proof s11_ as w11. pose proof s12_ as w12. pose proof s13 as w13. pose proof s14 as w14. pose proof s15 as w15.
 assert (Pp_: forall n d, IZR d<>0 -> 0<po n d -> 0<K2*(K2*(IZR n/IZR d)^2+K1*(IZR n/IZR d)+K0)) by (intros; rewrite po_ by auto; apply Rdiv_lt_0_compat; auto).
 assert (Pn_: forall n d, IZR d<>0 -> 0<IZR (-1)*po n d -> K2*(K2*(IZR n/IZR d)^2+K1*(IZR n/IZR d)+K0)<0). { intros n d Hd H. rewrite po_ by auto. assert (0<(-po n d)/(IZR d)^2) by (apply Rdiv_lt_0_compat; auto; lra). unfold Rdiv in *. lra. }
 destruct (racines K0 K1 K2 (2673/17327) (2674/17326) (14010/5990) (14011/5989) s10 ltac:(lra) ltac:(lra) ltac:(lra) (Pp_ 2673%Z 17327%Z ltac:(lra) w12) (Pn_ 2674%Z 17326%Z ltac:(lra) w13) (Pn_ 14010%Z 5990%Z ltac:(lra) w14) (Pp_ 14011%Z 5989%Z ltac:(lra) w15)) as [s [t [Bs [Bt [s0 Rac]]]]].
 assert (Mo: forall x y, 0<x -> x<y -> (x-1)/(x+1)<(y-1)/(y+1)). { intros x y X0 XY. apply Rminus_lt_0. replace ((y-1)/(y+1)-(x-1)/(x+1)) with (2*(y-x)/((y+1)*(x+1))) by (field; lra). apply Rdiv_lt_0_compat. lra. apply Rmult_lt_0_compat; lra. }
 exists ((s-1)/(s+1)),((t-1)/(t+1)). split. { pose proof (Mo (2673/17327) s ltac:(lra) ltac:(lra)). pose proof (Mo s (2674/17326) ltac:(lra) ltac:(lra)). lra. } split. { pose proof (Mo (14010/5990) t ltac:(lra) ltac:(lra)). pose proof (Mo t (14011/5989) ltac:(lra) ltac:(lra)). lra. }
 intros a b u v Su Sv Ru Rv NZ. destruct (Req_dec a 1) as [A1|A1]; [destruct (Req_dec b 0) as [B1|B1]; [now left|]|]; right.
 all: assert (N1: ~(a = 1 /\ b = 0)) by tauto; destruct (C_En Q T p T0 SQ QP a b u v Su Sv Ru Rv N1) as [Eu Ev]; destruct (C_Lq Q T p T0 SQ QP a b u v Su Sv Ru Rv N1) as [Lu Lv].
 all: pose proof (V_p Q p pT D Q0 Np Rp (u 0) (proj2 Su) Eu) as Vu; pose proof (V_p Q p pT D Q0 Np Rp (v 0) (proj2 Sv) Ev) as Vv; pose proof (L_p Q p pT D Q0 Rp (u 0) Lu) as Mu; pose proof (L_p Q p pT D Q0 Rp (v 0) Lv) as Mv.
 all: pose proof (H1 Q T p pT D SQ Q0 QT HD) as h1; pose proof (H2 Q T p pT D SQ Q0 QT Rp HD) as h2; pose proof (fp p Rp) as z0; pose proof (fT pT RT) as zT.
 all: assert (n1: full p 2%nat<>0) by (pose proof s2_; lra); assert (n2: vv2 R Rplus Rmult fcR e<>0) by (pose proof s4; lra); assert (n3: F (full p) 5%nat<>0) by (change (ac1 R Rplus Rminus Rmult fcR e 0<>0); pose proof s5; lra); assert (n4: l0 R Rplus fcR e 0<>0) by (pose proof s6; lra).
 all: destruct (red (full p) (full pT) D z0 h1 h2 n1 n2 n3 n4 (u 0) Vu Mu) as [al [be [a1 [a2 [b1 [b2 [Du Zu]]]]]]]; destruct (red (full p) (full pT) D z0 h1 h2 n1 n2 n3 n4 (v 0) Vv Mv) as [al' [be' [a1' [a2' [b1' [b2' [Dv Zv]]]]]]].
 all: pose proof (rel Q T p D QR HD a b u v Su Sv Ru Rv) as RL.
 all: assert (LJ: forall r, (a-1)*pj R Rminus Rmult fcR e r (Pp D (u 0))-b*pj R Rminus Rmult fcR e r (Pp D (v 0)) = (a+1)*pj R Rminus Rmult fcR e r (Rr D (u 0))-b*pj R Rminus Rmult fcR e r (Rr D (v 0)) /\ (a-1)*pj R Rminus Rmult fcR e r (Pp D (v 0))-(-b)*pj R Rminus Rmult fcR e r (Pp D (u 0)) = (a+1)*pj R Rminus Rmult fcR e r (Rr D (v 0))-(-b)*pj R Rminus Rmult fcR e r (Rr D (u 0)))
  by (intro r; split; apply pj_lin; intros i Hi; pose proof (RL i ltac:(lia)) as h; replace (Nat.ltb i 4) with true in h by (symmetry; apply Nat.ltb_lt; lia); destruct h; lra).
 all: assert (LA: forall r, (a+1)*pa R Rplus Rminus Rmult fcR e r (Pp D (u 0))-b*pa R Rplus Rminus Rmult fcR e r (Pp D (v 0)) = (a-1)*pa R Rplus Rminus Rmult fcR e r (Rr D (u 0))-b*pa R Rplus Rminus Rmult fcR e r (Rr D (v 0)) /\ (a+1)*pa R Rplus Rminus Rmult fcR e r (Pp D (v 0))-(-b)*pa R Rplus Rminus Rmult fcR e r (Pp D (u 0)) = (a-1)*pa R Rplus Rminus Rmult fcR e r (Rr D (v 0))-(-b)*pa R Rplus Rminus Rmult fcR e r (Rr D (u 0)))
  by (intro r; split; apply pa_lin; intros i Hi; pose proof (RL i ltac:(lia)) as h; replace (Nat.ltb i 4) with false in h by (symmetry; apply Nat.ltb_ge; lia); destruct h; lra).
 all: pose proof (fun r => pjP (full p) (full pT) D zT r (Pp D (u 0)) al a1 a2 (fun i Hi => proj1 (Du i Hi))) as Pu; pose proof (fun r => pjP (full p) (full pT) D zT r (Pp D (v 0)) al' a1' a2' (fun i Hi => proj1 (Dv i Hi))) as Pv; pose proof (fun r => pjR (full p) (full pT) D zT r (Rr D (u 0)) be b1 b2 (fun i Hi => proj2 (Du i Hi))) as Uu; pose proof (fun r => pjR (full p) (full pT) D zT r (Rr D (v 0)) be' b1' b2' (fun i Hi => proj2 (Dv i Hi))) as Uv.
 all: assert (EJ: forall r, (Cmult (a-1,b) (Cplus (Cmult (RtoC (A_ r 0%nat)) (a1,a1')) (Cmult (RtoC (A_ r 1%nat)) (a2,a2'))) = Cmult (a+1,b) (Cplus (Cmult (RtoC (B_ r 0%nat)) (b1,b1')) (Cmult (RtoC (B_ r 1%nat)) (b2,b2')))))
  by (intro r; destruct (LJ r) as [l1_ l2_]; rewrite (proj1 (Pu r)),(proj1 (Pv r)),(proj1 (Uu r)),(proj1 (Uv r)) in l1_,l2_; rewrite !Cq,!Cp; f_equal; lra).
 all: assert (EA: forall r, (Cmult (a+1,b) (Cplus (Cmult (RtoC (C_ r 0%nat)) (a1,a1')) (Cmult (RtoC (C_ r 1%nat)) (a2,a2'))) = Cmult (a-1,b) (Cplus (Cmult (RtoC (D_ r 0%nat)) (b1,b1')) (Cmult (RtoC (D_ r 1%nat)) (b2,b2')))))
  by (intro r; destruct (LA r) as [l1_ l2_]; rewrite (proj2 (Pu r)),(proj2 (Pv r)),(proj2 (Uu r)),(proj2 (Uv r)) in l1_,l2_; rewrite !Cq,!Cp; f_equal; lra).
 all: assert (Hde: (a-1,b) <> RtoC 0) by (intro h; apply C0 in h; apply N1; split; lra).
 all: assert (dDn: dt2 (D_ 0 0)%nat (D_ 0 1)%nat (D_ 1 0)%nat (D_ 1 1)%nat <> 0) by (pose proof s9 as h; unfold dD in h; intro h0; rewrite h0 in h; lra).
 all: destruct (noyau _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (EJ 0%nat) (EJ 1%nat) (EA 0%nat) (EA 1%nat) dDn Hde) as [[z1 [z2 [z3 z4]]]|QQ].
 all: try (destruct (Rac _ _ QQ) as [h|h]; [destruct (cercle a b s s0 h)|destruct (cercle a b t ltac:(lra) h)]; auto).
 all: exfalso; apply C0 in z1; apply C0 in z2; apply C0 in z3; apply C0 in z4; destruct z1 as [z1 z1']; destruct z2 as [z2 z2']; destruct z3 as [z3 z3']; destruct z4 as [z4 z4'].
 all: assert (T2: full pT 2%nat<>0) by (pose proof s8; lra); assert (T4: F (full pT) 4%nat<>0) by (change (ac0 R Rplus Rminus Rmult fcR e 11<>0); pose proof s7; lra).
 all: assert (al = 0 /\ al' = 0) as [az az'] by (pose proof (RL 3%nat ltac:(lia)) as h; cbn [Nat.ltb Nat.leb] in h; destruct (Du 3%nat ltac:(lia)) as [p1 p2]; destruct (Dv 3%nat ltac:(lia)) as [p3 p4]; rewrite p1,p2,p3,p4,z1,z2,z3,z4,z1',z2',z3',z4' in h; assert (y3: F (full pT) 3%nat = 0) by (apply zT; lia); rewrite y3 in h; change (tourne (full pT) 3%nat) with (full pT 2%nat) in h; destruct h as [h h']; apply (nul a b); auto; apply Rmult_eq_reg_r with (full pT 2%nat); auto; lra).
 all: assert (be = 0 /\ be' = 0) as [bz bz'] by (pose proof (RL 4%nat ltac:(lia)) as h; cbn [Nat.ltb Nat.leb] in h; destruct (Du 4%nat ltac:(lia)) as [p1 p2]; destruct (Dv 4%nat ltac:(lia)) as [p3 p4]; rewrite p1,p2,p3,p4,z1,z2,z3,z4,z1',z2',z3',z4' in h; assert (y3: tourne (full pT) 4%nat = 0) by (cbn [tourne]; rewrite zT by lia; ring); rewrite y3 in h; destruct h as [h h']; apply (nul a b); auto; apply Rmult_eq_reg_r with (F (full pT) 4%nat); auto; lra).
 all: apply NZ; intros i Hi; split; [now apply Zu|now apply Zv]. Qed.
End Fin.
