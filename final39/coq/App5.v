(* La question 5 pour l'application reelle : les vingt developpements calcules, le test, et l'adherence des departs fermes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat Echelle Init Init2 Init3 Kam1 Kam2 An Germ CosAn Norm Mots Grando Etape Etape2 Lineaire Base Forme Forme2 Dev Uni Fin4. Import ListNotations. Open Scope R_scope.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Long2 Orb2 Geo2 Nomb2 Exist2 Dep2 Etats2 Inv2 Rel2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pas3b Pas3ok Chaine3 Fin3 Serie Alg Subst Subst2 An Germ FlotA FlotB Racine Arr Arr2 Arr3 Depart3 Vol Temps Carte4 Verif3 Fin3 Serie Kam1 Kam2 Norm NormB Mots Grando Etape Lineaire Base Forme Forme2 Dev Uni Fin4 Kamap Polar Juge JugeP Theo Reel Theo2 Carte5. 
Require Import Carte6 Kam5. Import ListNotations. Open Scope R_scope.
Section K.
Variable v : nat->nat->nat->R. Variable P : vec->vec.
Hypotheses (dA:detr (lA v)<>0)(dD:detr (lD v)<>0)(dAU:detr (mmr (lA v) (UU v))<>0)(dCU:detr (mmr (lC v) (UU v))<>0)(p1:0<L1 v)(p2:0<L2 v)(ps:0<=dsc Rplus Rminus Rmult IZR (gr v)).
Hypothesis HPr : forall i, (i<4)%nat -> EQ 4 (fun X => lr (P X) i) (fun X => lr (lp v X) i+pw 2 (cq2 v i) (lr X)+pw 3 (cq3 v i) (lr X))%C.
Hypotheses (N2:nr v 2%nat)(N3:nr v 3%nat)(N4:nr v 4%nat)(HA:AnV P)(Db:bR v 0%nat 0%nat*bR v 1%nat 1%nat-bR v 0%nat 1%nat*bR v 1%nat 0%nat<>0).
Theorem kam_P5 : exists e rho, 0<rho /\ forall eps, 0<eps<=rho -> exists c, 0<c /\ forall (Cv:nat->R*R*R) t, recouvre Cv (adh (perio (Pe v P e) eps)) -> ser (fun n => snd (Cv n)*snd (Cv n)) t -> c<=t.
Proof. destruct (ordre4 v P dA dD dAU dCU p1 p2 ps HPr N2 N3 N4 HA) as [e E]. exists e. destruct (cs1 v p1 p2) as [e1 [e2 _]]. destruct (angle _ _ e1) as [t1 [c1' s1']]. destruct (angle _ _ e2) as [t2 [c2' s2']]. set (al := (2*t1,2*t2)).
 pose proof (RR_dev v al t1 t2 c1' s1' c2' s2' eq_refl) as ER. set (D := fun j X => Pe v P e X j-RR al (bk v) j X).
 assert (Dz: forall j, (j<2)%nat -> OO 5 (fun X => zz (fun i => D i X) j)). { intros j Hj. apply (OO_ext' 5 (fun X => zz (Pe v P e X) j-zz (fun i => RR al (bk v) i X) j)%C). intro X. unfold D. now rewrite zz_moins. apply (EQ_trans 5 _ (fun X => (uR v j*zz X j+pw 3 (ro3 v j) (zz X))%C)). exact (E j Hj). apply EQ_sym. now apply ER. }
 assert (D5: forall j, (j<4)%nat -> OO 5 (fun X => RtoC (D j X))). { intros j Hj. assert (Q: exists i, (i<2)%nat /\ (forall X, D j X = fst (zz (fun i => D i X) i) \/ D j X = snd (zz (fun i => D i X) i))) by (destruct j as [|[|[|[|j]]]]; try lia; [exists 0%nat|exists 1%nat|exists 0%nat|exists 1%nat]; (split; [lia|intro X; unfold zz; cbn [fst snd]; auto])).
  destruct Q as [i [Hi Q]]. destruct (Dz i Hi) as [M [r [m0 [r0 H]]]]. exists M,r. split; auto. split; auto. intros t X Ht B. rewrite Cmod_R. eapply Rle_trans; [|exact (H t X Ht B)]. destruct (mod_fs (zz (fun i => D i X) i)) as [a b]. destruct (Q X) as [-> | ->]; auto. }
 assert (DA: forall j, An (D j)) by (intro j; apply An_minus; [exact (proj1 (proj1 (AnV_Pe v P HA e) j))|apply An_RR]).
 destruct (ordre5 _ (DA 0%nat) (D5 0%nat ltac:(lia))) as [r0 [g0 [V0 [a0 [b0 [o0 h0]]]]]]. destruct (ordre5 _ (DA 1%nat) (D5 1%nat ltac:(lia))) as [r1 [g1 [V1 [a1 [b1 [o1 h1]]]]]]. destruct (ordre5 _ (DA 2%nat) (D5 2%nat ltac:(lia))) as [r2 [g2 [V2 [a2 [b2 [o2 h2]]]]]]. destruct (ordre5 _ (DA 3%nat) (D5 3%nat ltac:(lia))) as [r3 [g3 [V3 [a3 [b3 [o3 h3]]]]]].
 assert (PA: forall j, exists r s W, 0<r /\ ser (fun n => wps r (s n)) W /\ forall X, bv (tr X) r -> val s X = Pe v P e X j) by (intro j; apply (serie4 (fun X => Pe v P e X j)); [exact (proj1 (proj1 (AnV_Pe v P HA e) j))|reflexivity]).
 destruct (PA 0%nat) as [R0' [q0 [w0 [A0 [B0 H0]]]]]. destruct (PA 1%nat) as [R1' [q1 [w1 [A1' [B1 H1]]]]]. destruct (PA 2%nat) as [R2' [q2' [w2 [A2 [B2 H2]]]]]. destruct (PA 3%nat) as [R3' [q3' [w3 [A3' [B3 H3]]]]].
 set (rho := Rmin (Rmin (Rmin r0 r1) (Rmin r2 r3)) (Rmin (Rmin R0' R1') (Rmin R2' R3'))). assert (rp: 0<rho) by (unfold rho; repeat apply Rmin_glb_lt; auto).
 assert (l0: rho<=r0 /\ rho<=r1 /\ rho<=r2 /\ rho<=r3 /\ rho<=R0' /\ rho<=R1' /\ rho<=R2' /\ rho<=R3'). { unfold rho. pose proof (Rmin_l (Rmin (Rmin r0 r1) (Rmin r2 r3)) (Rmin (Rmin R0' R1') (Rmin R2' R3'))). pose proof (Rmin_r (Rmin (Rmin r0 r1) (Rmin r2 r3)) (Rmin (Rmin R0' R1') (Rmin R2' R3'))).
   pose proof (Rmin_l (Rmin r0 r1) (Rmin r2 r3)). pose proof (Rmin_r (Rmin r0 r1) (Rmin r2 r3)). pose proof (Rmin_l r0 r1). pose proof (Rmin_r r0 r1). pose proof (Rmin_l r2 r3). pose proof (Rmin_r r2 r3). pose proof (Rmin_l (Rmin R0' R1') (Rmin R2' R3')). pose proof (Rmin_r (Rmin R0' R1') (Rmin R2' R3')). pose proof (Rmin_l R0' R1'). pose proof (Rmin_r R0' R1'). pose proof (Rmin_l R2' R3'). pose proof (Rmin_r R2' R3'). repeat split; lra. }
 destruct l0 as [l0 [l1 [l2 [l3 [m0 [m1 [m2 m3]]]]]]]. exists rho. split; auto. intros eps [ep el].
 destruct (petit_rayon g0 r0 rho V0 (conj rp l0) b0) as [V0' b0']. destruct (petit_rayon g1 r1 rho V1 (conj rp l1) b1) as [V1' b1']. destruct (petit_rayon g2 r2 rho V2 (conj rp l2) b2) as [V2' b2']. destruct (petit_rayon g3 r3 rho V3 (conj rp l3) b3) as [V3' b3'].
 destruct (petit_rayon q0 R0' rho w0 (conj rp m0) B0) as [w0' B0']. destruct (petit_rayon q1 R1' rho w1 (conj rp m1) B1) as [w1' B1']. destruct (petit_rayon q2' R2' rho w2 (conj rp m2) B2) as [w2' B2']. destruct (petit_rayon q3' R3' rho w3 (conj rp m3) B3) as [w3' B3'].
 set (vide := fun _:nat => @nil mot). assert (Ev: ser (fun n => wps rho (vide n)) 0). { match goal with |- ser ?f _ => apply (ser_val f (f 0%nat)); [apply (ser_un f); reflexivity|reflexivity] end. }
 set (qq := fun j => match j with 0 => q0 | 1 => q1 | 2 => q2' | 3 => q3' | _ => vide end%nat). set (gg := fun j => match j with 0 => g0 | 1 => g1 | 2 => g2 | 3 => g3 | _ => vide end%nat).
 set (Wq := fun j => match j with 0%nat => w0' | 1%nat => w1' | 2%nat => w2' | 3%nat => w3' | _ => 0 end). set (Vq := fun j => match j with 0%nat => V0' | 1%nat => V1' | 2%nat => V2' | 3%nat => V3' | _ => 0 end).
 assert (wp: forall s W, ser (fun n => wps rho (s n)) W -> 0<=W) by (intros s W H; eapply ser_pos; [|exact H]; intro; apply wps0; lra).
 pose proof (wp _ _ b0'). pose proof (wp _ _ b1'). pose proof (wp _ _ b2'). pose proof (wp _ _ b3'). pose proof (wp _ _ B0'). pose proof (wp _ _ B1'). pose proof (wp _ _ B2'). pose proof (wp _ _ B3').
 set (dt := bk v 0%nat 0%nat*bk v 1%nat 1%nat-bk v 0%nat 1%nat*bk v 1%nat 0%nat). assert (dn: dt<>0). { unfold dt,bk. intro Q. apply Db. lra. }
 set (bi := fun c k => match c,k with 0%nat,0%nat => bk v 1%nat 1%nat/dt | 0%nat,_ => -bk v 0%nat 1%nat/dt | _,0%nat => -bk v 1%nat 0%nat/dt | _,_ => bk v 0%nat 0%nat/dt end).
 destruct (kam_final5 al (bk v) bi qq gg rho Wq Vq (w0'+w1'+w2'+w3') (V0'+V1'+V2'+V3')) with (eps := eps) as [c [c0 Hc]]; auto.
 - intros c c' Hc Hc'. destruct c as [|[|c]]; destruct c' as [|[|c']]; try lia; unfold bi,dl; cbn [Nat.eqb]; unfold dt in *; field; exact dn.
 - intro j. destruct j as [|[|[|[|j]]]]; assumption.
 - intro j. destruct j as [|[|[|[|j]]]]; cbn [Wq]; lra.
 - intro j. destruct j as [|[|[|[|j]]]]; assumption.
 - intro j. destruct j as [|[|[|[|j]]]]; cbn [Vq]; lra.
 - intro j. destruct j as [|[|[|[|j]]]]; try assumption. intros n t It. destruct It.
 - intros j X Hj B. assert (BT: forall r, rho<=r -> bv (tr X) r) by (intros r Hr; apply (bv_le _ rho); auto; apply tr_bv; auto; lra). assert (BB: forall r, rho<=r -> bv X r) by (intros r Hr; now apply (bv_le _ rho)).
   destruct j as [|[|[|[|j]]]]; try lia; cbn [qq gg]; [rewrite H0,<- h0|rewrite H1,<- h1|rewrite H2,<- h2|rewrite H3,<- h3]; auto; unfold D; ring.
 - exists c. split; auto. intros Cv t [R1 R2] Hs. apply (Hc Cv t); auto. split; auto. intros z Hz. apply R2. intros d_ Hd_. destruct (Hz d_ Hd_) as [z' [[N_ [Y [N1_ [Y0 [YN_ HY]]]]] HD_]]. exists z'. split; auto. exists N_,Y. split; auto. split; auto. split; auto. intros n i Hi. destruct (HY n i Hi) as [y1 y2]. split; auto.
   assert (Bt: forall Z, (forall i, (i<4)%nat -> Rabs (Z i)<=eps) -> forall r, rho<=r -> bv (tr Z) r). { intros Z HZ r Hr k. unfold tr. destruct (Nat.ltb_spec k 4) as [kl|kl]. specialize (HZ k kl). lra. rewrite Rabs_R0. lra. }
   assert (V4: forall Z, (forall i, (i<4)%nat -> Rabs (Z i)<=eps) -> val (qq i) Z = Pe v P e Z i). { intros Z HZ. destruct i as [|[|[|[|i]]]]; try lia; cbn [qq]; [apply H0|apply H1|apply H2|apply H3]; now apply Bt. }
   unfold Kam2.P in y2. rewrite !V4 in y2; auto. intros k Hk. exact (proj1 (HY n k Hk)). intros k Hk. unfold mir. rewrite Rabs_mult. pose proof (proj1 (HY (S n) k Hk)). assert (sg: Rabs (Etat.sig k) = 1). { unfold Etat.sig. destruct (k<?2)%nat; unfold Rabs; destruct (Rcase_abs _); lra. } rewrite sg. lra. Qed.
End K.
Theorem kam_dir5 (P:vec->vec)(v:nat->nat->nat->R)(V:nat->nat->nat->ob) : AnV P -> (forall X, P (tr X) = P X) -> (forall i m, (i<4)%nat -> (m<20)%nat -> J3 (fun s => P (ray m s) i) (Jt 0 (v 1%nat i m) (v 2%nat i m) (v 3%nat i m))) ->
 (forall k i m, NormB.ro (v k i m) (V k i m)) -> juge V = true ->
 exists e rho, 0<rho /\ bili (Phie v e) /\ bili (Psie v e) /\ forall eps, 0<eps<=rho -> exists c, 0<c /\ forall (Cv:nat->R*R*R) t, recouvre Cv (adh (perio (Pe v P e) eps)) -> ser (fun n => snd (Cv n)*snd (Cv n)) t -> c<=t.
Proof. intros HA HT HJ HV T. destruct (juge_ok v V HV T) as [[a1 [a2 [a3 [a4 [a5 [a6 a7]]]]]] [b2 [b3 [b4 b5]]]]. destruct (kam_P5 v P a1 a2 a3 a4 a5 a6 a7 (dev_dir P v HA HT HJ) b2 b3 b4 HA b5) as [e [rho [r0 H]]]. exists e,rho. split; auto. split. apply bili_Phie; auto. split; auto. apply bili_Psie; auto. Qed.
Section D.
Variables (Q:R->vec)(T:R)(p pT:vec). Hypothesis O : orbite etat_0 Q T p pT. Hypothesis HTl : T = duree lpas.
Variables (r:R)(z:vec->R->vec)(y:vec->vec)(w:vec->R->vec)(b:vec->vec)(eta e':R).
Hypotheses (r0:0<r)(e0:0<eta)(e1:0<e')(Hy:forall i, (i<11)%nat -> An (fun X => y X i))(Hy0:forall i, (i<11)%nat -> y z0 i = full pT i)(Hb:forall i, (i<13)%nat -> An (fun X => b X i))(Hb0:forall i, (i<13)%nat -> b z0 i = bas pT i).
Hypothesis H : forall X, bv X r -> (solB (z X) (-eta) (T+eta) /\ (forall i, (i<11)%nat -> z X 0 i = full (st p X) i) /\ (forall i, (i<11)%nat -> z X T i = y X i) /\ forall u i, 0<=u<=T -> (i<11)%nat -> Rabs (z X u i-Q u i)<=1) /\
  (forall t, -e'<t<31/32+e' -> forall i, (i<13)%nat -> is_derive (fun t => w X t i) t (cfin (w X t) i)) /\ (forall i, (i<13)%nat -> w X 0 i = wi (y X) i) /\ (forall i, (i<13)%nat -> w X (31/32) i = b X i) /\ (forall u i, 0<=u<=31/32 -> (i<13)%nat -> Rabs (w X u i-bas pT i)<=1).
Variables (sF:etat2)(DF:list dirv)(B:list (list bo))(N' K':nat).
Hypotheses (HW:wf sF)(HM:mene etat_0 sF lpas)(HC:okC etat_0 L20 lpas sF DF)(HB:forall m, (m<20)%nat -> fin3 N' K' sF (nth m DF D0) = Some (nth m B [])).
Hypothesis HJ : juge (tabV B) = true.
Theorem applique5 : exists v e rho, 0<rho /\ bili (Phie v e) /\ bili (Psie v e) /\ forall eps, 0<eps<=rho -> exists c, 0<c /\ forall (Cv:nat->R*R*R) t, recouvre Cv (adh (perio (Pe v (Pp b) e) eps)) -> ser (fun n => snd (Cv n)*snd (Cv n)) t -> c<=t.
Proof. destruct (fini _ (fun _ => Jt 0 0 0 0) 20 (une Q T p pT O HTl r z y w b eta e' r0 e0 e1 H sF DF B N' K' HW HM HC HB)) as [a Ha]. exists (jv3 a). apply (kam_dir5 (Pp b) (jv3 a) (tabV B)); auto.
 - exact (Pp_an Q T p pT O b Hb Hb0).
 - exact (Pp_tr b).
 - intros i m Hi Hm. exact (proj2 (Ha m Hm) i Hi).
 - intros k i m. unfold tabV. destruct (Nat.ltb_spec i 4) as [Hi|]; [|exact I]. destruct (Nat.ltb_spec m 20) as [Hm|]; [|exact I]. cbn [andb]. destruct (proj1 (Ha m Hm) i Hi) as [h1 [h2 h3]]. destruct k as [|[|[|[|k]]]]; try exact I; [exact h1|exact h2|exact h3]. Qed.
End D.
Print Assumptions applique5.
