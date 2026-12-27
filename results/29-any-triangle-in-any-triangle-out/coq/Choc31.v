(* Contourner le choc triple : de tout triangle equilateral a son image par n'importe quelle rotation et n'importe quel changement de deux signes, pour moins cher que d'aller au choc et d'en revenir. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Relie31 Coupe31 Deck31 RotS31 Seg31 Tour31 Cert31 Iso31 Hopf31 Data31 Lagr31 Angle31 Equi31 Ech31. Open Scope R_scope.
Lemma o1 : 0<1. Proof. lra. Qed.
Lemma BZ_ : IZR BZ/10^9 = 9.7474. Proof. unfold BZ. lra. Qed.
Definition kap := 0.9995.
Lemma xiL : 2.439<=xi LL LL<=2.4392 /\ 9.7486<=kap*(4*xi LL LL).
Proof. destruct qL2 as [q0 Hq]. assert (E: xi LL LL = 112/156*(112/156)+2*(qL*qL)) by (unfold xi,LL,wa,wb,wc,wd,ptw; ring). rewrite E. unfold kap. split. lra. 
 destruct w3 as [E3 W]. replace (qL*qL) with (112/156*(112/156)/4*(1+2*sqrt 3+sqrt 3*sqrt 3)) by (unfold qL; field). rewrite E3. lra. Qed.
Lemma T1 : exists Mc, 0<=Mc /\ forall dl h psi, 0<=dl -> 0<=h -> 0<=psi<=4*PI -> aS dl h LL (gm 1 1 (rotS psi LL)) (kap*(4*xi LL LL)+Mc*(dl+h)).
Proof. destruct conn as [m1 [p1 K1_]]. destruct tour1 as [m2 [p2 K2]]. exists (m1+m2+m1). split. lra. intros dl h psi d0 h0 Hp. pose proof LL_relS as RL. pose proof EE_relS as RE.
 eapply aS_le. 2:{ eapply aS_tr. apply (K1_ dl h d0 h0). eapply aS_tr. apply (K2 dl h psi d0 h0 Hp). apply (aS_isoS (fun z => gm 1 1 (rotS psi z))). apply (isoS_c (gm 1 1) (rotS psi)). apply iso_gm; [lia|ring]. apply iso_rot. apply (aS_rev 1 1 1 o1 o1 o1); auto. exact (proj1 RE). }
 rewrite BZ_. destruct xiL as [_ X]. lra. Qed.
Lemma T2 : exists Mc, 0<=Mc /\ forall dl h psi, 0<=dl -> 0<=h -> -(4*PI)<=psi<=4*PI -> aS dl h LL (gm 1 1 (rotS psi LL)) (kap*(4*xi LL LL)+Mc*(dl+h)).
Proof. destruct T1 as [m [p K]]. exists m. split; auto. intros dl h psi d0 h0 Hp. pose proof LL_relS as RL. destruct (Rle_dec 0 psi) as [P|P]. apply K; auto; lra. pose proof (K dl h (-psi) d0 h0 ltac:(lra)) as Q. apply (aS_rev 1 1 1 o1 o1 o1) in Q; auto. 2:{ apply gm_relS; [lia|ring|now apply rotS_relS]. }
 apply (aS_isoS (fun z => rotS psi (gm 1 1 z))) in Q. 2:{ apply (isoS_c (rotS psi) (gm 1 1)). apply iso_rot. apply iso_gm; [lia|ring]. }
 eapply aS_ext; [| |exact Q].
 - eapply exS_t. apply rotS_ext. apply gm_inv; [lia|ring]. apply rotS_inv2.
 - apply exS_s. apply gm_rot; auto. ring. Qed.
(* tous les angles *)
Lemma mod8 psi : exists th, -(4*PI)<=th<=4*PI /\ forall z, relS z -> exS (rotS psi z) (rotS th z).
Proof. pose proof PI_RGT_0 as Pp. assert (A: exists t, -PI<=t<=PI /\ cos t = cos (psi/4) /\ sin t = sin (psi/4)).
 { pose proof (cs1 (psi/4)) as C. destruct (COS_bound (psi/4)) as [B1 B2]. pose proof (acos_bound (cos (psi/4))) as B. assert (E: sin (acos (cos (psi/4))) = sqrt ((sin (psi/4))^2)). { rewrite sin_acos by lra. f_equal. unfold Rsqr. lra. }
   destruct (Rle_dec 0 (sin (psi/4))) as [P|P].
   - exists (acos (cos (psi/4))). split. lra. split. now apply cos_acos. rewrite E. now apply sqrt_pow2.
   - exists (-acos (cos (psi/4))). split. lra. split. rewrite cos_neg. now apply cos_acos. rewrite sin_neg,E. replace (sin (psi/4)^2) with ((-sin (psi/4))^2) by ring. rewrite sqrt_pow2 by lra. ring. }
 destruct A as [t [Ht [c s]]]. exists (4*t). split. lra. intros z Rz. apply relS_w; try now apply rotS_relS. unfold exw. destruct (rotS_w psi z) as [-> [-> [-> ->]]]. destruct (rotS_w (4*t) z) as [-> [-> [-> ->]]]. replace (4*t/4) with t by field. rewrite c,s. auto. Qed.
Lemma gm_m e z : (e<3)%nat -> relS z -> exS (gm e (-1) z) (gm e 1 (rotS (4*PI) z)).
Proof. intros He Rz. apply relS_w. apply gm_relS; auto; ring. apply gm_relS; auto. ring. now apply rotS_relS. unfold exw. destruct (gm_w e (-1) z He) as [-> [-> [-> ->]]]. destruct (gm_w e 1 (rotS (4*PI) z) He) as [-> [-> [-> ->]]]. destruct (rotS_w (4*PI) z) as [-> [-> [-> ->]]]. replace (4*PI/4) with PI by field. rewrite cos_PI,sin_PI. destruct e as [|[|e]]; repeat split; ring. Qed.
Definition pm (s:R) := s = 1 \/ s = -1.
Lemma pm2 s : pm s -> s*s = 1. Proof. intros [->| ->]; ring. Qed.
Lemma T3 : exists Mc, 0<=Mc /\ forall dl h s psi, 0<=dl -> 0<=h -> pm s -> aS dl h LL (gm 1 s (rotS psi LL)) (kap*(4*xi LL LL)+Mc*(dl+h)).
Proof. destruct T2 as [m [p K]]. exists m. split; auto. pose proof LL_relS as RL. assert (A: forall dl h psi, 0<=dl -> 0<=h -> aS dl h LL (gm 1 1 (rotS psi LL)) (kap*(4*xi LL LL)+m*(dl+h))).
 { intros dl h psi d0 h0. destruct (mod8 psi) as [th [Ht E]]. eapply aS_ext; [apply exS_r| |apply (K dl h th d0 h0 Ht)]. apply gm_ext. lia. apply exS_s. now apply E. }
 intros dl h s psi d0 h0 [->| ->]. now apply A. eapply aS_ext; [apply exS_r| |apply (A dl h (4*PI+psi) d0 h0)]. apply exS_s. eapply exS_t. apply gm_m. lia. now apply rotS_relS. apply gm_ext. lia. apply rotS_rotS. Qed.
(* les trois faces voisines, par la permutation circulaire *)
Lemma cycL : exists phi, exS (cyc LL) (rotS phi LL).
Proof. pose proof LL_relS as RL. destruct qL2 as [q0 _]. destruct (cyc_nio LL) as [a [b c]]. destruct w3 as [E3 W].
 assert (N: Nw LL = -(2*(112/156)*qL) /\ rh LL = 2*(112/156)*qL /\ io LL = -(2*(112/156)*qL)).
 { unfold Nw,rh,io,LL,wa,wb,wc,wd,ptw. split; [|split; ring]. assert (Q: 2*(qL*qL) = 112/156*(112/156)+2*(112/156)*qL). { unfold qL. replace (2*(112/156*(1+sqrt 3)/2*(112/156*(1+sqrt 3)/2))) with (112/156*(112/156)/2*(1+2*sqrt 3+sqrt 3*sqrt 3)) by field. rewrite E3. field. } replace ((112/156)^2+0^2-qL^2-(-qL)^2) with (112/156*(112/156)-2*(qL*qL)) by ring. rewrite Q. ring. }
 destruct N as [n1 [n2 n3]]. apply hopf; auto. now apply cyc_relS. lra. lra. lra. Qed.
Lemma cycT e f s0 : (e<3)%nat -> (f<3)%nat -> s0*s0 = 1 -> pm s0 -> (forall s z, s*s = 1 -> relS z -> exS (cyc (gm e s z)) (gm f (s0*s) (cyc z))) ->
 (exists Mc, 0<=Mc /\ forall dl h s psi, 0<=dl -> 0<=h -> pm s -> aS dl h LL (gm e s (rotS psi LL)) (kap*(4*xi LL LL)+Mc*(dl+h))) -> exists Mc, 0<=Mc /\ forall dl h s psi, 0<=dl -> 0<=h -> pm s -> aS dl h LL (gm f s (rotS psi LL)) (kap*(4*xi LL LL)+Mc*(dl+h)).
Proof. intros He Hf S0 P0 HC [m [p K]]. exists m. split; auto. intros dl h s psi d0 h0 Hs. pose proof LL_relS as RL. destruct cycL as [phi Ep]. assert (Hs': pm (s0*s)). { destruct P0 as [->| ->]; destruct Hs as [->| ->]; [left|right|right|left]; ring. }
 pose proof (K dl h (s0*s) psi d0 h0 Hs') as Q. apply (aS_isoS (fun z => rotS (-phi) (cyc z))) in Q. 2:{ apply (isoS_c (rotS (-phi)) cyc). apply iso_rot. apply iso_cyc. }
 eapply aS_ext; [| |exact Q].
 - eapply exS_t. apply rotS_ext. exact Ep. apply rotS_inv.
 - eapply exS_t. apply rotS_ext. apply HC. now apply pm2. now apply rotS_relS. replace (s0*(s0*s)) with s by (rewrite <- Rmult_assoc,S0; ring). eapply exS_t. apply rotS_ext. apply gm_ext; auto. eapply exS_t. now apply cyc_rot. apply rotS_ext. exact Ep.
   eapply exS_t. apply exS_s. apply gm_rot; auto. now apply pm2. apply rotS_relS. now apply rotS_relS. apply gm_ext; auto. eapply exS_t. apply rotS_rotS. eapply exS_t. apply rotS_rotS. replace (-phi+psi+phi) with psi by ring. apply exS_r. Qed.
Lemma T4 e : (e<3)%nat -> exists Mc, 0<=Mc /\ forall dl h s psi, 0<=dl -> 0<=h -> pm s -> aS dl h LL (gm e s (rotS psi LL)) (kap*(4*xi LL LL)+Mc*(dl+h)).
Proof. assert (C0: exists Mc, 0<=Mc /\ forall dl h s psi, 0<=dl -> 0<=h -> pm s -> aS dl h LL (gm 0 s (rotS psi LL)) (kap*(4*xi LL LL)+Mc*(dl+h))).
 { apply (cycT 1 0 1); try lia; try ring. now left. intros s z s2 Rz. replace (1*s) with s by ring. now apply cyc_gm1. exact T3. }
 intro He. destruct e as [|[|[|e]]]; [exact C0|exact T3| |lia]. apply (cycT 0 2 (-1)); try lia; try ring. now right. intros s z s2 Rz. replace (-1*s) with (-s) by ring. now apply cyc_gm0. exact C0. Qed.
(* tout triangle equilateral de la meme famille de signes, a toute echelle *)
Definition mL := 2*(112/156)*qL.
Lemma mL0 : 0<mL. Proof. unfold mL. destruct qL2 as [q _]. lra. Qed.
Theorem choc_L e : (e<3)%nat -> exists Mc, 0<=Mc /\ forall dl h s psi m E, 0<=dl -> 0<=h -> pm s -> relS E -> 0<m -> Nw E = -m -> rh E = m -> io E = -m -> aS dl h E (gm e s (rotS psi E)) (kap*(4*xi E E)+Mc*(dl/m+h*m^3)).
Proof. intro He. destruct (T4 e He) as [m0_ [p K]]. pose proof mL0 as l0. pose proof LL_relS as RL. exists (m0_*(mL+/mL^3)). assert (il: 0</mL^3) by (apply Rinv_0_lt_compat; now apply pow_lt). split. apply Rmult_le_pos; lra. intros dl h s psi m E d0 h0 Hs RE Hm H1 H2 H3.
 destruct (cyc_nio LL) as [_ _]. destruct w3 as [E3 W3_]. assert (N: Nw LL = -mL /\ rh LL = mL /\ io LL = -mL).
 { unfold Nw,rh,io,LL,wa,wb,wc,wd,ptw,mL. split; [|split; ring]. assert (Q: 2*(qL*qL) = 112/156*(112/156)+2*(112/156)*qL). { unfold qL. replace (2*(112/156*(1+sqrt 3)/2*(112/156*(1+sqrt 3)/2))) with (112/156*(112/156)/2*(1+2*sqrt 3+sqrt 3*sqrt 3)) by field. rewrite E3. field. } replace ((112/156)^2+0^2-qL^2-(-qL)^2) with (112/156*(112/156)-2*(qL*qL)) by ring. rewrite Q. ring. }
 destruct N as [n1 [n2 n3]]. set (g := m/mL). assert (g0: 0<g) by now apply Rdiv_lt_0_compat. set (c := g^2). assert (c0: 0<c) by now apply pow_lt. assert (Sc: sqrt c = g) by (unfold c; apply sqrt_pow2; lra).
 assert (RcL: relS (echS c LL)) by now apply echS_relS. destruct (echS_nio c LL ltac:(lra)) as [e1 [e2 e3]]. rewrite Sc in e1,e2,e3.
 assert (G: g*mL = m) by (unfold g; field; lra). destruct (hopf E (echS c LL) RE RcL) as [phi Ep]. rewrite H1,e1,n1. lra. rewrite H2,e2,n2. lra. rewrite H3,e3,n3. lra.
 pose proof (K (dl/c) (h*c) s psi ltac:(apply Rmult_le_pos; [auto|left; now apply Rinv_0_lt_compat]) ltac:(apply Rmult_le_pos; lra) Hs) as Q.
 apply (aS_ech c) in Q; auto. 2:{ apply gm_relS; auto. now apply pm2. now apply rotS_relS. } replace (c*(dl/c)) with dl in Q by (field; lra). replace (h*c/c) with h in Q by (field; lra). apply (aS_rotS 1 1 1 phi) in Q.
 assert (XE: xi E E = g*xi LL LL). { rewrite (xi_ext E E (rotS phi (echS c LL)) (rotS phi (echS c LL)) (proj2 Ep) (proj2 Ep)). rewrite rotS_xi,echS_xi,Sc. reflexivity. }
 eapply aS_ext; [apply exS_s; exact Ep| |eapply aS_le; [|exact Q]].
 - apply exS_s. eapply exS_t. apply gm_ext; auto. apply rotS_ext. exact Ep. eapply exS_t. apply gm_ext; auto. eapply exS_t. apply rotS_rotS. rewrite Rplus_comm. apply exS_s. apply rotS_rotS. eapply exS_t. apply gm_rot; auto. now apply pm2. now apply rotS_relS. apply rotS_ext.
   assert (RgL: relS (gm e s (rotS psi LL))) by (apply gm_relS; auto; [now apply pm2|now apply rotS_relS]). apply relS_w. apply gm_relS; auto. now apply pm2. now apply rotS_relS. now apply echS_relS. unfold exw. destruct (gm_w e s (rotS psi (echS c LL)) He) as [-> [-> [-> ->]]]. destruct (echS_w c (gm e s (rotS psi LL))) as [-> [-> [-> ->]]]. destruct (gm_w e s (rotS psi LL) He) as [-> [-> [-> ->]]]. destruct (rotS_w psi (echS c LL)) as [-> [-> [-> ->]]]. destruct (rotS_w psi LL) as [-> [-> [-> ->]]]. destruct (echS_w c LL) as [-> [-> [-> ->]]]. destruct e as [|[|e]]; repeat split; ring.
 - rewrite Sc,XE. replace (g*(kap*(4*xi LL LL)+m0_*(dl/c+h*c))) with (kap*(4*(g*xi LL LL))+m0_*(g*(dl/c)+h*(g*c))) by ring. apply Rplus_le_compat_l. rewrite Rmult_assoc. apply Rmult_le_compat_l; auto.
   replace (g*(dl/c)) with (mL*(dl/m)). 2:{ unfold c. rewrite <- G. field. split; lra. } replace (g*c) with (/mL^3*m^3). 2:{ unfold c. rewrite <- G. field. lra. }
   assert (Y1: 0<=dl/m) by (apply Rmult_le_pos; [auto|left; now apply Rinv_0_lt_compat]). assert (Y2: 0<=h*m^3) by (apply Rmult_le_pos; [auto|left; now apply pow_lt]). assert (0<=mL*(h*m^3)) by (apply Rmult_le_pos; lra). assert (0<=/mL^3*(dl/m)) by (apply Rmult_le_pos; lra). lra. Qed.
