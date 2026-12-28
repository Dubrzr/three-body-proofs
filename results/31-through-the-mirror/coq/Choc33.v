(* Contourner le choc triple en changeant de sens : de tout triangle equilateral a son image dans un miroir, tournee d'un angle quelconque.
   Face opposee : toujours moins cher que d'aller au choc et d'en revenir.  Face voisine : moins cher vers l'un au moins des deux releves opposes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Relie31 Coupe31 Deck31 RotS31 Seg31 Tour31 Cert31 Iso31 Hopf31 Signe31 Pli31 Data31 Lagr31 Angle31 Equi31 Ech31 Choc31 Comp31 Classe31 Data33 Lagr33 Angle33. Open Scope R_scope.
Notation aS := (atteintS 1 1 1).
(* l'oppose du spineur *)
Lemma neg_w z : wa (neg z) = -wa z /\ wb (neg z) = -wb z /\ wc (neg z) = -wc z /\ wd (neg z) = -wd z.
Proof. unfold neg. destruct (gm_w 2 (-1) (gm 2 1 z) ltac:(lia)) as [-> [-> [-> ->]]]. destruct (gm_w 2 1 z ltac:(lia)) as [-> [-> [-> ->]]]. repeat split; ring. Qed.
Lemma iso_neg : isoS neg. Proof. apply (isoS_c (gm 2 (-1)) (gm 2 1)); apply iso_gm; try lia; ring. Qed.
Lemma neg_ext x y : exS x y -> exS (neg x) (neg y). Proof. intro H. unfold neg. apply gm_ext; [lia|]. apply gm_ext; [lia|auto]. Qed.
Lemma neg_neg z : relS z -> exS (neg (neg z)) z.
Proof. intro R. apply relS_w; auto. now apply neg_relS,neg_relS. unfold exw. destruct (neg_w (neg z)) as [-> [-> [-> ->]]]. destruct (neg_w z) as [-> [-> [-> ->]]]. repeat split; ring. Qed.
Lemma neg_rot z : relS z -> exS (neg z) (rotS (4*PI) z).
Proof. intro R. apply relS_w. now apply neg_relS. now apply rotS_relS. unfold exw. destruct (neg_w z) as [-> [-> [-> ->]]]. destruct (rotS_w (4*PI) z) as [-> [-> [-> ->]]]. replace (4*PI/4) with PI by field. rewrite cos_PI,sin_PI. repeat split; ring. Qed.
Lemma neg_com F z : relS z -> relS (F z) -> relS (F (neg z)) -> (forall x, wa (F x) = 0 -> True) -> exw (F (neg z)) (neg (F z)) -> exS (F (neg z)) (neg (F z)).
Proof. intros _ R1_ R2 _ E. apply relS_w; auto. now apply neg_relS. Qed.
Lemma neg_ech c z : 0<c -> relS z -> exS (echS c (neg z)) (neg (echS c z)).
Proof. intros Hc R. apply relS_w. apply echS_relS; auto. now apply neg_relS. apply neg_relS. now apply echS_relS. unfold exw. destruct (echS_w c (neg z)) as [-> [-> [-> ->]]]. destruct (neg_w (echS c z)) as [-> [-> [-> ->]]]. destruct (echS_w c z) as [-> [-> [-> ->]]]. destruct (neg_w z) as [-> [-> [-> ->]]]. repeat split; ring. Qed.
Lemma neg_cyc z : relS z -> exS (cyc (neg z)) (neg (cyc z)).
Proof. intro R. apply relS_w. apply cyc_relS. now apply neg_relS. apply neg_relS. now apply cyc_relS. unfold exw. destruct (cyc_w (neg z)) as [-> [-> [-> ->]]]. destruct (neg_w (cyc z)) as [-> [-> [-> ->]]]. destruct (cyc_w z) as [-> [-> [-> ->]]]. destruct (neg_w z) as [-> [-> [-> ->]]]. repeat split; field. Qed.
Lemma ref_w f z : (f<3)%nat -> wa (ref f z) = (match f with 0%nat => wc z | _ => wa z end) /\ wb (ref f z) = (match f with 0%nat => -wd z | _ => -wb z end) /\ wc (ref f z) = (match f with 0%nat => wa z | 1%nat => -wc z | _ => wc z end) /\ wd (ref f z) = (match f with 0%nat => -wb z | 1%nat => wd z | _ => -wd z end).
Proof. intro Hf. destruct f as [|[|[|f]]]; [| | |lia]; cbn [ref].
 - destruct (gm_w 1 1 (mi z) ltac:(lia)) as [-> [-> [-> ->]]]. destruct (mi_w z) as [-> [-> [-> ->]]]. repeat split; ring.
 - destruct (gm_w 2 1 (mi z) ltac:(lia)) as [-> [-> [-> ->]]]. destruct (mi_w z) as [-> [-> [-> ->]]]. repeat split; ring.
 - destruct (mi_w z) as [-> [-> [-> ->]]]. repeat split; ring. Qed.
Lemma neg_ref f z : (f<3)%nat -> relS z -> exS (ref f (neg z)) (neg (ref f z)).
Proof. intros Hf R. apply relS_w. apply (proj1 (ref_iso f)). now apply neg_relS. apply neg_relS. now apply (proj1 (ref_iso f)). unfold exw. destruct (ref_w f (neg z) Hf) as [-> [-> [-> ->]]]. destruct (neg_w (ref f z)) as [-> [-> [-> ->]]]. destruct (ref_w f z Hf) as [-> [-> [-> ->]]]. destruct (neg_w z) as [-> [-> [-> ->]]]. destruct f as [|[|[|f]]]; [| | |lia]; repeat split; ring. Qed.
Lemma cyc3 z : relS z -> exS (cyc (cyc (cyc z))) (neg z).
Proof. intro R. apply relS_w. now apply cyc_relS,cyc_relS,cyc_relS. now apply neg_relS. unfold exw. destruct (cyc_w (cyc (cyc z))) as [-> [-> [-> ->]]]. destruct (cyc_w (cyc z)) as [-> [-> [-> ->]]]. destruct (cyc_w z) as [-> [-> [-> ->]]]. destruct (neg_w z) as [-> [-> [-> ->]]]. repeat split; field. Qed.
Lemma neg_nio' z f : (f<3)%nat -> nio f (neg z) = nio f z. Proof. apply neg_nio. Qed.
Lemma an_nio z f : (f<3)%nat -> nio f (an z) = -nio f z.
Proof. intro Hf. unfold an. destruct (gm_nio 0 (mi z) ltac:(lia)) as [a [b c]]. destruct (mi_nio z) as [a' [b' c']]. destruct f as [|[|[|f]]]; [| | |lia]; cbn [nio]; rewrite ?a,?b,?c,?a',?b',?c'; ring. Qed.
(* le point equilateral exact *)
Lemma LL_nio k : (k<3)%nat -> nio k LL = mL*s0_ k.
Proof. intro Hk. destruct w3 as [E3 W3_]. assert (Q: 2*(qL*qL) = 112/156*(112/156)+2*(112/156)*qL). { unfold qL. replace (2*(112/156*(1+sqrt 3)/2*(112/156*(1+sqrt 3)/2))) with (112/156*(112/156)/2*(1+2*sqrt 3+sqrt 3*sqrt 3)) by field. rewrite E3. field. }
 destruct k as [|[|[|k]]]; [| | |lia]; cbn [nio s0_]; unfold Nw,rh,io,LL,wa,wb,wc,wd,ptw,mL; [|ring|ring]. replace ((112/156)^2+0^2-qL^2-(-qL)^2) with (112/156*(112/156)-2*(qL*qL)) by ring. rewrite Q. ring. Qed.
Lemma T1V : exists Mc, 0<=Mc /\ forall dl h psi, 0<=dl -> 0<=h -> 4*(be_-PI)<=psi<=4*be_ -> aS dl h LL (rotS psi (mi LL)) (kap*(4*xi LL LL)+Mc*(dl+h)).
Proof. destruct conn as [m1 [p1 K1_]]. destruct tourV as [m2 [p2 K2]]. exists (m1+m2+m1). split. lra. intros dl h psi d0 h0 Hp. pose proof LL_relS as RL. pose proof EE_relS as RE.
 eapply aS_le. 2:{ eapply aS_tr. apply (K1_ dl h d0 h0). eapply aS_tr. apply (K2 dl h psi d0 h0 Hp). apply (aS_isoS (fun z => rotS psi (mi z))). apply (isoS_c (rotS psi) mi). apply iso_rot. apply iso_mi. apply (aS_rev 1 1 1 o1 o1 o1); auto. exact (proj1 RE). }
 rewrite BZ_. destruct xiL as [_ X]. lra. Qed.
Lemma T1A : exists Mc, 0<=Mc /\ forall dl h psi, 0<=dl -> 0<=h -> -2<=psi<=8*PI-2 -> aS dl h LL (rotS psi (an LL)) (kap*(4*xi LL LL)+Mc*(dl+h)).
Proof. destruct conn as [m1 [p1 K1_]]. destruct tourA as [m2 [p2 K2]]. exists (m1+m2+m1). split. lra. intros dl h psi d0 h0 Hp. pose proof LL_relS as RL. pose proof EE_relS as RE.
 eapply aS_le. 2:{ eapply aS_tr. apply (K1_ dl h d0 h0). eapply aS_tr. apply (K2 dl h psi d0 h0 Hp). apply (aS_isoS (fun z => rotS psi (an z))). apply (isoS_c (rotS psi) an). apply iso_rot. apply iso_an. apply (aS_rev 1 1 1 o1 o1 o1); auto. exact (proj1 RE). }
 rewrite BZ_. destruct xiL as [_ X]. lra. Qed.
Lemma rot8 th z : relS z -> exS (rotS (th+8*PI) z) (rotS th z).
Proof. intro R. apply relS_w; try now apply rotS_relS. unfold exw. destruct (rotS_w (th+8*PI) z) as [-> [-> [-> ->]]]. destruct (rotS_w th z) as [-> [-> [-> ->]]]. replace ((th+8*PI)/4) with (th/4+2*INR 1*PI) by (simpl; field). rewrite cos_period,sin_period. auto. Qed.
Lemma neg_rotS psi z : relS z -> exS (neg (rotS psi z)) (rotS (psi+4*PI) z).
Proof. intro R. eapply exS_t. apply neg_rot. now apply rotS_relS. eapply exS_t. apply rotS_rotS. replace (4*PI+psi) with (psi+4*PI) by ring. apply exS_r. Qed.
(* tous les angles *)
Lemma T2A : exists Mc, 0<=Mc /\ forall dl h psi, 0<=dl -> 0<=h -> aS dl h LL (rotS psi (an LL)) (kap*(4*xi LL LL)+Mc*(dl+h)).
Proof. destruct T1A as [m [p K]]. exists m. split; auto. intros dl h psi d0 h0. pose proof LL_relS as RL. pose proof (an_relS _ RL) as RA. pose proof PI_b as Pb. destruct (mod8 psi) as [th [Ht E]].
 eapply aS_ext; [apply exS_r|apply exS_s; now apply E|]. destruct (Rle_dec (-2) th) as [L|L]. apply K; auto; lra. eapply aS_ext; [apply exS_r|now apply rot8|]. apply K; auto; lra. Qed.
Lemma T2V : exists Mc, 0<=Mc /\ forall dl h psi, 0<=dl -> 0<=h -> aS dl h LL (rotS psi (mi LL)) (kap*(4*xi LL LL)+Mc*(dl+h)) \/ aS dl h LL (neg (rotS psi (mi LL))) (kap*(4*xi LL LL)+Mc*(dl+h)).
Proof. destruct T1V as [m [p K]]. exists m. split; auto. intros dl h psi d0 h0. pose proof LL_relS as RL. pose proof (mi_relS _ RL) as RM. pose proof PI_b as Pb. pose proof be_b as Bb. destruct (mod8 psi) as [th [Ht E]].
 assert (Ng: exS (neg (rotS psi (mi LL))) (rotS (th+4*PI) (mi LL))) by (eapply exS_t; [apply neg_ext; now apply E|now apply neg_rotS]).
 destruct (Rle_dec (4*(be_-PI)) th) as [L|L]; [destruct (Rle_dec th (4*be_)) as [L'|L']|].
 - left. eapply aS_ext; [apply exS_r|apply exS_s; now apply E|]. apply K; auto; lra.
 - right. eapply aS_ext; [apply exS_r|apply exS_s; exact Ng|]. replace (th+4*PI) with ((th-4*PI)+8*PI) by ring. eapply aS_ext; [apply exS_r|apply exS_s; now apply rot8|]. apply K; auto; lra.
 - right. eapply aS_ext; [apply exS_r|apply exS_s; exact Ng|]. apply K; auto; lra. Qed.
