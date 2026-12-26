(* Les departs : troisieme astre a la hauteur -142, montant, energie fixee ; deux nombres libres, l'ecart r et sa vitesse p. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen3 ModCode PasCode2 ModRing ModRing2 ModPas ModSol CertC Lift Phy. Import ListNotations. Open Scope R_scope.
Definition p0 := 13235474925/2^40. Definition Pp := 220492385/2^40. Definition rc := 8200741443654/2^40. Definition dl := 1963797376/2^40.
Definition Hw r p := 4*/sqrt (r^2+142^2)-(p^2/2+(/r)^2/2-/r+1/8).
Definition Dep (r p:R) : vec := fun i => match i with 0%nat => r | 1%nat => p | 2%nat => -142 | 3%nat => sqrt (6*Hw r p) | 4%nat => /r | 5%nat => /sqrt (r^2+142^2) | _ => 0 end.
Definition Box r p := Rabs (r-rc)<=dl /\ Rabs (p-p0)<=Pp.
Lemma box_b r p : Box r p -> 7.45<=r<=7.47 /\ 1/100<=p<=13/1000.
Proof. intros [H K]. apply Rabs_le_between in H. apply Rabs_le_between in K. unfold rc,dl,p0,Pp in *. lra. Qed.
Lemma sq1 r : 7.45<=r<=7.47 -> 142<=sqrt (r^2+142^2)<=142.2.
Proof. intro H. split. rewrite <- (sqrt_square 142) at 1 by lra. apply sqrt_le_1_alt. nra. rewrite <- (sqrt_square 142.2) by lra. apply sqrt_le_1_alt. nra. Qed.
Lemma Hw_b r p : Box r p -> 27/1000<=Hw r p<=29/1000.
Proof. intro B. apply box_b in B as [Hr Hp]. pose proof (sq1 r Hr) as S. unfold Hw. assert (K: /142.2<=/sqrt (r^2+142^2)<=/142) by (split; apply Rinv_le_contravar; lra). assert (U: /7.47<=/r<=/7.45) by (split; apply Rinv_le_contravar; lra). set (u := /r) in *. set (k := /sqrt (r^2+142^2)) in *. assert (Ul: 0.13386<=u<=0.13423) by lra. assert (Kl: 0.00703<=k<=0.007043) by lra. clearbody u k. split; nra. Qed.
Lemma Inv_Dep r p : Box r p -> Inv (Dep r p).
Proof. intro B. pose proof (Hw_b r p B) as Hh. apply box_b in B as [Hr Hp]. pose proof (sq1 r Hr) as S. assert (Q: 0<=6*Hw r p) by lra. unfold Inv,Dep. repeat split. field; lra. lra. apply Rinv_0_lt_compat; lra.
 replace ((/sqrt (r^2+142^2))^2) with (/(sqrt (r^2+142^2)*sqrt (r^2+142^2))) by (field; lra). rewrite sqrt_sqrt by nra. field. nra.
 replace (sqrt (6*Hw r p)^2) with (sqrt (6*Hw r p)*sqrt (6*Hw r p)) by ring. rewrite sqrt_sqrt by auto. unfold Hw. field. repeat split; lra. Qed.
(* le modele du depart *)
Definition dep2 (w:BigZ.t) (L:nat) (p r z:mo) : option (list mo) := (let r2 := mmul P w L r r in
 match misq P w L 6 r2, misq P w L 6 (mad w r2 (mmul P w L z z)) with Some u, Some k =>
  let e2 := mad w (msu w (mad w (mmul P w L p p) (mmul P w L u u)) (mfa w 2 u)) (cste w (BigZ.shiftr U1 2)) in
  let e := demi w e2 in let n := msu w (mfa w 4 k) e in
  match misq P w L 6 (mfa w 6 n) with Some q => Some [msu w r (cste w quatre);mfa w 2 (mmul P w L r p);z;mmul P w L n q;k;cste w U1;cste w 0;e] | None => None end | _,_ => None end)%bigZ.
Lemma dep_eq L w q0 Q0 r0 d Z0 : depart L w q0 Q0 r0 d Z0 = dep2 w L (mkm w [[q0];[Q0]] 0) (mkm w [[r0;d]] 0) (cste w (-Z0)). Proof. reflexivity. Qed.
Lemma u1P : Num.un P = 2^40*2^70. Proof. unfold Num.un. change (zz P) with 110%Z. rewrite <- pow_add. change (2^110)%Z with (Z.pow 2 (Z.of_nat 110)). now rewrite <- pow_IZR. Qed.
Lemma sh70 c : iz (BigZ.shiftl c 70) = iz c*2^70. Proof. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2 by (vm_compute; discriminate). rewrite mult_IZR. f_equal. change (zz 70%bigZ) with 70%Z. change (2^70)%Z with (Z.pow 2 (Z.of_nat 70)). now rewrite <- pow_IZR. Qed.
Lemma qU : iz (BigZ.shiftr U1 2) = Num.un P/4.
Proof. unfold U1. rewrite BigZ.spec_shiftr,Z.shiftr_div_pow2 by (vm_compute; discriminate). replace (zz (BigZ.shiftl 1 P)/2^zz 2%bigZ)%Z with (2^108)%Z by (vm_compute; reflexivity). unfold Num.un. change (zz P) with 110%Z. replace (2^110)%Z with (4*2^108)%Z by reflexivity. rewrite mult_IZR. field. Qed.
Lemma qQ : iz quatre = 4*Num.un P. Proof. unfold quatre. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2,mult_IZR by exact ModPas.P0. reflexivity. Qed.
Lemma qI : iz U1 = 1*Num.un P. Proof. unfold U1. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2,mult_IZR by exact ModPas.P0. reflexivity. Qed.
Section Dp.
Variables a b : R. Hypotheses (Ha:Rabs a<=1)(Hb:Rabs b<=1). Variables (w:BigZ.t)(L:nat). Hypothesis Wp : (0<=zz w)%Z.
Notation u1 := (Num.un P). Notation im := (inm P w a b).
Lemma m_const c x : x*u1 = iz c -> im x (cste w c). Proof. intro E. pose proof (m_cst a b Ha Hb w Wp c) as H. replace x with (iz c/u1); auto. pose proof (u10 P ModPas.P0). rewrite <- E. field. lra. Qed.
Lemma m_demi x m : im x m -> im (x/2) (demi w m).
Proof. intros [H _]. unfold demi. apply m_mk; auto. pose proof (map2_ap a b Ha Hb _ (/IZR (2^zz 1%bigZ)) (pc m) (fun c => sh1 1%bigZ c ltac:(vm_compute; discriminate))) as K. change (2^zz 1%bigZ)%Z with 2%Z in K. rewrite !BigZ.spec_add,!plus_IZR. change (iz 1%bigZ) with 1. pose proof (Rabs_pos (x*u1-ModRing.er2 a b (pc m))).
 set (e := ModRing.er2 a b (mapc _ (pc m))) in *. replace (x/2*u1-e) with (/2*(x*u1-ModRing.er2 a b (pc m))+-(e-/2*ModRing.er2 a b (pc m))) by field. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp,Rabs_mult,(Rabs_right (/2)) by lra. lra. Qed.
Theorem dep2_ok X r p mp mr mz : Box r p -> im p mp -> im r mr -> im (-142) mz -> dep2 w L mp mr mz = Some X -> dansX a b (lift (fun _ => Dep r p) 0) X.
Proof. intros B Ip Ir Iz E. pose proof (Hw_b r p B) as Hh. pose proof (box_b r p B) as [Hr Hp]. pose proof ModPas.P0 as PP. unfold dep2 in E. cbv zeta in E.
 assert (Ir2: im (r*r) (mmul P w L mr mr)) by (apply m_mul; auto).
 destruct (misq P w L 6 (mmul P w L mr mr)) as [mu|] eqn:Eu; [|discriminate]. assert (Iu: im (/r) mu). { replace (/r) with (/sqrt (r*r)) by (rewrite sqrt_square; lra). apply (m_isq a b Ha Hb L w Wp 6 (mmul P w L mr mr)); auto. nra. }
 destruct (misq P w L 6 (mad w (mmul P w L mr mr) (mmul P w L mz mz))) as [mk|] eqn:Ek; [|discriminate]. assert (Ik: im (/sqrt (r^2+142^2)) mk). { replace (r^2+142^2) with (r*r+-142*-142) by ring. apply (m_isq a b Ha Hb L w Wp 6 (mad w (mmul P w L mr mr) (mmul P w L mz mz))); auto. apply m_ad; auto. apply m_mul; auto. nra. }
 match type of E with context[demi w ?x] => set (me2 := x) in E end. set (me := demi w me2) in E. set (mn := msu w (mfa w 4 mk) me) in E.
 set (eps := p^2/2+(/r)^2/2-/r+1/8). assert (Ie: im eps me). { unfold me. replace eps with (((p*p+/r*/r)-2*/r+1/4)/2) by (unfold eps; field; lra). apply m_demi. unfold me2. apply m_ad; auto. apply m_su; auto. apply m_ad; auto; apply m_mul; auto. apply (m_fa P w Wp a b Ha Hb 2); auto. apply m_const. rewrite qU. field. }
 assert (In: im (Hw r p) mn). { unfold mn. replace (Hw r p) with (4*/sqrt (r^2+142^2)-eps) by (unfold Hw,eps; ring). apply m_su; auto. apply (m_fa P w Wp a b Ha Hb 4); auto. }
 destruct (misq P w L 6 (mfa w 6 mn)) as [mq|] eqn:Eq; [|discriminate]. assert (Iq: im (/sqrt (6*Hw r p)) mq). { apply (m_isq a b Ha Hb L w Wp 6 (mfa w 6 mn)); auto. apply (m_fa P w Wp a b Ha Hb 6); auto. lra. }
 injection E as <-. split. reflexivity. apply c8; cbn [nth lift Dep]; rewrite ?cos_0,?sin_0; apply (in_in0 a b w).
 - replace ((r-4)*1-2*r*p*0) with (r-4) by ring. apply m_su; auto. apply m_const. now rewrite qQ.
 - replace ((r-4)*0+2*r*p*1) with (IZR 2*(r*p)) by ring. apply m_fa; auto. apply m_mul; auto.
 - exact Iz.
 - replace (sqrt (6*Hw r p)/6) with (Hw r p*/sqrt (6*Hw r p)). apply m_mul; auto. assert (S0: 0<sqrt (6*Hw r p)) by (apply sqrt_lt_R0; lra). apply Rmult_eq_reg_r with (sqrt (6*Hw r p)); [|lra]. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. replace (sqrt (6*Hw r p)/6*sqrt (6*Hw r p)) with (sqrt (6*Hw r p)*sqrt (6*Hw r p)/6) by field. rewrite sqrt_sqrt by lra. field.
 - exact Ik.
 - apply m_const. now rewrite qI.
 - apply m_const. change (iz 0%bigZ) with 0. ring.
 - exact Ie. Qed.
End Dp.
Lemma W11 : (0<=zz 11%bigZ)%Z. Proof. vm_compute. discriminate. Qed.
Theorem depart_ok a b X r p : Rabs a<=1 -> Rabs b<=1 -> X0 = Some X -> r = rc+b*dl -> p = p0+a*Pp -> Box r p /\ dansX a b (lift (fun _ => Dep r p) 0) X.
Proof. intros Ha Hb E Er Ep. assert (B: Box r p). { unfold Box. rewrite Er,Ep. replace (rc+b*dl-rc) with (b*dl) by ring. replace (p0+a*Pp-p0) with (a*Pp) by ring. rewrite !Rabs_mult. assert (0<dl /\ 0<Pp) by (unfold dl,Pp; lra). rewrite (Rabs_right dl),(Rabs_right Pp) by lra. pose proof (Rabs_pos a). pose proof (Rabs_pos b). split; nra. }
 split; auto. unfold X0 in E. rewrite dep_eq in E. refine (dep2_ok a b Ha Hb 11%bigZ 8 W11 X r p _ _ _ B _ _ _ E).
 - apply m_mk; auto. exact W11. cbn [ModRing.er2 ModRing.er1]. rewrite !sh70,u1P,Ep. unfold p0,Pp. change (iz ip0) with 13235474925. change (iz iP0) with 220492385. change (iz 0%bigZ) with 0. match goal with |- Rabs ?x<=0 => replace x with 0 by field end. rewrite Rabs_R0. lra.
 - apply m_mk; auto. exact W11. cbn [ModRing.er2 ModRing.er1]. rewrite !sh70,u1P,Er. unfold rc,dl. change (iz irc) with 8200741443654. change (iz idl) with 1963797376. change (iz 0%bigZ) with 0. match goal with |- Rabs ?x<=0 => replace x with 0 by field end. rewrite Rabs_R0. lra.
 - apply m_const; auto. exact W11. rewrite BigZ.spec_opp,opp_IZR,BigZ.spec_shiftl,Z.shiftl_mul_pow2,mult_IZR by exact ModPas.P0. unfold Num.un. change (iz 142%bigZ) with 142. ring. Qed.
