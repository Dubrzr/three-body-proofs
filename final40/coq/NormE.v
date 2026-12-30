(* Changement d'echelle, et forme normale : un etat dont la lecture donne w est, a une rotation et a une echelle pres, l'etat SE de la carte.
   Et un mouvement qui part d'un triangle equilateral exact le reste. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Arc Valeur Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 DepE ArrE.
Import ListNotations. Open Scope R_scope.
Definition ech (m:R) (y:etat) : etat := fun p o => match o with CX|CY => m*m*y p o | CU|CV => y p o/m | CG => y p o/(m*m) end.
Lemma ech_rot m c s y : ech m (rot c s y) = rot c s (ech m y). Proof. apply functional_extensionality; intro p. apply functional_extensionality. intros [| | | |]; unfold ech,rot,Rdiv; ring. Qed.
Lemma ech_pm m k y : ech m (pm k y) = pm k (ech m y). Proof. destruct k as [|[|[|[|k]]]]; auto; apply functional_extensionality; intro p; apply functional_extensionality; intros [| | | |]; destruct p; unfold ech,pm,ng,Rdiv; ring. Qed.
Lemma ech_ech m n y : ech m (ech n y) = ech (m*n) y. Proof. apply functional_extensionality; intro p. apply functional_extensionality. intros [| | | |]; unfold ech,Rdiv; rewrite ?Rinv_mult; ring. Qed.
Lemma aire_ech m y : aire (ech m y) = (m*m*m*m)*aire y. Proof. unfold aire,ech. ring. Qed.
Section E.
Variable m:R. Hypothesis m0:0<m.
Lemma bon_ech y : bon y -> bon (ech m y).
Proof. intros [H [h1 [h2 [h3 h4]]]]. split. intro p. destruct (H p) as [g0 g1]. unfold ech. split. apply Rmult_lt_0_compat; auto. apply Rinv_0_lt_compat. nra. rewrite <- g1. field. lra.
 unfold ech. rewrite h1,h2,h3,h4. repeat split; field; lra. Qed.
Lemma ene_ech y : ene (ech m y) = ene y/(m*m). Proof. unfold ene,ech. field. lra. Qed.
Lemma mom_ech y : mom (ech m y) = m*mom y. Proof. unfold mom,ech. field. lra. Qed.
Lemma champ_ech y p c : champ 1 (ech m y) p c = ech m (champ 1 y) p c/(m*m*m).
Proof. unfold champ,ech,cub. destruct c; try (field; lra); unfold sg; field; lra. Qed.
Lemma sol_ech f A B : sol 1 f A B -> sol 1 (fun t => ech m (f (t/(m*m*m)))) (A*(m*m*m)) (B*(m*m*m)).
Proof. intros S t Ht. assert (M: 0<m*m*m) by (repeat apply Rmult_lt_0_compat; auto). assert (Ht': A<t/(m*m*m)<B). { split; apply Rmult_lt_reg_r with (m*m*m); auto; replace (t/(m*m*m)*(m*m*m)) with t by (field; lra); lra. }
 destruct (S _ Ht') as [Bo D]. split. now apply bon_ech. intros p c. rewrite champ_ech. pose proof (D p c) as d.
 assert (K: is_derive (fun t => f (t/(m*m*m)) p c) t (champ 1 (f (t/(m*m*m))) p c/(m*m*m))). { evar_last. apply (is_derive_comp (fun s => f s p c) (fun t => t/(m*m*m))). exact d. auto_derive. exact I. reflexivity. unfold scal; simpl; unfold mult; simpl. field. lra. }
 assert (Q: forall k, is_derive (fun t => k*f (t/(m*m*m)) p c) t (k*(champ 1 (f (t/(m*m*m))) p c/(m*m*m)))) by (intro k; apply is_derive_scal; exact K).
 assert (R: forall (g:R->R) k l, (forall t, g t = k*f (t/(m*m*m)) p c) -> l = k*(champ 1 (f (t/(m*m*m))) p c/(m*m*m)) -> is_derive g t l) by (intros g k l Hg ->; apply is_derive_ext with (2 := Q k); intro; symmetry; apply Hg).
 destruct c; unfold ech.
 - apply (R _ (m*m)). reflexivity. field. lra. - apply (R _ (m*m)). reflexivity. field. lra. - apply (R _ (/m)). intro; field; lra. field. lra. - apply (R _ (/m)). intro; field; lra. field. lra. - apply (R _ (/(m*m))). intro; field; lra. field. lra. Qed.
End E.
Lemma mom_SE h w : mom (SE h w) = 0. Proof. exact (mom_cot (vE h w) (w0E w) (w K3) (w K4) (w K1) (w K2) eq_refl). Qed.
Lemma ene_SE h w : 0<nE h w -> ene (SE h w) = h.
Proof. intro N. unfold ene. cbn [SE]. rewrite nrm_cot. unfold vE. replace (-sqrt (nE h w)*-sqrt (nE h w)) with (sqrt (nE h w)*sqrt (nE h w)) by ring. rewrite sqrt_sqrt by lra. unfold nE,GE. field. Qed.
(* forme normale *)
Definition ks := 2*hs/3.
Lemma hsk : hs*ks = 1/2. Proof. unfold ks. transitivity (2*(hs*hs)/3). field. rewrite hs2. field. Qed.
Lemma ksk : ks*ks = 1/3. Proof. unfold ks. transitivity (4*(hs*hs)/9). field. rewrite hs2. field. Qed.
Lemma rec3 y t : y A3 (cX t) = ks*(LL y t K2+LL y t K4) /\ y A3 (cY t) = -(ks*(LL y t K1+LL y t K3)) /\ y A2 (cX t) = (LL y t K1-LL y t K3)/2-y A3 (cX t)/2 /\ y A2 (cY t) = (LL y t K2-LL y t K4)/2-y A3 (cY t)/2.
Proof. pose proof hsk as K. unfold LL. repeat split; try field.
 transitivity (2*(hs*ks)*y A3 (cX t)). rewrite K. field. ring. transitivity (2*(hs*ks)*y A3 (cY t)). rewrite K. field. ring. Qed.
Lemma inv2 a1 a2 b1 b2 D u v : 0<D -> a1*a1+a2*a2 = D -> a1*b1+a2*b2 = D*u -> a1*b2-a2*b1 = D*v -> b1 = u*a1-v*a2 /\ b2 = u*a2+v*a1.
Proof. intros D0 H h1 h2. split; apply Rmult_eq_reg_l with D; try lra.
 transitivity (a1*(a1*b1+a2*b2)-a2*(a1*b2-a2*b1)). rewrite <- H. ring. rewrite h1,h2. ring. transitivity (a2*(a1*b1+a2*b2)+a1*(a1*b2-a2*b1)). rewrite <- H. ring. rewrite h1,h2. ring. Qed.
Lemma mom_LL y : bon y -> mom y = (LL y false K1*LL y true K2-LL y false K2*LL y true K1)+(LL y false K3*LL y true K4-LL y false K4*LL y true K3).
Proof. intros [_ [h1 [h2 [h3 h4]]]]. unfold mom. rewrite h1,h2,h3,h4. unfold LL,cX,cY. pose proof hs2 as H.
 transitivity (3/2*(y A3 CX*y A3 CV-y A3 CY*y A3 CU)+2*(hs*hs)*(y A3 CX*y A3 CV-y A3 CY*y A3 CU)*0+2*((y A2 CX+y A3 CX/2)*(y A2 CV+y A3 CV/2)-(y A2 CY+y A3 CY/2)*(y A2 CU+y A3 CU/2))). field.
 transitivity (2*(hs*hs)*(y A3 CX*y A3 CV-y A3 CY*y A3 CU)+2*((y A2 CX+y A3 CX/2)*(y A2 CV+y A3 CV/2)-(y A2 CY+y A3 CY/2)*(y A2 CU+y A3 CU/2))). rewrite H. field. field. Qed.
Lemma nrm_LL y : bon y -> (y A3 CU*y A3 CU+y A3 CV*y A3 CV+(y A2 CU*y A2 CU+y A2 CV*y A2 CV)+(y A1 CU*y A1 CU+y A1 CV*y A1 CV)) = (LL y true K1*LL y true K1+LL y true K2*LL y true K2)+(LL y true K3*LL y true K3+LL y true K4*LL y true K4).
Proof. intros [_ [_ [_ [h3 h4]]]]. rewrite h3,h4. unfold LL,cX,cY. pose proof hs2 as H.
 transitivity (2*(hs*hs)*(y A3 CU*y A3 CU+y A3 CV*y A3 CV)+2*((y A2 CU+y A3 CU/2)*(y A2 CU+y A3 CU/2)+(y A2 CV+y A3 CV/2)*(y A2 CV+y A3 CV/2))). rewrite H. field. field. Qed.
Section N.
Variables (q1 q2:BigZ.t)(m:R). Hypotheses (m0:0<m)(H1:IZR (zz q1)*(m*m*m*m) = 1)(H2:IZR (zz q2)*m = 1).
Theorem normalE y (w:v4) e : bon y -> mom y = 0 -> ene y = e -> vrad y<0 -> (forall i, arrE q1 q2 false y i = cib w i) ->
 sainE (m*m*e) w /\ exists c s, c^2+s^2 = 1 /\ y = rot c s (ech m (SE (m*m*e) w)).
Proof. intros By M0 E0 V0 Ar. assert (m4: 0<m*m*m*m) by (repeat apply Rmult_lt_0_compat; auto).
 assert (Q1: IZR (zz q1) = /(m*m*m*m)) by (field_simplify_eq; [lra|lra]). assert (Q2: IZR (zz q2) = /m) by (field_simplify_eq; [lra|lra]).
 set (a1 := LL y false K1). set (a2 := LL y false K2). set (b1 := LL y false K3). set (b2 := LL y false K4). set (c1 := LL y true K1). set (c2 := LL y true K2). set (d1 := LL y true K3). set (d2 := LL y true K4).
 pose proof (Ar F1) as r1. pose proof (Ar F2) as r2. pose proof (Ar F3) as r3. pose proof (Ar F4) as r4. pose proof (Ar F5) as r5. unfold arrE,nat3,qf in r1,r2,r3,r4,r5. cbn [bil cib] in *. fold a1 a2 b1 b2 c1 c2 d1 d2 in r1,r2,r3,r4,r5. rewrite Q1 in r1,r2,r5. rewrite Q2 in r3,r4.
 assert (R5: a1*a1+a2*a2 = 3*(m*m*m*m)). { apply Rmult_eq_reg_l with (/(m*m*m*m)/3). 2: apply Rgt_not_eq; unfold Rdiv; apply Rmult_lt_0_compat; [now apply Rinv_0_lt_compat|lra]. transitivity 1. unfold Rdiv in *. lra. field. lra. }
 assert (R1: a1*b1+a2*b2 = 3*(m*m*m*m)*w K1) by (rewrite <- r1; field; lra). assert (R2: a1*b2-a2*b1 = 3*(m*m*m*m)*w K2) by (rewrite <- r2; field; lra).
 assert (R3: a1*d1+a2*d2 = 3*(m*m*m*m)*(w K3/(m*m*m))) by (rewrite <- r3; field; lra). assert (R4: a1*d2-a2*d1 = 3*(m*m*m*m)*(w K4/(m*m*m))) by (rewrite <- r4; field; lra).
 assert (D0: 0<3*(m*m*m*m)) by lra. destruct (inv2 _ _ _ _ _ _ _ D0 R5 R1 R2) as [B1 B2]. destruct (inv2 _ _ _ _ _ _ _ D0 R5 R3 R4) as [B3 B4].
 set (V := (a1*c1+a2*c2)/(3*m)). assert (Vn: V<0). { unfold V. unfold vrad in V0. fold a1 a2 c1 c2 in V0. unfold Rdiv. assert (0</(3*m)) by (apply Rinv_0_lt_compat; lra). nra. }
 assert (R6: a1*c1+a2*c2 = 3*(m*m*m*m)*(V/(m*m*m))) by (unfold V; field; lra).
 assert (R7: a1*c2-a2*c1 = 3*(m*m*m*m)*(w0E w/(m*m*m))). { rewrite (mom_LL y By) in M0. fold a1 a2 b1 b2 c1 c2 d1 d2 in M0. transitivity (-(b1*d2-b2*d1)). lra. rewrite B1,B2,B3,B4. transitivity ((a1*a1+a2*a2)*(w0E w/(m*m*m))). unfold w0E. field. lra. rewrite R5. ring. }
 destruct (inv2 _ _ _ _ _ _ _ D0 R5 R6 R7) as [B5 B6]. clear R1 R2 R3 R4 R6 R7 r1 r2 r3 r4 r5.
 set (c := ks*a2/(m*m)). set (s := -(ks*a1/(m*m))). assert (cs: c^2+s^2 = 1). { unfold c,s. transitivity ((ks*ks)*(a1*a1+a2*a2)/(m*m*m*m)). field. lra. rewrite ksk,R5. field. lra. }
 destruct (rec3 y false) as [x3 [y3 [x2 y2]]]. destruct (rec3 y true) as [u3 [v3 [u2 v2]]]. cbn [cX cY] in *. fold a1 a2 b1 b2 in x3,y3,x2,y2. fold c1 c2 d1 d2 in u3,v3,u2,v2.
 pose proof hsk as HK. set (vv := vE (m*m*e) w).
 assert (P3: y A3 CX = c*(m*m*xE w A3)-s*(m*m*yE w A3) /\ y A3 CY = s*(m*m*xE w A3)+c*(m*m*yE w A3)). { rewrite x3,y3,B1,B2. unfold c,s,xE,yE,cotx,coty. split; field; lra. }
 assert (P2: y A2 CX = c*(m*m*xE w A2)-s*(m*m*yE w A2) /\ y A2 CY = s*(m*m*xE w A2)+c*(m*m*yE w A2)).
 { rewrite x2,y2,x3,y3,B1,B2. unfold c,s,xE,yE,cotx,coty. split.
   - transitivity (-(ks*(a2*(1+w K1)+a1*w K2))/2+(hs*ks)*(a1*(1-w K1)+a2*w K2)). rewrite HK. field. field. lra.
   - transitivity ((ks*(a1*(1+w K1)-a2*w K2))/2+(hs*ks)*(a2*(1-w K1)-a1*w K2)). rewrite HK. field. field. lra. }
 destruct By as [Bg [h1 [h2 [h3 h4]]]].
 assert (S1: forall p, xE w p = match p with A1 => xE w A3+xE w A2 | _ => xE w p end) by (intros [| |]; auto; unfold xE,cotx; field). assert (S2: forall p, yE w p = match p with A1 => yE w A3+yE w A2 | _ => yE w p end) by (intros [| |]; auto; unfold yE,coty; field).
 assert (P1: forall p, y p CX = c*(m*m*xE w p)-s*(m*m*yE w p) /\ y p CY = s*(m*m*xE w p)+c*(m*m*yE w p)). { intros [| |]; auto. rewrite h1,h2,(S1 A1),(S2 A1). destruct P3 as [-> ->]. destruct P2 as [-> ->]. split; ring. }
 assert (R2p: forall p, y p CX^2+y p CY^2 = (m*m*m*m)*r2E w p). { intro p. destruct (P1 p) as [-> ->]. unfold r2E. transitivity ((c^2+s^2)*((m*m*m*m)*(xE w p*xE w p+yE w p*yE w p))). ring. rewrite cs. ring. }
 assert (r0: forall p, 0<r2E w p). { intro p. destruct (Bg p) as [g0 g1]. rewrite R2p in g1. destruct (Rle_lt_dec (r2E w p) 0) as [K|]; auto. exfalso. assert (0<y p CG^2) by (apply pow_lt; auto). assert (y p CG^2*(m*m*m*m*r2E w p)<=0) by (replace (y p CG^2*(m*m*m*m*r2E w p)) with ((y p CG^2*(m*m*m*m))*r2E w p) by ring; assert (0<y p CG^2*(m*m*m*m)) by (apply Rmult_lt_0_compat; auto); nra). lra. }
 assert (G: forall p, y p CG = gE w p/(m*m)). { intro p. destruct (Bg p) as [g0 g1]. rewrite R2p in g1. pose proof (sqrt_lt_R0 _ (r0 p)) as s0. pose proof (sqrt_sqrt _ (Rlt_le _ _ (r0 p))) as sq. unfold gE. set (r := sqrt (r2E w p)) in *.
   assert (E: (y p CG*(m*m)*r)*(y p CG*(m*m)*r) = 1*1) by (transitivity (y p CG^2*(m*m*m*m*r2E w p)); [rewrite <- sq; ring|rewrite g1; ring]). assert (0<y p CG*(m*m)*r) by (repeat apply Rmult_lt_0_compat; auto). assert (y p CG*(m*m)*r = 1) by nra. field_simplify_eq; [nra|split; nra]. }
 assert (NV: V*V = nE (m*m*e) w). { rewrite <- E0. unfold ene. rewrite (nrm_LL y (conj Bg (conj h1 (conj h2 (conj h3 h4))))). fold c1 c2 d1 d2. rewrite B3,B4,B5,B6,!G. unfold nE,GE.
   transitivity (2*(m*m*((a1*a1+a2*a2)*(V*V+w0E w*w0E w+w K3*w K3+w K4*w K4)/((m*m*m)*(m*m*m))/6))-(w K3*w K3+(w K4*w K4+w0E w*w0E w))). rewrite R5. field. lra. field. lra. }
 assert (N0: 0<nE (m*m*e) w) by (rewrite <- NV; nra). assert (EV: V = vv). { unfold vv,vE. pose proof (sqrt_lt_R0 _ N0) as r1. pose proof (sqrt_sqrt _ (Rlt_le _ _ N0)) as r2. set (r := sqrt (nE (m*m*e) w)) in *. assert (Z: (V+r)*(V-r) = 0) by (transitivity (V*V-r*r); [ring|rewrite NV,r2; ring]). apply Rmult_integral in Z. destruct Z; lra. }
 split. split; auto. exists c,s. split; auto.
 assert (U3: y A3 CU = c*(cotx vv (w0E w) (w K3) (w K4) A3/m)-s*(coty vv (w0E w) (w K3) (w K4) A3/m) /\ y A3 CV = s*(cotx vv (w0E w) (w K3) (w K4) A3/m)+c*(coty vv (w0E w) (w K3) (w K4) A3/m)).
 { rewrite u3,v3,B3,B4,B5,B6,EV. unfold c,s,cotx,coty. split; field; lra. }
 assert (U2: y A2 CU = c*(cotx vv (w0E w) (w K3) (w K4) A2/m)-s*(coty vv (w0E w) (w K3) (w K4) A2/m) /\ y A2 CV = s*(cotx vv (w0E w) (w K3) (w K4) A2/m)+c*(coty vv (w0E w) (w K3) (w K4) A2/m)).
 { rewrite u2,v2,u3,v3,B3,B4,B5,B6,EV. unfold c,s,cotx,coty. split.
   - transitivity (-(ks*(a2*(vv+w K3)+a1*(w0E w+w K4))/(m*m*m))/2+(hs*ks)*(a2*(w K4-w0E w)+a1*(vv-w K3))/(m*m*m)). rewrite HK. field. lra. field. lra.
   - transitivity ((ks*(a1*(vv+w K3)-a2*(w0E w+w K4))/(m*m*m))/2+(hs*ks)*(a2*(vv-w K3)-a1*(w K4-w0E w))/(m*m*m)). rewrite HK. field. lra. field. lra. }
 apply functional_extensionality; intro p. apply functional_extensionality; intro o. destruct o; unfold rot,ech; cbn [SE]; fold vv. 1,2: apply (P1 p). 3: apply G.
 - destruct p. apply U3. apply U2. rewrite h3. destruct U3 as [-> _]. destruct U2 as [-> _]. unfold cotx,coty. field. lra.
 - destruct p. apply U3. apply U2. rewrite h4. destruct U3 as [_ ->]. destruct U2 as [_ ->]. unfold cotx,coty. field. lra. Qed.
End N.
(* depart equilateral exact *)
Definition cy3 (y:etat) := pm 1 (pm 2 y).
Ltac h2s := ring_simplify; replace (hs^2) with (3/4) by (rewrite <- hs2; ring); field.
Lemma SE_cy3 h : rot (-(1/2)) (-hs) (cy3 (SE h o4)) = SE h o4.
Proof. assert (H: forall z, hs*(hs*z) = 3/4*z) by (intro z; rewrite <- Rmult_assoc,hs2; ring). assert (W: w0E o4 = 0) by (unfold w0E,o4; ring).
 assert (G: forall p, gE o4 p = 1). { intro p. unfold gE. replace (r2E o4 p) with 1. rewrite sqrt_1. field. unfold r2E,xE,yE,cotx,coty,o4. pose proof hs2 as h2. destruct p; nra. }
 apply functional_extensionality; intro p. apply functional_extensionality; intro o. pose proof hs2 as h2. destruct p,o; unfold rot,cy3,pm,ng; cbn [SE]; rewrite ?G,?W; generalize (vE h o4); intro v; unfold xE,yE,cotx,coty,o4; try ring; h2s. Qed.
Lemma equi_reste f A B h : sol 1 f A B -> A<0<B -> f 0 = SE h o4 -> forall t, A<t<B -> forall i, i<>F5 -> bil i (LL (f t)) (LL (f t)) = 0.
Proof. intros S H0 E t Ht i Hi. assert (cs: (-(1/2))^2+(-hs)^2 = 1) by (replace ((-(1/2))^2+(-hs)^2) with (1/4+hs*hs) by field; rewrite hs2; field).
 assert (S': sol 1 (fun t => rot (-(1/2)) (-hs) (cy3 (f t))) A B) by (apply sol_rot; auto; apply (sol_pm 1 (fun t => pm 2 (f t))),sol_pm; exact S).
 pose proof (unicite f (fun t => rot (-(1/2)) (-hs) (cy3 (f t))) A B 0 S S' H0 ltac:(cbv beta; rewrite E; symmetry; apply SE_cy3) t Ht) as U. cbv beta in U. set (y := f t) in *. clearbody y.
 assert (Z: forall p o, y p o = rot (-(1/2)) (-hs) (cy3 y) p o) by (intros; now rewrite <- U). pose proof hs2 as h2.
 pose proof (Z A3 CX) as z1. pose proof (Z A3 CY) as z2. pose proof (Z A3 CU) as z3. pose proof (Z A3 CV) as z4. unfold rot,cy3,pm,ng in z1,z2,z3,z4.
 assert (K: forall t, LL y t K3 = 0 /\ LL y t K4 = 0). { intros [|]; unfold LL,cX,cY. rewrite z3,z4. split; h2s. rewrite z1,z2. split; h2s. }
 destruct (K false) as [k1 k2]. destruct (K true) as [k3 k4]. destruct i; cbn [bil]; try congruence; rewrite ?k1,?k2,?k3,?k4; ring. Qed.
