(* The five orbits of the paper. One star moves in the field of two suns which bounce on a segment.
   The definitions and the statement at the end can be read without the rest of the development. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Prog Calc Cartes Etape Lien LienOk LienOk2 Controle ControleOk ControleOk2 Cones Cones2 Phys Passage Passage2 Passage3 Passage5 Passage6 Noeuds Chaine Chemins Reseau Theoreme Etoile Unique Morceau Vie Retour Rythme Palin Manege Approche.
Import ListNotations. Open Scope R_scope.

(* ---- what is proved ---- *)

(* The suns, of mass 1/2, are at the points -a and a of the first axis, with a = (1+cos E)/2 and t = E+sin E.
   A star has the position (x,y) and the velocity (u,v), as functions of the parameter E. *)
Record orbit := Orbit { x : R->R; y : R->R; u : R->R; v : R->R }.
Definition dist (a b:R) := sqrt (a^2+b^2).
Definition solution (q:orbit) : Prop := forall E, let a := (1+cos E)/2 in
 0 < dist (x q E+a) (y q E) /\ 0 < dist (x q E-a) (y q E) /\
 is_derive (x q) E ((1+cos E)*u q E) /\ is_derive (y q) E ((1+cos E)*v q E) /\
 is_derive (u q) E (-(1+cos E)/2*((x q E+a)/dist (x q E+a) (y q E)^3+(x q E-a)/dist (x q E-a) (y q E)^3)) /\
 is_derive (v q) E (-(1+cos E)/2*(y q E/dist (x q E+a) (y q E)^3+y q E/dist (x q E-a) (y q E)^3)).
Definition starts (q:orbit) (x0 y0 u0 v0 e:R) : Prop := Rabs (x q 0-x0)<=e /\ Rabs (y q 0-y0)<=e /\ Rabs (u q 0-u0)<=e /\ Rabs (v q 0-v0)<=e.
(* half a turn after each period of the suns *)
Definition half_turn (q:orbit) : Prop := forall E, x q (E+2*PI) = -x q E /\ y q (E+2*PI) = -y q E /\ u q (E+2*PI) = -u q E /\ v q (E+2*PI) = -v q E.
(* q(-E) is the mirror image of q(E) *)
Definition symmetric (q:orbit) : Prop := forall E, x q (-E) = x q E /\ y q (-E) = -y q E /\ u q (-E) = -u q E /\ v q (-E) = v q E.
(* the star falls from rest and retraces its path *)
Definition retraced (q:orbit) : Prop := forall E, x q (-E) = x q E /\ y q (-E) = y q E /\ u q (-E) = -u q E /\ v q (-E) = -v q E.
(* q comes from K *)
Definition comes_from (q K:orbit) : Prop := is_lim_seq (fun n => Rabs (x q (-(2*PI*INR n))-x K (-(2*PI*INR n)))+Rabs (y q (-(2*PI*INR n))-y K (-(2*PI*INR n)))+Rabs (u q (-(2*PI*INR n))-u K (-(2*PI*INR n)))+Rabs (v q (-(2*PI*INR n))-v K (-(2*PI*INR n)))) 0.

(* ---- proof ---- *)

Definition orb (q:R->nat->R) : orbit := Orbit (fun E => q E 0%nat) (fun E => q E 1%nat) (fun E => q E 2%nat) (fun E => q E 3%nat).
Lemma rr_dist a b : rr a b = /dist a b. Proof. reflexivity. Qed.
Lemma dist_n a b a' b' : a'^2 = a^2 -> b'^2 = b^2 -> dist a b = dist a' b'. Proof. intros A B. unfold dist. now rewrite A,B. Qed.
Lemma orb_ok q : etoile q -> solution (orb q).
Proof. intros H E a. destruct (H E) as [[L1 L2] D]. change (aE E) with a in L1,L2. cbn [x y u v orb]. assert (P1: 0<dist (q E 0%nat+a) (q E 1%nat)) by (apply sqrt_lt_R0; exact L2). assert (P2: 0<dist (q E 0%nat-a) (q E 1%nat)) by (apply sqrt_lt_R0; exact L1).
 pose proof (D 0%nat ltac:(lia)) as D0. pose proof (D 1%nat ltac:(lia)) as D1. pose proof (D 2%nat ltac:(lia)) as D2. pose proof (D 3%nat ltac:(lia)) as D3. unfold champ in D0,D1,D2,D3. cbv zeta in D0,D1,D2,D3. change (aE E) with a in D0,D1,D2,D3. rewrite !rr_dist in D2,D3.
 split; [exact P1|]. split; [exact P2|]. split; [|split; [|split]].
 - replace ((1+cos E)*q E 2%nat) with (2*a*q E 2%nat) by (unfold a; field). exact D0.
 - replace ((1+cos E)*q E 3%nat) with (2*a*q E 3%nat) by (unfold a; field). exact D1.
 - match goal with |- is_derive _ _ ?g => match type of D2 with is_derive _ _ ?w => replace g with w; [exact D2|] end end. unfold a in *. field. split; lra.
 - match goal with |- is_derive _ _ ?g => match type of D3 with is_derive _ _ ?w => replace g with w; [exact D3|] end end. unfold a in *. field. split; lra. Qed.
Definition l := liens.
Lemma HK : (0<=zz KB)%Z. Proof. exact HKB. Qed.
Lemma bB : forallb (fun m => b14 m && BigZ.ltb 0%bigZ (dz m)) l = true. Proof. vm_compute. reflexivity. Qed.
Lemma HB i : (i<length l)%nat -> b14 (nth i l nul) = true.
Proof. intro H. pose proof (proj1 (forallb_forall _ _) bB (nth i l nul) (nth_In _ _ H)) as K. cbv beta in K. now apply andb_prop in K. Qed.
Lemma HT i : (i<length l)%nat -> 0<duree (mm l i).
Proof. intro H. pose proof (proj1 (forallb_forall _ _) bB (nth i l nul) (nth_In _ _ H)) as K. cbv beta in K. apply andb_prop in K as [K1 K2]. now apply duree_pos. Qed.
Lemma tous8 f : forallb f (seq 0 8) = true -> forall i, (i<8)%nat -> f i = true.
Proof. intros H i Hi. apply (proj1 (forallb_forall _ _) H). apply in_seq. lia. Qed.
Definition dl : list (list BigZ.t*BigZ.t) := [([340753245400634587174665632983968381318752765237391809655734781584447897600;(-17520972467419019473275499828158003604836174648601407372246011543841406976);(-101196961721630124845190695322913388436986823987641409528870633626870480896);(-102078753141590622564130413910361198685523363291634845426046152861372383232)],441800318797255322914640713296294093293922085615595062826579709853923552751123569346783187161841664);([660398300039589032198118550293586019267523073791931954323242131326375034880;(-9673433867257985423397327781871256885943787325213260139172263973250662400);133297293701234244843104634020045250308199353966783350317955393520119316480;459188457134103021353383695982040644222925811768241594739642376190552965120],441800318797306993118797875511999443031437389461709396558640601788119608209279738102480593842339840);([131519906208862929322825663686740358458716304606248433298621726599942242304;(-43153372215770409023621194321160019947072434380982772944947701245290741760);(-110525176794788819216504677379232965333332365337113329171846568279262887936);262294066216537661181934634766973603656252011198561893232297935441963778048],441800318797257891968006308862289397775111888843096038355201970140912569438775848922164608874053632);([0;0;0;0],441800318797197896221412849326726394588604425682128374760573754050656150851059617223232682356375552);([(-262294066216537661181934634766973603656252011198561893232297935441963778048);(-110525176794788819216504677379232965333332365337113329171846568279262887936);(-43153372215770409023621194321160019947072434380982772944947701245290741760);(-131519906208862929322825663686740358458716304606248433298621726599942242304)],441800318797257891968006308862289397775111888843096038355201970140912569438775848922164608874053632);([(-459188457134103021353383695982040644222925811768241594739642376190552965120);133297293701234244843104634020045250308199353966783350317955393520119316480;(-9673433867257985423397327781871256885943787325213260139172263973250662400);(-660398300039589032198118550293586019267523073791931954323242131326375034880)],441800318797306993118797875511999443031437389461709396558640601788119608209279738102480593842339840);([102078753141590622564130413910361198685523363291634845426046152861372383232;(-101196961721630124845190695322913388436986823987641409528870633626870480896);(-17520972467419019473275499828158003604836174648601407372246011543841406976);(-340753245400634587174665632983968381318752765237391809655734781584447897600)],441800318797255322914640713296294093293922085615595062826579709853923552751123569346783187161841664)]%bigZ.
Lemma LK : (8<=length l)%nat. Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.
Lemma kOK : forall i, (i<8)%nat -> okK l i = true. Proof. apply tous8. vm_compute. reflexivity. Qed.
Lemma kDK : eqz (mW (nth 0 l nul)) 0%bigZ && mI (nth 0 l nul) = true. Proof. vm_compute. reflexivity. Qed.
Lemma kTK : (saut l 0 1+saut l 1 2+saut l 2 3+saut l 3 4+saut l 4 5+saut l 5 6+saut l 6 7+saut l 7 0 = 1)%nat. Proof. vm_compute. reflexivity. Qed.
Lemma kSK : forall i, (i<8)%nat -> eqz (mW (nth (7-i) l nul)) (-fz (nth i l nul))%bigZ && eqz (fz (nth (7-i) l nul)) (-mW (nth i l nul))%bigZ = true. Proof. apply (tous8 (fun i => eqz (mW (nth (7-i) l nul)) (-fz (nth i l nul))%bigZ && eqz (fz (nth (7-i) l nul)) (-mW (nth i l nul))%bigZ)). vm_compute. reflexivity. Qed.
Lemma kM0 : mir0 l = true. Proof. vm_compute. reflexivity. Qed.
Lemma kMI : forall i, (1<=i<8)%nat -> mirb l KB i (dn dl i) = true.
Proof. intros i Hi. assert (H: forallb (fun i => Nat.eqb i 0 || mirb l KB i (dn dl i)) (seq 0 8) = true) by (vm_compute; reflexivity). pose proof (tous8 _ H i ltac:(lia)) as K. cbv beta in K. destruct (Nat.eqb_spec i 0); [lia|exact K]. Qed.
(* the path of a dance: n links before the middle, c links to leave K, and before that the turns of K *)
Definition ix (a0 n c j:nat) : nat := if Nat.ltb j n then (a0+n-1-j)%nat else if Nat.ltb j (n+c) then (7+c-(j-n))%nat else (7-(j-n-c) mod 8)%nat.
Definition sx_ (n c j:nat) : bool := if Nat.ltb j (n+c) then true else negb (Nat.even ((j-n-c)/8)).
Lemma ix_h a0 n c m : ix a0 n c (n+c+m)%nat = (7-m mod 8)%nat.
Proof. unfold ix. destruct (Nat.ltb_spec (n+c+m) n); [lia|]. destruct (Nat.ltb_spec (n+c+m) (n+c)); [lia|]. now replace (n+c+m-n-c)%nat with m by lia. Qed.
Lemma sx_h n c m : sz (sx_ n c) (n+c+m)%nat = sK (Nat.even (m/8)).
Proof. unfold sz,sx_. destruct (Nat.ltb_spec (n+c+m) (n+c)); [lia|]. replace (n+c+m-n-c)%nat with m by lia. unfold sK. now destruct (Nat.even (m/8)). Qed.
Lemma per a0 n c my j : (n+c<=j)%nat -> okj l (ix a0 n c) (sx_ n c) my (j+16) = okj l (ix a0 n c) (sx_ n c) my j.
Proof. intro H. assert (I: forall j, (n+c<=j)%nat -> ix a0 n c (j+16) = ix a0 n c j /\ sz (sx_ n c) (j+16)%nat = sz (sx_ n c) j).
 { intros i Hi. destruct (Nat.le_exists_sub (n+c) i Hi) as [m [-> _]]. replace (m+(n+c)+16)%nat with (n+c+(m+2*8))%nat by lia. replace (m+(n+c))%nat with (n+c+m)%nat by lia. rewrite !ix_h,!sx_h. rewrite Nat.mod_add,Nat.div_add by lia. split; [reflexivity|]. rewrite Nat.even_add. cbn. now destruct (Nat.even _). }
 unfold okj,jj. replace (S (j+16)) with (S j+16)%nat by lia. destruct (I j H) as [A B]. destruct (I (S j) ltac:(lia)) as [A' B']. now rewrite A,B,A',B'. Qed.
Lemma tousj a0 n c my : forallb (okj l (ix a0 n c) (sx_ n c) my) (seq 0 (n+c+16)) = true -> forall j, okj l (ix a0 n c) (sx_ n c) my j = true.
Proof. intros H j. induction j as [j IH] using lt_wf_ind. destruct (Nat.lt_ge_cases j (n+c+16)) as [L|L]. apply (proj1 (forallb_forall _ _) H). apply in_seq. lia. replace j with ((j-16)+16)%nat by lia. rewrite per by lia. apply IH. lia. Qed.
(* the state at E=0, from the box of the middle node *)
Definition procheb (F:repere) (s:BigZ.t) (t:nat->BigZ.t) (e:BigZ.t) (w:nat->bool) : bool := tout4 (fun r => if w r then BigZ.leb (BigZ.shiftl (BigZ.abs (s*cc F r*10^10-BigZ.shiftl (t r) P)) KB+10^10*(BigZ.abs (bb F 0 r)+BigZ.abs (bb F 1 r)+BigZ.abs (bb F 2 r)+BigZ.abs (bb F 3 r))) (BigZ.shiftl e (P+KB)) else eqz (t r) 0)%bigZ.
Lemma proche_ok F s t e w X r : un (IZR (zz s)) -> procheb F s t e w = true -> bx (rho KB) X -> (r<4)%nat -> w r = true -> Rabs (IZR (zz s)*pt F X r-IZR (zz (t r))/10^10)<=IZR (zz e)/10^10.
Proof. intros US H B Hr Hw. pose proof (tout4_ok _ H r Hr) as K. cbv beta in K. rewrite Hw in K. rewrite BigZ.spec_leb in K. apply Z.leb_le in K. rewrite BigZ.spec_add,!BigZ.spec_shiftl,BigZ.spec_mul,!BigZ.spec_add,BigZ.spec_abs,BigZ.spec_sub,BigZ.spec_shiftl,!BigZ.spec_mul,!BigZ.spec_abs in K.
 change (zz KB) with 24%Z in K. change (zz (10^10)%bigZ) with (10^10)%Z in K. change (zz P) with 84%Z in K. rewrite !Z.shiftl_mul_pow2 in K by lia. apply IZR_le in K. rewrite !plus_IZR,!mult_IZR,!plus_IZR,!abs_IZR,minus_IZR,!mult_IZR in K.
 assert (U: u56 = IZR (2^84)) by reflexivity. assert (R0: rho KB = /IZR (2^24)) by reflexivity. assert (E108: IZR (2^(84+24)) = IZR (2^84)*IZR (2^24)) by (rewrite <- mult_IZR; reflexivity). rewrite E108 in K. clear E108. assert (T10: (10:R)^10 = IZR (10^10)) by (rewrite (pow_IZR 10 10); reflexivity). rewrite T10. set (U84:=IZR (2^84)) in *. set (U24:=IZR (2^24)) in *. assert (P84: 0<U84) by (apply IZR_lt; reflexivity). assert (P24: 0<U24) by (apply IZR_lt; reflexivity).
 set (c:=IZR (zz (cc F r))) in *. set (b0:=IZR (zz (bb F 0 r))) in *. set (b1:=IZR (zz (bb F 1 r))) in *. set (b2:=IZR (zz (bb F 2 r))) in *. set (b3:=IZR (zz (bb F 3 r))) in *. set (s0:=IZR (zz s)) in *. set (t0:=IZR (zz (t r))) in *. set (e0:=IZR (zz e)) in *.
 pose proof (B 0%nat ltac:(lia)) as B0. pose proof (B 1%nat ltac:(lia)) as B1. pose proof (B 2%nat ltac:(lia)) as B2. pose proof (B 3%nat ltac:(lia)) as B3. rewrite R0 in B0,B1,B2,B3.
 set (TT:=IZR (10^10)) in *. assert (T0: 0<TT) by (apply IZR_lt; reflexivity). clearbody U84 U24 TT. assert (PT: 0<TT*U84) by (apply Rmult_lt_0_compat; assumption).
 assert (EQ: s0*pt F X r-t0/TT = (s0*c*TT-t0*U84)/(TT*U84)+s0*(X 0%nat*b0+X 1%nat*b1+X 2%nat*b2+X 3%nat*b3)/U84). { unfold pt,vr. change (cC F r) with (cc F r). change (cB F 0 r) with (bb F 0 r). change (cB F 1 r) with (bb F 1 r). change (cB F 2 r) with (bb F 2 r). change (cB F 3 r) with (bb F 3 r). rewrite U. fold c b0 b1 b2 b3. field. lra. }
 rewrite EQ. eapply Rle_trans. apply Rabs_triang. unfold Rdiv. rewrite !(Rabs_mult _ (/_)),!Rabs_inv,(Rabs_pos_eq (TT*U84)),(Rabs_pos_eq U84) by lra. rewrite (Rabs_mult s0). assert (S1: Rabs s0 = 1) by (destruct US as [-> | ->]; unfold Rabs; destruct (Rcase_abs _); lra). rewrite S1,Rmult_1_l.
 assert (W: Rabs (X 0%nat*b0+X 1%nat*b1+X 2%nat*b2+X 3%nat*b3)<=/U24*(Rabs b0+Rabs b1+Rabs b2+Rabs b3)).
 { eapply Rle_trans. eapply Rle_trans. apply Rabs_triang. apply Rplus_le_compat_r. eapply Rle_trans. apply Rabs_triang. apply Rplus_le_compat_r. apply Rabs_triang. rewrite !Rabs_mult. pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos b0) B0). pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos b1) B1). pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos b2) B2). pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos b3) B3). lra. }
 apply Rmult_le_reg_r with (TT*U84*U24). apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat|]; lra. replace (e0*/TT*(TT*U84*U24)) with (e0*(U84*U24)) by (field; lra). eapply Rle_trans; [|exact K]. rewrite Rmult_plus_distr_r. apply Rplus_le_compat.
 right. field. lra. replace (TT*(Rabs b0+Rabs b1+Rabs b2+Rabs b3)) with (/U24*(Rabs b0+Rabs b1+Rabs b2+Rabs b3)*/U84*(TT*U84*U24)) by (field; lra). apply Rmult_le_compat_r. apply Rlt_le. apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat|]; lra. apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat,P84. exact W. Qed.
Definition t4 (a b c d:BigZ.t) (r:nat) := match r with 0%nat => a | 1%nat => b | 2%nat => c | _ => d end.
Lemma starts_ok q F s X a b c d e w : un (IZR (zz s)) -> (forall r, (r<4)%nat -> q 0 r = IZR (zz s)*pt F (X:nat->R) r) -> bx (rho KB) X -> (forall r, (r<4)%nat -> w r = false -> q 0 r = 0) -> (0<=zz e)%Z -> procheb F s (t4 a b c d) e w = true -> starts (orb q) (IZR (zz a)/10^10) (IZR (zz b)/10^10) (IZR (zz c)/10^10) (IZR (zz d)/10^10) (IZR (zz e)/10^10).
Proof. intros US H B W E K. assert (A: forall r, (r<4)%nat -> Rabs (q 0 r-IZR (zz (t4 a b c d r))/10^10)<=IZR (zz e)/10^10).
 { intros r Hr. destruct (w r) eqn:Q. rewrite H by exact Hr. now apply (proche_ok F s (t4 a b c d) e w X r). pose proof (tout4_ok _ K r Hr) as T. cbv beta in T. rewrite Q in T. rewrite (W r Hr Q),(eqz_ok _ _ T). change (zz 0%bigZ) with 0%Z. unfold Rdiv. rewrite Rmult_0_l,Rminus_0_r,Rabs_R0. apply Rmult_le_pos. now apply IZR_le. apply Rlt_le,Rinv_0_lt_compat,pow_lt. lra. }
 unfold starts. cbn [x y u v orb]. split; [exact (A 0%nat ltac:(lia))|]. split; [exact (A 1%nat ltac:(lia))|]. split; [exact (A 2%nat ltac:(lia))|exact (A 3%nat ltac:(lia))]. Qed.
Lemma comes q k : (forall r, (r<4)%nat -> is_lim_seq (fun n => q (-(2*PI*INR n)) r-k (-(2*PI*INR n)) r) 0) -> comes_from (orb q) (orb k).
Proof. intro H. unfold comes_from. cbn [x y u v orb]. assert (A: forall r, (r<4)%nat -> is_lim_seq (fun n => Rabs (q (-(2*PI*INR n)) r-k (-(2*PI*INR n)) r)) 0). { intros r Hr. replace (Finite 0) with (Rbar_abs 0) by (cbn; now rewrite Rabs_R0). apply is_lim_seq_abs. now apply H. }
 replace (Finite 0) with (Finite (0+0+0+0)) by (f_equal; ring). repeat apply is_lim_seq_plus'; apply A; lia. Qed.
Lemma starts_eq q x0 y0 u0 v0 e x1 y1 u1 v1 e' : starts q x0 y0 u0 v0 e -> x0 = x1 -> y0 = y1 -> u0 = u1 -> v0 = v1 -> e = e' -> starts q x1 y1 u1 v1 e'. Proof. intros H <- <- <- <- <-. exact H. Qed.
Definition mask_s (r:nat) := match r with 0%nat | 3%nat => true | _ => false end. Definition mask_r (r:nat) := match r with 0%nat | 1%nat => true | _ => false end.
Lemma mask_s_ok r : (r<4)%nat -> mask_s r = false -> sgn 1 (IZR (zz (-1)%bigZ)) (-1) r = -1. Proof. intros H K. destruct r as [|[|[|[|r]]]]; try lia; try discriminate; cbn; ring. Qed.
Lemma mask_r_ok r : (r<4)%nat -> mask_r r = false -> sgn 1 (IZR (zz 1%bigZ)) (-1) r = -1. Proof. intros H K. destruct r as [|[|[|[|r]]]]; try lia; try discriminate; cbn; ring. Qed.
Lemma nul_sym (q:R->nat->R) (g:nat->R) : (forall E r, (r<4)%nat -> q (-E) r = g r*q E r) -> forall w:nat->bool, (forall r, (r<4)%nat -> w r = false -> g r = -1) -> forall r, (r<4)%nat -> w r = false -> q 0 r = 0.
Proof. intros H w G r Hr Hw. pose proof (H 0 r Hr) as K. rewrite Ropp_0,(G r Hr Hw) in K. lra. Qed.
Ltac nbr := match goal with |- context [BigZ.to_Z ?z] => let t := eval vm_compute in (BigZ.to_Z z) in change (BigZ.to_Z z) with t end; lra.
Section Danses.
Variables (a:nat->(nat->(nat->R)->(nat->R)->R)*((nat->R)->R->list R)) (HO:outil l KB a) (XK:Z->nat->R) (k:R->nat->R) (SKK:suivi KB a eK JK XK) (K2:forall m r, (r<4)%nat -> k (tp l eK 0 m) r = debut l (eK m) (XK m) r).
Lemma danse a0 n c my T : un (IZR (zz my)) -> (1<=n+c)%nat -> (forall j, okj l (ix a0 n c) (sx_ n c) my j = true) -> milieu l (ix a0 n c) (sx_ n c) my = true -> compte l (ix a0 n c) (n+c+7) = S T -> Nat.odd T = true -> (1<=n)%nat ->
 exists q X, etoile q /\ (forall r, (r<4)%nat -> q 0 r = IZR (zz (-1)%bigZ)*pt (mF' (nth (a0+n-1) l nul)) X r) /\ bx (rho KB) X /\ (forall E r, (r<4)%nat -> q (-E) r = sgn 1 (IZR (zz my)) (-1) r*q E r) /\ (forall r, (r<4)%nat -> is_lim_seq (fun m => q (-(2*PI*INR m)) r-k (-(2*PI*INR m)) r) 0).
Proof. intros HM M1 OJ OM CT OT N1. destruct (palin l KB HK a HO HT HB (ix a0 n c) (sx_ n c) my OJ OM HM) as (X&q&S&Q1&Q2&Q3&Q4). exists q,(X 0%Z). split; [exact Q1|]. split; [|split; [apply S|split; [exact Q4|]]].
 - intros r Hr. rewrite Q3 by exact Hr. unfold sz,sx_,ix. destruct (Nat.ltb_spec 0 (n+c)); [|lia]. destruct (Nat.ltb_spec 0 n); [|lia]. now rewrite Nat.sub_0_r.
 - intros r Hr. exact (rapproche l KB HK a HO HB kTK (arc0 l kDK) (ix a0 n c) (sx_ n c) my (n+c) T OJ OM M1 (ix_h a0 n c) (sx_h n c) CT OT X XK q k S SKK Q2 K2 (tpK l HB LK kOK kTK) (regleP l (ix a0 n c) (sx_ n c) my OJ) (regleK l LK kTK) r Hr). Qed.
Lemma danse_p : exists q, etoile q /\ starts (orb q) (-1.21727908) (0) (0) (-1.89126765) (2/10^8) /\ (forall E r, (r<4)%nat -> q (-E) r = sgn 1 (-1) (-1) r*q E r) /\ (forall r, (r<4)%nat -> is_lim_seq (fun m => q (-(2*PI*INR m)) r-k (-(2*PI*INR m)) r) 0).
Proof. destruct (danse 39 96 31 (-1)%bigZ 11) as (q&X&Q1&Q2&Q3&Q4&Q5). right; reflexivity. lia. apply tousj. vm_compute. reflexivity. vm_compute. reflexivity. vm_compute. reflexivity. reflexivity. lia.
 exists q. split; [exact Q1|]. split; [|split; [exact Q4|exact Q5]]. eapply starts_eq; [exact (starts_ok q _ (-1)%bigZ X (-12172790800) 0 0 (-18912676500) 200 mask_s ltac:(now right) Q2 Q3 (nul_sym q _ Q4 _ mask_s_ok) ltac:(vm_compute; discriminate) ltac:(vm_compute; reflexivity))| | | | |]; nbr. Qed.
Lemma danse_q3 : exists q, etoile q /\ starts (orb q) (-1.34569818) (0) (0) (-1.33485612) (2/10^8) /\ (forall E r, (r<4)%nat -> q (-E) r = sgn 1 (-1) (-1) r*q E r) /\ (forall r, (r<4)%nat -> is_lim_seq (fun m => q (-(2*PI*INR m)) r-k (-(2*PI*INR m)) r) 0).
Proof. destruct (danse 135 60 15 (-1)%bigZ 9) as (q&X&Q1&Q2&Q3&Q4&Q5). right; reflexivity. lia. apply tousj. vm_compute. reflexivity. vm_compute. reflexivity. vm_compute. reflexivity. reflexivity. lia.
 exists q. split; [exact Q1|]. split; [|split; [exact Q4|exact Q5]]. eapply starts_eq; [exact (starts_ok q _ (-1)%bigZ X (-13456981800) 0 0 (-13348561200) 200 mask_s ltac:(now right) Q2 Q3 (nul_sym q _ Q4 _ mask_s_ok) ltac:(vm_compute; discriminate) ltac:(vm_compute; reflexivity))| | | | |]; nbr. Qed.
Lemma danse_q4 : exists q, etoile q /\ starts (orb q) (-0.59883789) (0) (0) (1.06848707) (2/10^8) /\ (forall E r, (r<4)%nat -> q (-E) r = sgn 1 (-1) (-1) r*q E r) /\ (forall r, (r<4)%nat -> is_lim_seq (fun m => q (-(2*PI*INR m)) r-k (-(2*PI*INR m)) r) 0).
Proof. destruct (danse 195 64 15 (-1)%bigZ 9) as (q&X&Q1&Q2&Q3&Q4&Q5). right; reflexivity. lia. apply tousj. vm_compute. reflexivity. vm_compute. reflexivity. vm_compute. reflexivity. reflexivity. lia.
 exists q. split; [exact Q1|]. split; [|split; [exact Q4|exact Q5]]. eapply starts_eq; [exact (starts_ok q _ (-1)%bigZ X (-5988378900) 0 0 10684870700 200 mask_s ltac:(now right) Q2 Q3 (nul_sym q _ Q4 _ mask_s_ok) ltac:(vm_compute; discriminate) ltac:(vm_compute; reflexivity))| | | | |]; nbr. Qed.
Lemma danse_r : exists q, etoile q /\ starts (orb q) (-0.04399394) (0.75504102) (0) (0) (2/10^8) /\ (forall E r, (r<4)%nat -> q (-E) r = sgn 1 (1) (-1) r*q E r) /\ (forall r, (r<4)%nat -> is_lim_seq (fun m => q (-(2*PI*INR m)) r-k (-(2*PI*INR m)) r) 0).
Proof. destruct (danse 259 63 15 1%bigZ 9) as (q&X&Q1&Q2&Q3&Q4&Q5). left; reflexivity. lia. apply tousj. vm_compute. reflexivity. vm_compute. reflexivity. vm_compute. reflexivity. reflexivity. lia.
 exists q. split; [exact Q1|]. split; [|split; [exact Q4|exact Q5]]. eapply starts_eq; [exact (starts_ok q _ (-1)%bigZ X (-439939400) 7550410200 0 0 200 mask_r ltac:(now right) Q2 Q3 (nul_sym q _ Q4 _ mask_r_ok) ltac:(vm_compute; discriminate) ltac:(vm_compute; reflexivity))| | | | |]; nbr. Qed.
End Danses.

Theorem five_orbits : exists K p q3 q4 r : orbit,
 solution K /\ solution p /\ solution q3 /\ solution q4 /\ solution r /\
 starts K 0.15075539 0 0 0.73536797 (1/10^7) /\
 starts p (-1.21727908) 0 0 (-1.89126765) (2/10^8) /\
 starts q3 (-1.34569818) 0 0 (-1.33485612) (2/10^8) /\
 starts q4 (-0.59883789) 0 0 1.06848707 (2/10^8) /\
 starts r (-0.04399394) 0.75504102 0 0 (2/10^8) /\
 half_turn K /\ symmetric K /\ symmetric p /\ symmetric q3 /\ symmetric q4 /\ retraced r /\
 comes_from p K /\ comes_from q3 K /\ comes_from q4 K /\ comes_from r K.
Proof.
 destruct (outils l KB HK tous_bons) as [a HO].
 destruct (orbite l KB HK a HO HT HB LK dl kOK kDK kTK kSK kM0 kMI) as (XK&k&SKK&K1&K2&K3&K4&K5).
 destruct (danse_p a HO XK k SKK K2) as (p&p1&p2&p3&p4). destruct (danse_q3 a HO XK k SKK K2) as (q3&q1&q2&q3'&q4').
 destruct (danse_q4 a HO XK k SKK K2) as (q4&s1&s2&s3&s4). destruct (danse_r a HO XK k SKK K2) as (r&r1&r2&r3&r4).
 exists (orb k),(orb p),(orb q3),(orb q4),(orb r). do 5 (split; [now apply orb_ok|]).
 split. { pose proof (starts_ok k (nd l 0) 1%bigZ (XK 0%Z) 1507553900 0 0 7353679700 1000 (fun _ => true)) as S. eapply starts_eq; [apply S| | | | |]; [now left| |apply SKK|discriminate|vm_compute; discriminate|vm_compute; reflexivity| | | | |]. intros r0 Hr. rewrite K3 by exact Hr. cbn. ring. all: nbr. }
 split; [exact p2|]. split; [exact q2|]. split; [exact s2|]. split; [exact r2|].
 split. intro E. cbn [x y u v orb]. rewrite !K4 by lia. repeat split.
 assert (SY: forall q:R->nat->R, (forall E r, (r<4)%nat -> q (-E) r = sgn 1 (-1) (-1) r*q E r) -> symmetric (orb q)) by (intros q H E; cbn [x y u v orb]; rewrite !H by lia; cbn [sgn]; repeat split; ring).
 split; [now apply SY|]. split; [now apply SY|]. split; [now apply SY|]. split; [now apply SY|].
 split. intro E. cbn [x y u v orb]. rewrite !r3 by lia. cbn [sgn]. repeat split; ring.
 repeat split; now apply comes. Qed.
Print Assumptions five_orbits.
