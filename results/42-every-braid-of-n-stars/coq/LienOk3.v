(* Bilan de contraction d'un lien. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2.
Import ListNotations. Open Scope R_scope.
Definition gz (g:list BigZ.t) k := IZR (zz (nth k g 0%bigZ)).
Definition spg (g:list BigZ.t) (f:nat->R) := gz g 0*f 0%nat+gz g 1*f 1%nat+gz g 2*f 2%nat+gz g 3*f 3%nat.
Lemma spg_lin g f h t : spg g (fun r => f r+t*h r) = spg g f+t*spg g h. Proof. unfold spg. ring. Qed.
Lemma spg_ext g f h : (forall r, (r<4)%nat -> f r = h r) -> spg g f = spg g h. Proof. intro H. unfold spg. now rewrite !H by lia. Qed.
Lemma ps1 g b x s M E : inb x b -> Rabs (s*u56-IZR (zz M))<=IZR (zz E) -> Rabs ((s+IZR (zz g)*x)*u56-IZR (zz (M+g*bm b)%bigZ))<=IZR (zz (E+BigZ.abs g*be b)%bigZ).
Proof. intros [H _] K. fold u56 in H. rewrite !BigZ.spec_add,!BigZ.spec_mul,BigZ.spec_abs,!plus_IZR,!mult_IZR,abs_IZR. replace ((s+IZR (zz g)*x)*u56-(IZR (zz M)+IZR (zz g)*IZR (zz (bm b)))) with ((s*u56-IZR (zz M))+IZR (zz g)*(x*u56-IZR (zz (bm b)))) by ring.
 eapply Rle_trans. apply Rabs_triang. apply Rplus_le_compat; auto. rewrite Rabs_mult. apply Rmult_le_compat_l; auto. apply Rabs_pos. Qed.
Lemma ps_ok g a b c d f : inb (f 0%nat) a -> inb (f 1%nat) b -> inb (f 2%nat) c -> inb (f 3%nat) d -> let p := ps_ g [a;b;c;d] 0 0 in Rabs (spg g f*u56-IZR (zz (fst p)))<=IZR (zz (snd p)).
Proof. intros A B C D. assert (Z0: Rabs (0*u56-IZR (zz 0%bigZ))<=IZR (zz 0%bigZ)) by (change (zz 0%bigZ) with 0%Z; rewrite Rmult_0_l,Rminus_0_r,Rabs_R0; lra). unfold spg,gz.
 destruct g as [|g0 g]; [cbn [nth ps_ fst snd]; replace (IZR (zz 0%bigZ)*f 0%nat+IZR (zz 0%bigZ)*f 1%nat+IZR (zz 0%bigZ)*f 2%nat+IZR (zz 0%bigZ)*f 3%nat) with 0 by (change (zz 0%bigZ) with 0%Z; ring); exact Z0|].
 pose proof (ps1 g0 a _ _ _ _ A Z0) as T0. destruct g as [|g1 g]; [cbn [nth ps_ fst snd]; replace (IZR (zz g0)*f 0%nat+IZR (zz 0%bigZ)*f 1%nat+IZR (zz 0%bigZ)*f 2%nat+IZR (zz 0%bigZ)*f 3%nat) with (0+IZR (zz g0)*f 0%nat) by (change (zz 0%bigZ) with 0%Z; ring); exact T0|].
 pose proof (ps1 g1 b _ _ _ _ B T0) as T1. destruct g as [|g2 g]; [cbn [nth ps_ fst snd]; replace (IZR (zz g0)*f 0%nat+IZR (zz g1)*f 1%nat+IZR (zz 0%bigZ)*f 2%nat+IZR (zz 0%bigZ)*f 3%nat) with (0+IZR (zz g0)*f 0%nat+IZR (zz g1)*f 1%nat) by (change (zz 0%bigZ) with 0%Z; ring); exact T1|].
 pose proof (ps1 g2 c _ _ _ _ C T1) as T2. destruct g as [|g3 g]; [cbn [nth ps_ fst snd]; replace (IZR (zz g0)*f 0%nat+IZR (zz g1)*f 1%nat+IZR (zz g2)*f 2%nat+IZR (zz 0%bigZ)*f 3%nat) with (0+IZR (zz g0)*f 0%nat+IZR (zz g1)*f 1%nat+IZR (zz g2)*f 2%nat) by (change (zz 0%bigZ) with 0%Z; ring); exact T2|].
 pose proof (ps1 g3 d _ _ _ _ D T2) as T3. cbn [nth ps_ fst snd]. replace (IZR (zz g0)*f 0%nat+IZR (zz g1)*f 1%nat+IZR (zz g2)*f 2%nat+IZR (zz g3)*f 3%nat) with (0+IZR (zz g0)*f 0%nat+IZR (zz g1)*f 1%nat+IZR (zz g2)*f 2%nat+IZR (zz g3)*f 3%nat) by ring. destruct g; exact T3. Qed.
Lemma comp4_ok rv l : length rv = 9%nat -> Forall2 inb rv l -> exists a b c d, comp4 l = [a;b;c;d] /\ inb (nth 3 rv 0) a /\ inb (nth 4 rv 0) b /\ inb (nth 5 rv 0) c /\ inb (nth 6 rv 0) d.
Proof. intros L H. do 9 (destruct rv as [|? rv]; [discriminate|]; inversion H as [|? ? ? ? ? H0]; clear H; subst; rename H0 into H). unfold comp4. cbn [skipn firstn]. do 4 eexists. split; [reflexivity|]. cbn [nth]. auto. Qed.
Lemma long4 {T} (l:list T) : length l = 4%nat -> exists a b c d, l = [a;b;c;d]. Proof. intro H. do 4 (destruct l as [|? l]; [discriminate|]). destruct l; [|discriminate]. now do 4 eexists. Qed.
Definition UGr := u56*IZR (2^20).
Lemma UGE : IZR (zz UG) = UGr. Proof. unfold UG,UGr. rewrite u56E,<- mult_IZR. f_equal. Qed.
Definition pi_ (i:nat) (x xi:nat->R) := if Nat.ltb i 2 then x i else xi i.
Section Bil.
Variable kb:BigZ.t. Hypothesis HK:(0<=zz kb)%Z. Notation ro := (rho kb). Notation boite := (boite kb).
Variables (z:(nat->R)->list R) (e:etat_t) (F':repere) (g:list BigZ.t) (i:nat).
Hypotheses (I:inv P Sc kb outs 4 z e)(HF:bienb F' = true)(Hi:(i<4)%nat)(OK:ligne kb (eC e) (eS e) F' i g = true).
Definition Fi x xi := spg g (fun r => nth (3+r) (z x) 0-pt F' xi r)/IZR (2^20).
Notation d0 := (ps_ g (map (fun p => plus Sc (fst p) (ex (-snd p))) (combine (comp4 (eC e)) (rc F'))) 0 0).
Notation sr k := (ps_ g (comp4 (nth k (eS e) [])) 0 0). Notation tg k := (ps_ g (map (fun m => ex (-m)) (nth k (rB F') [])) 0 0).
Notation av t p := (IZR (Z.abs (zz t-zz (fst p)))+IZR (zz (snd p))).
Lemma w0 : 0<UGr. Proof. unfold UGr. apply Rmult_lt_0_compat. apply u0. apply IZR_lt. lia. Qed.
Lemma vr_opp m : vr (-m)%bigZ = -vr m. Proof. unfold vr. rewrite BigZ.spec_opp,opp_IZR. unfold Rdiv. ring. Qed.
Lemma av_ok t v p : Rabs (v*u56-IZR (zz (fst p)))<=IZR (zz (snd p)) -> Rabs (IZR (zz t)-v*u56)<=av t p.
Proof. intro H. rewrite abs_IZR,minus_IZR. replace (IZR (zz t)-v*u56) with ((IZR (zz t)-IZR (zz (fst p)))-(v*u56-IZR (zz (fst p)))) by ring. eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp. lra. Qed.
Lemma tg_ok k t : (k<4)%nat -> Rabs (IZR (zz t)+spg g (fun r => vr (cB F' k r))*u56)<=av t (tg k).
Proof. intro Hk. destruct (bien_ok F' HF) as (L1&L2&L3). destruct (long4 _ (L3 k Hk)) as (b0&b1&b2&b3&E). assert (H: Rabs (spg g (fun r => vr (- cB F' k r)%bigZ)*u56-IZR (zz (fst (tg k))))<=IZR (zz (snd (tg k)))). { rewrite E. cbn [map]. apply ps_ok; unfold cB; rewrite E; cbn [nth]; apply ex_ok. }
 apply (av_ok t) in H. eapply Rle_trans; [|exact H]. right. f_equal. unfold spg. rewrite !vr_opp. ring. Qed.
(* une pente en colonne k : combinaison des lignes *)
Lemma sr_ok k t v : (k<4)%nat -> length v = 9%nat -> Forall2 inb v (nth k (eS e) []) -> Rabs (IZR (zz t)-spg g (fun r => nth (3+r) v 0)*u56)<=av t (sr k).
Proof. intros Hk L H. destruct (comp4_ok v _ L H) as (a&b&c&d&E&A&B&C&D). apply av_ok. rewrite E. now apply (ps_ok g a b c d (fun r => nth (3+r) v 0)). Qed.
Lemma sr_pos k t : (k<4)%nat -> 0<=av t (sr k).
Proof. intro Hk. destruct I as (L&_&_&_&S). destruct (S k Hk (fun j => if Nat.eq_dec j k then ro else 0) (fun _ => 0)) as [v [V1 [V2 _]]]. intros j _. pose proof (ro0 kb HK). destruct (Nat.eq_dec j k); lra. intros j _. pose proof (ro0 kb HK). lra. intros j _ Hj. destruct (Nat.eq_dec j k); [contradiction|auto]. pose proof (ro0 kb HK). destruct (Nat.eq_dec k k); [lra|contradiction n; auto]. eapply Rle_trans; [apply Rabs_pos|apply (sr_ok k t v Hk V2 V1)]. Qed.
Notation U k := (if Nat.eqb k i then UG else 0%bigZ).
Definition Som := av (U 0%nat) (sr 0%nat)+av (U 1%nat) (sr 1%nat)+av (U 2%nat) (tg 2%nat)+av (U 3%nat) (tg 3%nat)+av 0%bigZ (tg 0%nat)+av 0%bigZ (tg 1%nat)+av 0%bigZ (sr 2%nat)+av 0%bigZ (sr 3%nat).
Definition Tot := (IZR (Z.abs (zz (fst d0)))+IZR (zz (snd d0)))*IZR (2^zz kb)+av (U 0%nat) (sr 0%nat)+av (U 1%nat) (sr 1%nat)+av (U 2%nat) (tg 2%nat)+av (U 3%nat) (tg 3%nat)+av 0%bigZ (tg 0%nat)+av 0%bigZ (tg 1%nat)+av 0%bigZ (sr 2%nat)+av 0%bigZ (sr 3%nat).
Lemma Tot_eq : Tot = (IZR (Z.abs (zz (fst d0)))+IZR (zz (snd d0)))*IZR (2^zz kb)+Som. Proof. unfold Tot,Som. ring. Qed.
Lemma bilan_num : Tot<=63/64*UGr.
Proof. unfold ligne in OK. apply leb_le in OK. match type of OK with (zz ?S0<=zz ?T0)%Z => assert (ES: IZR (zz S0) = Tot) by (unfold Tot; rewrite !BigZ.spec_add,BigZ.spec_shiftl,Z.shiftl_mul_pow2,!BigZ.spec_add,!BigZ.spec_abs,!BigZ.spec_sub,!plus_IZR,mult_IZR,!plus_IZR by exact HK; reflexivity); assert (ET: IZR (zz T0) = 63/64*UGr) end.
 { rewrite <- UGE. rewrite BigZ.spec_sub,BigZ.spec_shiftr,Num.sr,minus_IZR by (vm_compute; discriminate). change (zz 6%bigZ) with 6%Z. change (2^6)%Z with 64%Z. replace (zz UG) with (64*(zz UG/64))%Z at 1 3 by (vm_compute; reflexivity). rewrite mult_IZR. field. }
 apply IZR_le in OK. rewrite ET in OK. eapply Rle_trans; [|exact OK]. right. symmetry. exact ES. Qed.
(* passage de x a x' coordonnee par coordonnee *)
Lemma colonne k t (x x':nat->R) : (k<4)%nat -> boite 4 x -> boite 4 x' -> (forall j, (j<4)%nat -> j<>k -> x j = x' j) ->
 exists s, spg g (fun r => nth (3+r) (z x) 0)-spg g (fun r => nth (3+r) (z x') 0) = (x k-x' k)*s /\ Rabs (IZR (zz t)-s*u56)<=av t (sr k).
Proof. intros Hk B B' H. destruct I as (L&Dm&_&_&S). destruct (Req_dec (x k) (x' k)) as [E|E].
 - destruct (S k Hk (fun j => if Nat.eq_dec j k then ro else 0) (fun _ => 0)) as [v [V1 [V2 _]]]. intros j _. pose proof (ro0 kb HK). destruct (Nat.eq_dec j k); lra. intros j _. pose proof (ro0 kb HK). lra. intros j _ Hj. destruct (Nat.eq_dec j k); [contradiction|auto]. pose proof (ro0 kb HK). destruct (Nat.eq_dec k k); [lra|contradiction n; auto].
   exists (spg g (fun r => nth (3+r) v 0)). split; [|now apply sr_ok]. rewrite (Dm x x'). rewrite E. ring. intros j Hj. destruct (Nat.eq_dec j k) as [->|N]; auto.
 - destruct (S k Hk x x' B B' H E) as [v [V1 [V2 V3]]]. exists (spg g (fun r => nth (3+r) v 0)). split; [|now apply sr_ok]. unfold spg. pose proof (V3 3%nat) as A0. pose proof (V3 4%nat) as A1. pose proof (V3 5%nat) as A2. pose proof (V3 6%nat) as A3. cbn [Nat.add].
   replace (nth 3 (z x) 0) with (nth 3 (z x') 0+(x k-x' k)*nth 3 v 0) by lra. replace (nth 4 (z x) 0) with (nth 4 (z x') 0+(x k-x' k)*nth 4 v 0) by lra. replace (nth 5 (z x) 0) with (nth 5 (z x') 0+(x k-x' k)*nth 5 v 0) by lra. replace (nth 6 (z x) 0) with (nth 6 (z x') 0+(x k-x' k)*nth 6 v 0) by lra. ring. Qed.
Definition mel (m:nat) (x x':nat->R) (j:nat) := if Nat.ltb j m then x' j else x j.
Lemma mel_boite m x x' : boite 4 x -> boite 4 x' -> boite 4 (mel m x x'). Proof. intros B B' j Hj. unfold mel. destruct (Nat.ltb j m); auto. Qed.
Lemma mel_pas k t x x' : (k<4)%nat -> boite 4 x -> boite 4 x' -> exists s, spg g (fun r => nth (3+r) (z (mel k x x')) 0)-spg g (fun r => nth (3+r) (z (mel (S k) x x')) 0) = (x k-x' k)*s /\ Rabs (IZR (zz t)-s*u56)<=av t (sr k).
Proof. intros Hk B B'. destruct (colonne k t (mel k x x') (mel (S k) x x') Hk (mel_boite _ _ _ B B') (mel_boite _ _ _ B B')) as [s [S1 S2]].
 - intros j Hj Hn. unfold mel. destruct (Nat.ltb_spec j k),(Nat.ltb_spec j (S k)); auto; lia.
 - exists s. split; auto. rewrite S1. unfold mel. destruct (Nat.ltb_spec k k),(Nat.ltb_spec k (S k)); try lia. reflexivity. Qed.
Lemma prod_b A v V M : Rabs A<=M -> Rabs v<=V -> Rabs (A*v)<=M*V. Proof. intros H K. rewrite Rabs_mult. apply Rmult_le_compat; auto; apply Rabs_pos. Qed.
Theorem bil_lip x x' xi xi' M : boite 4 x -> boite 4 x' -> (forall k, (k<4)%nat -> Rabs (x k-x' k)<=M) -> (forall k, (k<4)%nat -> Rabs (xi k-xi' k)<=M) -> Rabs ((pi_ i x xi-Fi x xi)-(pi_ i x' xi'-Fi x' xi'))*UGr<=M*Som.
Proof. intros B B' HX HY. destruct (mel_pas 0 (U 0%nat) x x' ltac:(lia) B B') as [s0 [S0 A0]]. destruct (mel_pas 1 (U 1%nat) x x' ltac:(lia) B B') as [s1 [S1 A1]]. destruct (mel_pas 2 0%bigZ x x' ltac:(lia) B B') as [s2 [S2 A2]]. destruct (mel_pas 3 0%bigZ x x' ltac:(lia) B B') as [s3 [S3 A3]].
 pose proof (tg_ok 0 0%bigZ ltac:(lia)) as T0. pose proof (tg_ok 1 0%bigZ ltac:(lia)) as T1. pose proof (tg_ok 2 (U 2%nat) ltac:(lia)) as T2. pose proof (tg_ok 3 (U 3%nat) ltac:(lia)) as T3.
 destruct I as (_&Dm&_). assert (E0: z (mel 0 x x') = z x) by (apply Dm; intros j Hj; reflexivity). assert (E4: z (mel 4 x x') = z x'). { apply Dm. intros j Hj. unfold mel. destruct (Nat.ltb_spec j 4); auto; lia. }
 set (t0:=spg g (fun r => vr (cB F' 0 r))) in *. set (t1:=spg g (fun r => vr (cB F' 1 r))) in *. set (t2:=spg g (fun r => vr (cB F' 2 r))) in *. set (t3:=spg g (fun r => vr (cB F' 3 r))) in *.
 set (G:=fun y => spg g (fun r => nth (3+r) (z y) 0)). assert (ZX: G x-G x' = (x 0%nat-x' 0%nat)*s0+(x 1%nat-x' 1%nat)*s1+(x 2%nat-x' 2%nat)*s2+(x 3%nat-x' 3%nat)*s3). { unfold G. rewrite <- E0,<- E4. lra. }
 assert (FE: forall y eta, Fi y eta*UGr = (G y-spg g (fun r => pt F' eta r))*u56). { intros y eta. unfold Fi,UGr,G. replace (spg g (fun r => nth (3+r) (z y) 0-pt F' eta r)) with (spg g (fun r => nth (3+r) (z y) 0)-spg g (fun r => pt F' eta r)) by (unfold spg; ring). assert (0<IZR (2^20)) by (apply IZR_lt; lia). field. lra. }
 assert (PE: spg g (fun r => pt F' xi r)-spg g (fun r => pt F' xi' r) = (xi 0%nat-xi' 0%nat)*t0+(xi 1%nat-xi' 1%nat)*t1+(xi 2%nat-xi' 2%nat)*t2+(xi 3%nat-xi' 3%nat)*t3) by (unfold t0,t1,t2,t3,spg,pt; ring).
 set (ui:=fun k => IZR (zz (U k))). assert (UE: (pi_ i x xi-pi_ i x' xi')*UGr = ui 0%nat*(x 0%nat-x' 0%nat)+ui 1%nat*(x 1%nat-x' 1%nat)+ui 2%nat*(xi 2%nat-xi' 2%nat)+ui 3%nat*(xi 3%nat-xi' 3%nat)).
 { unfold ui,pi_. rewrite <- UGE. destruct i as [|[|[|[|j]]]]; try lia; cbn [Nat.eqb Nat.ltb Nat.leb]; change (zz 0%bigZ) with 0%Z; ring. }
 pose proof w0 as W0. rewrite <- (Rabs_right UGr) at 1 by lra. rewrite <- Rabs_mult.
 replace ((pi_ i x xi-Fi x xi-(pi_ i x' xi'-Fi x' xi'))*UGr) with ((pi_ i x xi-pi_ i x' xi')*UGr-(Fi x xi*UGr-Fi x' xi'*UGr)) by ring. rewrite UE,!FE.
 replace ((G x-spg g (fun r => pt F' xi r))*u56-(G x'-spg g (fun r => pt F' xi' r))*u56) with ((G x-G x')*u56-(spg g (fun r => pt F' xi r)-spg g (fun r => pt F' xi' r))*u56) by ring. rewrite ZX,PE.
 replace (ui 0%nat*(x 0%nat-x' 0%nat)+ui 1%nat*(x 1%nat-x' 1%nat)+ui 2%nat*(xi 2%nat-xi' 2%nat)+ui 3%nat*(xi 3%nat-xi' 3%nat)-(((x 0%nat-x' 0%nat)*s0+(x 1%nat-x' 1%nat)*s1+(x 2%nat-x' 2%nat)*s2+(x 3%nat-x' 3%nat)*s3)*u56-((xi 0%nat-xi' 0%nat)*t0+(xi 1%nat-xi' 1%nat)*t1+(xi 2%nat-xi' 2%nat)*t2+(xi 3%nat-xi' 3%nat)*t3)*u56))
  with ((x 0%nat-x' 0%nat)*(ui 0%nat-s0*u56)+(x 1%nat-x' 1%nat)*(ui 1%nat-s1*u56)+(xi 2%nat-xi' 2%nat)*(ui 2%nat+t2*u56)+(xi 3%nat-xi' 3%nat)*(ui 3%nat+t3*u56)+(xi 0%nat-xi' 0%nat)*(IZR (zz 0%bigZ)+t0*u56)+(xi 1%nat-xi' 1%nat)*(IZR (zz 0%bigZ)+t1*u56)+(x 2%nat-x' 2%nat)*(IZR (zz 0%bigZ)-s2*u56)+(x 3%nat-x' 3%nat)*(IZR (zz 0%bigZ)-s3*u56)) by (change (zz 0%bigZ) with 0%Z; ring).
 pose proof (prod_b _ _ _ _ (HX 0%nat ltac:(lia)) A0) as P0. pose proof (prod_b _ _ _ _ (HX 1%nat ltac:(lia)) A1) as P1. pose proof (prod_b _ _ _ _ (HX 2%nat ltac:(lia)) A2) as P2. pose proof (prod_b _ _ _ _ (HX 3%nat ltac:(lia)) A3) as P3.
 pose proof (prod_b _ _ _ _ (HY 0%nat ltac:(lia)) T0) as Q0. pose proof (prod_b _ _ _ _ (HY 1%nat ltac:(lia)) T1) as Q1. pose proof (prod_b _ _ _ _ (HY 2%nat ltac:(lia)) T2) as Q2. pose proof (prod_b _ _ _ _ (HY 3%nat ltac:(lia)) T3) as Q3.
 assert (DS: M*Som = M*av (U 0%nat) (sr 0%nat)+M*av (U 1%nat) (sr 1%nat)+M*av (U 2%nat) (tg 2%nat)+M*av (U 3%nat) (tg 3%nat)+M*av 0%bigZ (tg 0%nat)+M*av 0%bigZ (tg 1%nat)+M*av 0%bigZ (sr 2%nat)+M*av 0%bigZ (sr 3%nat)) by (unfold Som; ring). rewrite DS. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; [|exact P3]. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; [|exact P2]. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; [|exact Q1]. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; [|exact Q0].
 eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; [|exact Q3]. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; [|exact Q2]. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; [exact P0|exact P1]. Qed.
Lemma zero_ok : Rabs (Fi (fun _ => 0) (fun _ => 0))*UGr<=IZR (Z.abs (zz (fst d0)))+IZR (zz (snd d0)).
Proof. destruct I as (L&_&C&_). destruct (bien_ok F' HF) as (L1&_). destruct (long4 _ L1) as (c0&c1&c2&c3&E). destruct (comp4_ok _ _ (L (fun _ => 0)) C) as (a&b&c&d&E2&A&B&C'&D).
 assert (H: Rabs (spg g (fun r => nth (3+r) (z (fun _ => 0)) 0+-vr (cC F' r))*u56-IZR (zz (fst d0)))<=IZR (zz (snd d0))). { rewrite E,E2. cbn [combine map fst snd]. apply ps_ok; unfold cC; rewrite E; cbn [nth Nat.add]; rewrite <- vr_opp; apply (plus_ok P Sc HS HP); auto; apply ex_ok. }
 pose proof w0 as W0. rewrite <- (Rabs_right UGr) at 1 by lra. rewrite <- Rabs_mult. replace (Fi (fun _ => 0) (fun _ => 0)*UGr) with (spg g (fun r => nth (3+r) (z (fun _ => 0)) 0+-vr (cC F' r))*u56). rewrite abs_IZR.
 replace (spg g (fun r => nth (3+r) (z (fun _ => 0)) 0+-vr (cC F' r))*u56) with (IZR (zz (fst d0))+(spg g (fun r => nth (3+r) (z (fun _ => 0)) 0+-vr (cC F' r))*u56-IZR (zz (fst d0)))) by ring. eapply Rle_trans; [apply Rabs_triang|]. now apply Rplus_le_compat_l.
 unfold Fi,UGr. rewrite (spg_ext g (fun r => nth (3+r) (z (fun _ => 0)) 0-pt F' (fun _ => 0) r) (fun r => nth (3+r) (z (fun _ => 0)) 0+-vr (cC F' r))) by (intros; unfold pt; ring). assert (0<IZR (2^20)) by (apply IZR_lt; lia). field. lra. Qed.
Lemma zz_snd : 0<=(IZR (Z.abs (zz (fst d0)))+IZR (zz (snd d0)))*IZR (2^zz kb).
Proof. apply Rmult_le_pos. pose proof zero_ok. pose proof w0. pose proof (Rmult_le_pos _ _ (Rabs_pos (Fi (fun _ => 0) (fun _ => 0))) (Rlt_le _ _ H0)). lra. apply IZR_le. apply Z.pow_nonneg. lia. Qed.
(* le bilan : la partie propre se corrige avec un rapport 63/64, et reste dans la boite *)
Theorem bil_contracte x x' xi xi' M : boite 4 x -> boite 4 x' -> (forall k, (k<4)%nat -> Rabs (x k-x' k)<=M) -> (forall k, (k<4)%nat -> Rabs (xi k-xi' k)<=M) -> Rabs ((pi_ i x xi-Fi x xi)-(pi_ i x' xi'-Fi x' xi'))<=63/64*M.
Proof. intros B B' HX HY. pose proof (bil_lip x x' xi xi' M B B' HX HY) as H. pose proof bilan_num as N. rewrite Tot_eq in N. pose proof zz_snd as D. pose proof w0 as W0. assert (M0: 0<=M) by (eapply Rle_trans; [apply Rabs_pos|apply (HX 0%nat); lia]).
 apply Rmult_le_reg_r with UGr; auto. eapply Rle_trans; [exact H|]. replace (63/64*M*UGr) with (M*(63/64*UGr)) by ring. apply Rmult_le_compat_l; lra. Qed.
Theorem bil_reste x xi : boite 4 x -> boite 4 xi -> Rabs (pi_ i x xi-Fi x xi)<=63/64*ro.
Proof. intros B B'. pose proof (ro0 kb HK) as R0. assert (B0: boite 4 (fun _ => 0)) by (intros j _; lra). assert (Bd: forall y, boite 4 y -> forall k, (k<4)%nat -> Rabs (y k-0)<=ro) by (intros y By k Hk; rewrite Rminus_0_r; apply Rabs_le; now apply By).
 pose proof (bil_lip x (fun _ => 0) xi (fun _ => 0) ro B B0 (Bd x B) (Bd xi B')) as H. pose proof bilan_num as N. rewrite Tot_eq in N. pose proof zero_ok as Z. pose proof w0 as W0. assert (E: pi_ i (fun _ => 0) (fun _ => 0) = 0) by (unfold pi_; now destruct (Nat.ltb i 2)). rewrite E in H.
 apply Rmult_le_reg_r with UGr; auto. replace (pi_ i x xi-Fi x xi) with ((pi_ i x xi-Fi x xi-(0-Fi (fun _ => 0) (fun _ => 0)))+(-Fi (fun _ => 0) (fun _ => 0))) by ring. eapply Rle_trans. apply Rmult_le_compat_r. lra. apply Rabs_triang. rewrite Rabs_Ropp,Rmult_plus_distr_r.
 set (D:=IZR (Z.abs (zz (fst d0)))+IZR (zz (snd d0))) in *. assert (ED: D = ro*(D*IZR (2^zz kb))) by (unfold rho; assert (0<IZR (2^zz kb)) by (apply IZR_lt,p2; exact HK); field; lra). pose proof (Rmult_le_compat_l ro _ _ (Rlt_le _ _ R0) N) as K. rewrite Rmult_plus_distr_l,<- ED in K. lra. Qed.
End Bil.
