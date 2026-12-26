(* Un seul passage au milieu de la paire, pour toute la fenetre de depart : ce que le controle garantit a la sortie. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen3 ModCode PasCode2 ModRing ModRing2 ModPas ModSol CertC CertOK Lift Phy Depart. Import ListNotations. Open Scope R_scope.
Definition T1 := duree l0.
Lemma pos_l : forall q, In q l0 -> 0<TT (fst q).
Proof. pose proof posl_ok as H. unfold posl in H. rewrite forallb_forall in H. intros q Hq. specialize (H q Hq). rewrite BigZ.spec_ltb in H. apply Z.ltb_lt in H. apply (TT0 (fst q)). exact H. Qed.
Lemma T1_pos : 0<=T1. Proof. unfold T1. assert (G: forall m, (forall q, In q m -> 0<TT (fst q)) -> 0<=duree m). { induction m as [|r m Im]; intro H; cbn [duree]. lra. pose proof (H r (or_introl eq_refl)). specialize (Im (fun q Hq => H q (or_intror Hq))). lra. } apply G,pos_l. Qed.
Strategy opaque [X0 chaine verif depart l0]. Strategy expand [res X1].
Section Ab.
Variables a b : R. Hypotheses (Ha:Rabs a<=1)(Hb:Rabs b<=1).
Notation u1 := (Num.un P). Notation im := (inm P 6%bigZ a b). Notation i0 := (in0 a b).
Lemma W0_ : (0<=zz 6%bigZ)%Z. Proof. vm_compute. discriminate. Qed.
Lemma ge_ok x m n d : i0 x m -> ge m n d = true -> iz n/iz d<=x.
Proof. intros H E. unfold ge in E. apply andb_true_iff in E as [E1 E2]. rewrite BigZ.spec_leb in E1. apply Z.leb_le,IZR_le in E1. rewrite BigZ.spec_ltb in E2. apply Z.ltb_lt,IZR_lt in E2. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2,BigZ.spec_mul,!mult_IZR in E1 by exact ModPas.P0. fold (Num.un P) in E1. pose proof (min_ok a b Ha Hb x m H) as [K _]. pose proof (u10 P ModPas.P0) as U. change (iz 0%bigZ) with 0 in E2.
 apply Rle_trans with (iz (minm m)/u1); auto. apply Rmult_le_reg_r with (iz d*u1). now apply Rmult_lt_0_compat. replace (iz n/iz d*(iz d*u1)) with (iz n*u1) by (field; lra). replace (iz (minm m)/u1*(iz d*u1)) with (iz d*iz (minm m)) by (field; lra). exact E1. Qed.
Lemma le_ok x m n d : i0 x m -> le m n d = true -> x<=iz n/iz d.
Proof. intros H E. unfold le in E. apply andb_true_iff in E as [E1 E2]. rewrite BigZ.spec_leb in E1. apply Z.leb_le,IZR_le in E1. rewrite BigZ.spec_ltb in E2. apply Z.ltb_lt,IZR_lt in E2. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2,BigZ.spec_mul,!mult_IZR in E1 by exact ModPas.P0. fold (Num.un P) in E1. pose proof (min_ok a b Ha Hb x m H) as [_ K]. pose proof (u10 P ModPas.P0) as U. change (iz 0%bigZ) with 0 in E2.
 apply Rle_trans with (iz (maxm m)/u1); auto. apply Rmult_le_reg_r with (iz d*u1). now apply Rmult_lt_0_compat. replace (iz n/iz d*(iz d*u1)) with (iz n*u1) by (field; lra). replace (iz (maxm m)/u1*(iz d*u1)) with (iz d*iz (maxm m)) by (field; lra). exact E1. Qed.
Lemma er1_mul e s : ModRing.er1 b (map (BigZ.mul e) s) = iz e*ModRing.er1 b s. Proof. induction s as [|c s Is]; cbn [map ModRing.er1]. ring. rewrite BigZ.spec_mul,mult_IZR,Is. ring. Qed.
Lemma bord_v e l : a = iz e -> ModRing.er1 b (fold_right (fun r s => add1 r (map (BigZ.mul e) s)) [] l) = ModRing.er2 a b l.
Proof. intro E. induction l as [|r l IH]; cbn [fold_right ModRing.er2]. reflexivity. rewrite (add1_ok b),er1_mul,<- E,<- IH. reflexivity. Qed.
Lemma bord_ok x m e : a = iz e -> i0 x m -> i0 x (bord e m).
Proof. intros E H. unfold bord,in0 in *. cbn [pc pe mkm ModRing.er2]. rewrite Rmult_0_r,Rplus_0_r,(bord_v e (pc m) E). exact H. Qed.
Definition Sortie (y:vec) := 95.8<=y 2%nat<=96.1 /\ 6/100<=y 3%nat<=507/1000 /\ -44/1000<=y 3%nat^2/6*y 2%nat-4<=44/1000 /\ (a = -1 -> y 3%nat^2/6*y 2%nat-4<=-145/10000) /\ (a = 1 -> 4/1000<=y 3%nat^2/6*y 2%nat-4) /\ 73/10<=y 0%nat<=76/10 /\ 15/100<=2*y 0%nat*y 1%nat<=42/100.
Definition verif2 (Z:list mo) := (let z := gx 2 Z in let W := gx 3 Z in let h := em Z in let r := rayon 8 6 Z in let q := qm Z in
 ge z 958 10 && le z 961 10 && ge W 1 100 && le W 845 10000 && ge h (-44) 1000 && le h 44 1000 && le (bord (-1) h) (-145) 10000 && ge (bord 1 h) 4 1000 && ge r 73 10 && le r 76 10 && ge q 15 100 && le q 42 100)%bigZ.
Lemma verif_eq Y : verif Y = verif2 (map (ren 6%bigZ) Y). Proof. reflexivity. Qed.
Lemma iz_v c n : zz c = n -> iz c = IZR n. Proof. now intros <-. Qed.
Lemma verif_ok (Z:list mo) (y0 y1 y2 y3:R) : i0 y2 (gx 2 Z) -> i0 (y3/6) (gx 3 Z) -> i0 (y3^2/6*y2-4) (em Z) -> i0 y0 (rayon 8 6 Z) -> i0 (2*y0*y1) (qm Z) -> verif2 Z = true ->
 95.8<=y2<=96.1 /\ 6/100<=y3<=507/1000 /\ -44/1000<=y3^2/6*y2-4<=44/1000 /\ (a = -1 -> y3^2/6*y2-4<=-145/10000) /\ (a = 1 -> 4/1000<=y3^2/6*y2-4) /\ 73/10<=y0<=76/10 /\ 15/100<=2*y0*y1<=42/100.
Proof. intros H2 H3 He Hr Hq R. unfold verif2 in R. cbv zeta in R. do 11 (apply andb_true_iff in R; let H := fresh "V" in destruct R as [R H]).
 pose proof (ge_ok _ _ _ _ H2 R) as K1. pose proof (le_ok _ _ _ _ H2 V9) as K2. pose proof (ge_ok _ _ _ _ H3 V8) as K3. pose proof (le_ok _ _ _ _ H3 V7) as K4. pose proof (ge_ok _ _ _ _ He V6) as K5. pose proof (le_ok _ _ _ _ He V5) as K6.
 pose proof (ge_ok _ _ _ _ Hr V2) as K9. pose proof (le_ok _ _ _ _ Hr V1) as K10. pose proof (ge_ok _ _ _ _ Hq V0) as K11. pose proof (le_ok _ _ _ _ Hq V) as K12.
 assert (K7: a = -1 -> y3^2/6*y2-4<=iz (-145)/iz 10000) by (intro Ea; refine (le_ok _ _ _ _ (bord_ok _ _ (-1)%bigZ Ea He) V4)). assert (K8: a = 1 -> iz 4/iz 1000<=y3^2/6*y2-4) by (intro Ea; refine (ge_ok _ _ _ _ (bord_ok _ _ 1%bigZ Ea He) V3)).
 clear R V V0 V1 V2 V3 V4 V5 V6 V7 V8 V9 H2 H3 He Hr Hq.
 rewrite (iz_v 958 958 eq_refl),(iz_v 10 10 eq_refl) in K1. rewrite (iz_v 961 961 eq_refl),(iz_v 10 10 eq_refl) in K2. rewrite (iz_v 1 1 eq_refl),(iz_v 100 100 eq_refl) in K3. rewrite (iz_v 845 845 eq_refl),(iz_v 10000 10000 eq_refl) in K4. rewrite (iz_v (-44) (-44) eq_refl),(iz_v 1000 1000 eq_refl) in K5. rewrite (iz_v 44 44 eq_refl),(iz_v 1000 1000 eq_refl) in K6.
 rewrite (iz_v (-145) (-145) eq_refl),(iz_v 10000 10000 eq_refl) in K7. rewrite (iz_v 4 4 eq_refl),(iz_v 1000 1000 eq_refl) in K8. rewrite (iz_v 73 73 eq_refl),(iz_v 10 10 eq_refl) in K9. rewrite (iz_v 76 76 eq_refl),(iz_v 10 10 eq_refl) in K10. rewrite (iz_v 15 15 eq_refl),(iz_v 100 100 eq_refl) in K11. rewrite (iz_v 42 42 eq_refl),(iz_v 100 100 eq_refl) in K12.
 split; [lra|]. split; [lra|]. split; [lra|]. split; [intro Ea; specialize (K7 Ea); lra|]. split; [intro Ea; specialize (K8 Ea); lra|]. split; lra. Qed.
Lemma suivi x X Y : Inv x -> dansX a b (lift (fun _ => x) 0) X -> chaine 8 36 8 l0 X = Some Y -> dansX a b (lift (mv x) T1) Y.
Proof. intros I D E1. assert (D0: dansX a b (lift (mv x) 0) X). { destruct D as [Lx D]. split; auto. intros i Hi. replace (lift (mv x) 0 i) with (lift (fun _ => x) 0 i). now apply D. pose proof (mv_0 x I) as M. unfold lift. rewrite !M by lia. reflexivity. }
 assert (Sk: solK (lift (mv x)) (-1) (T1+1)). { apply lift_sol. intros t Ht i Hi. now apply mv_d. intros t Ht. apply (mv_I x t I). }
 assert (Rk: forall t, -1<t<T1+1 -> relk (lift (mv x) t)). { intros t Ht. destruct (mv_I x t I) as [_ [r0 [k0 [Ek _]]]]. assert (Rr: ray (lift (mv x) t) = mv x t 0%nat). { unfold ray. pose proof (l_r1 (mv x) t) as Q. unfold r1_ in Q. lra. } unfold relk. rewrite Rr. cbn [lift]. set (rr := mv x t 0%nat) in *. set (z := mv x t 2%nat) in *. set (k := mv x t 5%nat) in *. assert (Pz: 0<rr*rr+z*z) by nra. split; auto.
   assert (Qk: k*k*(rr*rr+z*z) = 1) by (rewrite <- Ek; ring). assert (S0: 0<sqrt (rr*rr+z*z)) by (apply sqrt_lt_R0; auto). pose proof (sqrt_sqrt (rr*rr+z*z) (Rlt_le _ _ Pz)) as SS. set (s := sqrt (rr*rr+z*z)) in *. assert (Ks: (k*s-1)*(k*s+1) = 0) by (replace ((k*s-1)*(k*s+1)) with (k*k*(s*s)-1) by ring; rewrite SS,Qk; ring). apply Rmult_integral in Ks. assert (0<k*s) by (apply Rmult_lt_0_compat; auto). apply Rmult_eq_reg_r with s; [|lra]. rewrite Rinv_l by lra. lra. }
 pose proof T1_pos as TP. pose proof (chaine_ok a b Ha Hb 8 36 8 l0 X Y (lift (mv x)) (-1) (T1+1) 0 Sk Rk ltac:(lra) E1 ltac:(unfold T1; lra) pos_l D0) as F. rewrite Rplus_0_l in F. exact F. Qed.
Lemma lecture (m:R->vec) t Y : dansX a b (lift m t) Y -> verif Y = true -> Sortie (m t).
Proof. intros [Ly F] R. rewrite verif_eq in R. set (Z := map (ren 6%bigZ) Y) in R. assert (HZ: forall i, (i<8)%nat -> im (lift m t i) (gx i Z)). { intros i Hi. unfold gx,Z. rewrite (nth_indep _ m0 (ren 6%bigZ m0)) by (rewrite map_length; lia). rewrite map_nth. apply ren_in; auto. exact W0_. } clearbody Z. clear Ly F.
 pose proof (fun x y m n => m_mul P 6%bigZ 8 ModPas.P0 W0_ a b Ha Hb x y m n) as Mu. pose proof (fun x y m n => m_su P 6%bigZ W0_ a b Ha Hb x y m n) as Su. pose proof (fun x y m n => m_ad P 6%bigZ W0_ a b Ha Hb x y m n) as Ad. pose proof (fun c x m => m_fa P 6%bigZ W0_ a b Ha Hb c x m) as Fa.
 assert (Q4: im 4 (cste 6%bigZ quatre)) by (apply m_const; auto; [exact W0_|now rewrite qQ]).
 pose proof (HZ 0%nat ltac:(lia)) as I0. pose proof (HZ 1%nat ltac:(lia)) as I1. pose proof (HZ 2%nat ltac:(lia)) as I2. pose proof (HZ 3%nat ltac:(lia)) as I3. pose proof (HZ 5%nat ltac:(lia)) as I5. pose proof (HZ 6%nat ltac:(lia)) as I6. pose proof (l_r1 m t) as Lr. pose proof (l_q2 m t) as Lq. unfold r1_ in Lr. unfold q2_ in Lq.
 change (lift m t 2%nat) with (m t 2%nat) in I2. change (lift m t 3%nat) with (m t 3%nat/6) in I3. unfold Sortie. apply (verif_ok Z (m t 0%nat) (m t 1%nat) (m t 2%nat) (m t 3%nat)); auto.
 - exact (in_in0 a b _ _ _ I2).
 - exact (in_in0 a b _ _ _ I3).
 - apply (in_in0 a b 6%bigZ). replace (m t 3%nat^2/6*m t 2%nat-4) with (IZR 6*(m t 3%nat/6*(m t 3%nat/6)*m t 2%nat)-4) by field. unfold em. apply Su; auto.
 - apply (in_in0 a b 6%bigZ). replace (m t 0%nat) with (4+(m t 0%nat-4)) by ring. rewrite <- Lr. unfold rayon. apply Ad; auto.
 - apply (in_in0 a b 6%bigZ). rewrite <- Lq. unfold qm. apply Su; auto. Qed.
Lemma assemble (o0:option (list mo)) (F:list mo->option (list mo)) (v:list mo->bool) (Q:Prop) : (match match o0 with Some X => F X | None => None end with Some Y => v Y | None => false end) = true -> (forall X Y, o0 = Some X -> F X = Some Y -> v Y = true -> Q) -> Q.
Proof. destruct o0 as [X|]; [|discriminate]. destruct (F X) as [Y|] eqn:E; [|discriminate]. intros V H. exact (H X Y eq_refl E V). Qed.
Theorem passage r p : r = rc+b*dl -> p = p0+a*Pp -> Sortie (mv (Dep r p) T1).
Proof. intros Er Ep. refine (assemble X0 (fun X => chaine 8 36 8 l0 X) verif _ res_ok _). intros X Y E0 E1 R. destruct (depart_ok a b X r p Ha Hb E0 Er Ep) as [B D].
 exact (lecture (mv (Dep r p)) T1 Y (suivi (Dep r p) X Y (Inv_Dep r p B) D E1) R). Qed.
End Ab.
