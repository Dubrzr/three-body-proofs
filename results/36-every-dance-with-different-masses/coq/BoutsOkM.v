(* Justesse des calculs aux deux bouts. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num SuiteM FlotM CodeM JetsM PenteM DJetsM MajoM ArcM ValeurM PassesM EtatM PointM BoutsM.
Import ListNotations. Open Scope R_scope.
Ltac bz := change (zz 0%bigZ) with 0%Z in *; change (zz 1%bigZ) with 1%Z in *; change (zz 2%bigZ) with 2%Z in *; change (zz 3%bigZ) with 3%Z in *; change (zz 4%bigZ) with 4%Z in *; change (zz 8%bigZ) with 8%Z in *; change (zz 9%bigZ) with 9%Z in *; change (zz (-1)%bigZ) with (-1)%Z in *; change (zz (-3)%bigZ) with (-3)%Z in *.
Section Ok.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation dans := (dans P Sc). Notation un := (un P).
Lemma un1_ok : inb 1 (un1 P Sc).
Proof. unfold un1. apply mk_ok; auto. rewrite shl by lia. bz. unfold Num.un. rewrite Z.mul_1_l,Rmult_1_l. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. lra. Qed.
Lemma posb_ok x B : inb x B -> posb B = true -> 0<x.
Proof. intros H E. pose proof (sgn_ok P Sc HP x B H) as K. unfold sgn in K. unfold posb in E. now rewrite E in K. Qed.
Lemma invb_ok x B : inb x B -> posb B = true -> inb (/x) (invb P Sc B).
Proof. intros H E. pose proof (e_pos _ _ _ _ H) as e0. pose proof (posb_ok x B H E) as X0. destruct H as [H _]. unfold posb in E. rewrite BigZ.spec_ltb in E. apply Z.ltb_lt in E. pose proof (un0 P HP) as U. unfold invb. cbv zeta. apply mk_ok; auto.
 rewrite BigZ.spec_add,!BigZ.spec_div,BigZ.spec_mul,BigZ.spec_sub,BigZ.spec_add,BigZ.spec_div,shl; rewrite BigZ.spec_mul; bz; [|lia]. rewrite Z.mul_1_l.
 set (m := zz (bm B)) in *. set (e := zz (be B)) in *. assert (ez: (0<=e)%Z) by (apply le_IZR; exact e0). assert (m0: (0<m)%Z) by lia.
 set (q := (2^(2*zz P)/m)%Z). pose proof (div_bas (2^(2*zz P)) m m0) as [A1 A2]. fold q in A1,A2. pose proof (div_bas ((q+1)*e) (m-e) ltac:(lia)) as [B1 B2]. set (f := ((q+1)*e/(m-e))%Z) in *.
 assert (Eu: IZR (2^(2*zz P)) = un*un). { unfold Num.un. rewrite <- mult_IZR,<- Z.pow_add_r by lia. do 2 f_equal; lia. } rewrite Eu in A1,A2. rewrite mult_IZR,plus_IZR,minus_IZR in B1,B2. rewrite plus_IZR.
 assert (mr: 0<IZR m) by now apply IZR_lt. assert (rr: 0<IZR m-IZR e) by (rewrite <- minus_IZR; apply IZR_lt; lia). apply Rabs_le_between in H. assert (XR: IZR m-IZR e<=x*un) by lra.
 assert (K: Rabs (/x*un-un*un/IZR m)<=(IZR q+1)*IZR e/(IZR m-IZR e)).
 { replace (/x*un-un*un/IZR m) with ((un*un/IZR m)*((IZR m-x*un)*/(x*un))) by (field; lra). rewrite Rabs_mult. rewrite (Rabs_right (un*un/IZR m)) by (apply Rle_ge,Rlt_le,Rmult_lt_0_compat; [nra|now apply Rinv_0_lt_compat]). unfold Rdiv at 2. rewrite Rmult_assoc. apply Rmult_le_compat.
   apply Rlt_le,Rmult_lt_0_compat; [nra|now apply Rinv_0_lt_compat]. apply Rabs_pos. lra. rewrite Rabs_mult. rewrite (Rabs_right (/(x*un))) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). apply Rmult_le_compat. apply Rabs_pos. apply Rlt_le,Rinv_0_lt_compat; lra. apply Rabs_le_between; lra. apply Rinv_le_contravar; lra. }
 apply Rabs_le_between in K. apply Rabs_le_between. lra. Qed.
Section Dep.
Variables lx m3b : BigZ.t. Variable mu:R. Hypotheses (L0:(0<=zz lx)%Z)(M0:0<mu)(EM:IZR (zz m3b) = 2*mu).
Definition lam := /IZR (2^zz lx).
Lemma lam0 : 0<lam. Proof. unfold lam. apply Rinv_0_lt_compat,IZR_lt,Z.pow_pos_nonneg; lia. Qed.
Lemma m3p : (0<zz m3b)%Z. Proof. apply lt_IZR. rewrite EM. lra. Qed.
Lemma linl x X c r : inb x X -> r = lam*(IZR (zz c)*x) -> inb r (lin Sc 1 lx c X 1).
Proof. intros H ->. replace (lam*(IZR (zz c)*x)) with (IZR (zz 1%bigZ)/IZR (2^zz lx)*(IZR (zz c)*x)/IZR (zz 1%bigZ)). apply lin_ok; auto; bz; lia. bz. unfold lam. field. apply Rgt_not_eq,IZR_lt,Z.pow_pos_nonneg; lia. Qed.
Lemma lin0 x X c k r : inb x X -> (0<zz k)%Z -> r = IZR (zz c)*x/IZR (zz k) -> inb r (lin Sc 1 0 c X k).
Proof. intros H K ->. replace (IZR (zz c)*x/IZR (zz k)) with (IZR (zz 1%bigZ)/IZR (2^zz 0%bigZ)*(IZR (zz c)*x)/IZR (zz k)). apply lin_ok; auto; bz; lia. bz. change (2^0)%Z with 1%Z. field. apply Rgt_not_eq,IZR_lt; auto. Qed.
Lemma comb0 c1 c2 c3 x1 x2 x3 X1 X2 X3 k r : inb x1 X1 -> inb x2 X2 -> inb x3 X3 -> (0<zz k)%Z -> r = (IZR (zz c1)*x1+IZR (zz c2)*x2+IZR (zz c3)*x3)/IZR (zz k) -> inb r (comb Sc 1 0 c1 c2 c3 X1 X2 X3 k).
Proof. intros H1 H2 H3 K ->. replace ((IZR (zz c1)*x1+IZR (zz c2)*x2+IZR (zz c3)*x3)/IZR (zz k)) with (IZR (zz 1%bigZ)/IZR (2^zz 0%bigZ)*(IZR (zz c1)*x1+IZR (zz c2)*x2+IZR (zz c3)*x3)/IZR (zz k)). apply comb_ok; auto; bz; lia. bz. change (2^0)%Z with 1%Z. field. apply Rgt_not_eq,IZR_lt; auto. Qed.
Variables X V:bo.
Lemma ux_ok x : inb x X -> inb (lam*(1+x)) (uxB P Sc lx X). Proof. intro H. unfold uxB. eapply linl. apply plus_ok; auto. apply un1_ok. exact H. bz. ring. Qed.
Lemma wx_ok x : inb x X -> inb (lam*(1-x)) (wxB P Sc lx X). Proof. intro H. unfold wxB. eapply linl. apply moins_ok; auto. apply un1_ok. exact H. bz. ring. Qed.
Lemma zx_ok : inb (lam*2) (zxB P Sc lx). Proof. unfold zxB. eapply linl. apply un1_ok. bz. ring. Qed.
Lemma m3b1 : IZR (zz (m3b+1)%bigZ) = 2*mu+1. Proof. rewrite BigZ.spec_add,plus_IZR,EM. bz. reflexivity. Qed.
Hypothesis Hok : okdep P Sc lx X = true.
Lemma dep_pos x : inb x X -> -1<x<1.
Proof. intro H. unfold okdep in Hok. rewrite !andb_true_iff in Hok. destruct Hok as [[h1 h2] _]. apply (posb_ok _ _ (ux_ok x H)) in h1. apply (posb_ok _ _ (wx_ok x H)) in h2. pose proof lam0 as l0. split; apply Rmult_lt_reg_l with lam; auto; lra. Qed.
Lemma depB_ok x v : inb x X -> inb v V -> dans (dep lam mu x v) (depB P Sc lx m3b X V).
Proof. intros Hx Hv p c. unfold depB. cbv zeta. rewrite tab_ok. pose proof (ux_ok x Hx) as U. pose proof (wx_ok x Hx) as W. pose proof zx_ok as Z. pose proof m3b1 as m1. pose proof m3p as mp.
 unfold okdep in Hok. rewrite !andb_true_iff in Hok. destruct Hok as [[h1 h2] h3]. pose proof (z0_ok P Sc HS HP) as z00. pose proof (mul_ok P Sc HS HP _ _ _ _ Hx Hv) as XV.
 assert (Uv: inb (((2*mu+1)*v-x*v)/(2*mu)) (comb Sc 1 0 (m3b+1) (-1) 0 V (mul P Sc X V) z0 m3b)). { eapply comb0; [exact Hv|exact XV|exact z00|exact mp|]. rewrite m1,EM. bz. f_equal. ring. }
 assert (Wv: inb ((-(x*v)-3*v)/2) (comb Sc 1 0 (-1) (-3) 0 (mul P Sc X V) V z0 2)). { eapply comb0; [exact XV|exact Hv|exact z00|bz; lia|]. bz. f_equal. ring. }
 destruct p,c; unfold dep; auto; try (apply invb_ok; assumption). apply plus_ok; auto. Qed.
Lemma bon_dep x v : -1<x<1 -> bon (dep lam mu x v).
Proof. intro H. pose proof lam0 as l0. assert (0<lam*(1+x)) by (apply Rmult_lt_0_compat; lra). assert (0<lam*(1-x)) by (apply Rmult_lt_0_compat; lra). split; [|cbn; repeat split; ring].
 intros [| |]; cbn [dep]; split; try (apply Rinv_0_lt_compat; lra); field; lra. Qed.
Lemma typ_dep x v : -1<x<1 -> typ 1 (dep lam mu x v).
Proof. intro H. pose proof lam0 as l0. split. unfold aire; cbn. ring. unfold ps; cbn. assert (0<lam*(1+x)) by (apply Rmult_lt_0_compat; lra). assert (0<lam*(1-x)) by (apply Rmult_lt_0_compat; lra). nra. Qed.
(* pentes de l'etat initial *)
Variables (rn rb:BigZ.t). Hypotheses (R0:(0<=zz rn)%Z)(R1':(0<=zz rb)%Z).
Definition rho := IZR (zz rn)/IZR (2^zz rb).
Lemma dep_pentes x x' v v' t1 t2 : inb x X -> inb x' X -> inb v V -> inb v' V -> x-x' = t1 -> v-v' = -rho*t1+t2 ->
 let D := dvB P Sc m3b X in let E := d1B Sc rn rb (dxB P Sc lx m3b (depB P Sc lx m3b X V) V) D in
 exists d1 d2, dans d1 E /\ dans d2 D /\ forall p c, dep lam mu x v p c-dep lam mu x' v' p c = d1 p c*t1+d2 p c*t2.
Proof. intros Hx Hx' Hv Hv' T1 T2 D E. pose proof m3b1 as m1. pose proof m3p as mp. pose proof (z0_ok P Sc HS HP) as z00. pose proof (dep_pos x Hx) as px. pose proof (dep_pos x' Hx') as px'. pose proof lam0 as l0.
 assert (p1: 0<lam*(1+x)) by (apply Rmult_lt_0_compat; lra). assert (p2: 0<lam*(1-x)) by (apply Rmult_lt_0_compat; lra). assert (p1': 0<lam*(1+x')) by (apply Rmult_lt_0_compat; lra). assert (p2': 0<lam*(1-x')) by (apply Rmult_lt_0_compat; lra).
 set (dv := fun (p:pa) (c:co) => match p,c with A3,CV => (2*mu+1-x')/(2*mu) | A2,CV => -(x'+3)/2 | A1,CV => (2*mu+1-x')/(2*mu)+-(x'+3)/2 | _,_ => 0 end).
 set (dx := fun (p:pa) (c:co) => match p,c with A3,CX => lam | A3,CV => -v/(2*mu) | A3,CG => -(lam*(/(lam*(1+x))*/(lam*(1+x')))) | A2,CX => -lam | A2,CV => -v/2 | A2,CG => lam*(/(lam*(1-x))*/(lam*(1-x'))) | A1,CV => -v/(2*mu)+-v/2 | _,_ => 0 end).
 assert (HD: dans dv D). { intros p c. unfold D,dvB. cbv zeta. rewrite tab_ok. pose proof un1_ok as o1.
   assert (a1: inb ((2*mu+1-x')/(2*mu)) (comb Sc 1 0 (m3b+1) (-1) 0 (un1 P Sc) X z0 m3b)). { eapply comb0; [exact o1|exact Hx'|exact z00|exact mp|]. rewrite m1,EM. bz. f_equal. ring. }
   assert (a2: inb (-(x'+3)/2) (comb Sc 1 0 (-1) (-3) 0 X (un1 P Sc) z0 2)). { eapply comb0; [exact Hx'|exact o1|exact z00|bz; lia|]. bz. f_equal. ring. }
   destruct p,c; unfold dv; auto. now apply plus_ok. }
 pose proof (depB_ok x v Hx Hv) as S1. pose proof (depB_ok x' v' Hx' Hv') as S2.
 assert (HX: dans dx (dxB P Sc lx m3b (depB P Sc lx m3b X V) V)). { intros p c. unfold dxB. cbv zeta. rewrite tab_ok. pose proof un1_ok as o1.
   assert (la: inb lam (lin Sc 1 lx 1 (un1 P Sc) 1)). { eapply linl. exact o1. bz. ring. }
   assert (a1: inb (-v/(2*mu)) (lin Sc 1 0 (-1) V m3b)). { eapply lin0; [exact Hv|exact mp|]. rewrite EM. bz. f_equal. ring. }
   assert (a2: inb (-v/2) (lin Sc 1 0 (-1) V 2)). { eapply lin0; [exact Hv|bz; lia|]. bz. f_equal. ring. }
   pose proof (S1 A3 CG) as g1. pose proof (S2 A3 CG) as g2. pose proof (S1 A2 CG) as g3. pose proof (S2 A2 CG) as g4. cbn [dep] in g1,g2,g3,g4.
   destruct p,c; unfold dx; auto; try (apply plus_ok; auto; fail); try (apply opp_ok; auto); repeat (apply mul_ok; auto). }
 exists (fun p c => dx p c+-rho*dv p c),dv. split; [|split; auto].
 - intros p c. unfold E,d1B. rewrite tab_ok. apply plus_ok; [exact HS|exact HP|apply HX|]. replace (-rho*dv p c) with (IZR (zz rn)/IZR (2^zz rb)*(IZR (zz (-1)%bigZ)*dv p c)/IZR (zz 1%bigZ)). apply lin_ok; auto; bz; lia. bz. unfold rho. field. apply Rgt_not_eq,IZR_lt,Z.pow_pos_nonneg; lia.
 - assert (Ex: x = x'+t1) by lra. assert (Ev: v = v'+(-rho*t1+t2)) by lra. intros p c. destruct p,c; unfold dep,dx,dv; try ring.
   + rewrite Ex. ring. + rewrite Ex at 1. rewrite Ev. field. lra. + rewrite <- T1. field. lra.
   + rewrite Ex. ring. + rewrite Ex at 1. rewrite Ev. field. + rewrite <- T1. field. lra.
   + rewrite Ex at 1 2. rewrite Ev. field. lra. Qed.
End Dep.
Lemma dya_ok P0 m0 : (zz P<=zz P0)%Z -> inb (IZR (zz m0)/IZR (2^zz P0)) (dya P Sc P0 m0).
Proof. intro H. unfold dya. apply mk_ok; auto. rewrite BigZ.spec_shiftr,BigZ.spec_sub,sr by lia. bz. pose proof (div_bas (zz m0) (2^(zz P0-zz P)) ltac:(apply Z.pow_pos_nonneg; lia)) as [A B].
 replace (IZR (zz m0)/IZR (2^zz P0)*un) with (IZR (zz m0)/IZR (2^(zz P0-zz P))). apply Rabs_le_between. lra.
 unfold Num.un. replace (zz P0) with ((zz P0-zz P)+zz P)%Z at 2 by ring. rewrite Z.pow_add_r by lia. rewrite mult_IZR. field. split; apply Rgt_not_eq,IZR_lt,Z.pow_pos_nonneg; lia. Qed.
End Ok.
