(* Valeurs au bout d'un pas, encadrement sur tout le pas, alignements ; justesse de pas1 et pas2. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num SuiteM FlotM CodeM JetsM PenteM DJetsM MajoM ArcM.
Import ListNotations. Open Scope R_scope.
Lemma sl_sum f N : sl (Rv f (S N)) = sum_f_R0 (fun k => f k*1^k) N.
Proof. induction N as [|N IH]. simpl. ring. rewrite tech5,<- IH. cbn [Rv sl]. rewrite pow1. ring. Qed.
Definition saut mu h (y:etat) := Y mu h y 1.
Section Ok.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc).
Definition dans (y:etat) (st:eb) := forall p c, inb (y p c) (st p c).
Lemma vq_un z : vq z*un P = IZR (zz z*2^(zz P-40)).
Proof. pose proof q0. unfold vq,un. replace (2^zz P)%Z with (2^(zz P-40)*2^40)%Z by (rewrite <- Z.pow_add_r by lia; f_equal; lia). rewrite !mult_IZR. field. lra. Qed.
Lemma shlP z : zz (BigZ.shiftl z (P-40)%bigZ) = (zz z*2^(zz P-40))%Z.
Proof. rewrite shl; rewrite BigZ.spec_sub; change (zz 40%bigZ) with 40%Z. reflexivity. lia. Qed.
Lemma fin_ok f z L N n1 : borne f (vq z) -> Forall2 inb (Rv f (S N)) L -> zz n1 = (3*Z.of_nat (S N))%Z -> inb (PSeries f 1) (elarg Sc (som Sc L 0 0) (BigZ.succ (BigZ.shiftr (BigZ.shiftl z (P-40)) n1))%bigZ).
Proof. intros B H E. apply elarg_ok with (x := 0+sl (Rv f (S N))); auto.
 - apply som_ok; auto. change (zz 0%bigZ) with 0%Z. rewrite Rmult_0_l,Rminus_0_r,Rabs_R0. lra.
 - pose proof (un0 P HP) as U. rewrite Rplus_0_l,sl_sum. pose proof (reste f (vq z) 1 N B ltac:(rewrite Rabs_R1; lra)) as K. rewrite Rabs_R1 in K.
   rewrite BigZ.spec_succ,BigZ.spec_shiftr,shlP,E. eapply Rle_trans; [apply Rmult_le_compat_r; [lra|exact K]|]. rewrite Rmult_assoc,vq_un. pose proof (succ_div (zz z*2^(zz P-40)) (3*Z.of_nat (S N)) ltac:(lia)) as D. eapply Rle_trans; [|exact D]. apply Req_le.
   replace (2^(3*Z.of_nat (S N)))%Z with (8^Z.of_nat (S N))%Z by (rewrite Z.pow_mul_r by lia; reflexivity). rewrite <- pow_IZR. unfold Rdiv. rewrite Rmult_1_l,pow_inv. ring. Qed.
(* fonction a 15 composantes *)
Lemma fin1_ok (F:pa->co->nat->R) Z L N n1 : (forall p c, borne (F p c) (vq (Z p c))) -> (forall p c, Forall2 inb (Rv (F p c) (S N)) (L p c)) -> zz n1 = (3*Z.of_nat (S N))%Z -> dans (fun p c => PSeries (F p c) 1) (fin1 P Sc n1 L Z).
Proof. intros H K E p c. unfold fin1. rewrite tab_ok. now apply fin_ok with N. Qed.
Lemma tube_gen x y z B k n q : (0<=n)%Z -> 0<=k -> k = IZR q/IZR (2^n) -> inb x B -> Rabs (y-x)<=k*(vq z-Rabs x) -> Rabs (y-x)*un P <= IZR (Z.succ (Z.shiftr (q*(zz z*2^(zz P-40)-Z.abs (zz (bm B))+zz (be B))) n)).
Proof. intros Hn Hk E [H _] K. pose proof (un0 P HP) as U. eapply Rle_trans; [apply Rmult_le_compat_r; [lra|exact K]|]. eapply Rle_trans; [|apply succ_div; auto].
 rewrite mult_IZR,plus_IZR,minus_IZR,abs_IZR,<- vq_un. replace (IZR q*(vq z*un P-Rabs (IZR (zz (bm B)))+IZR (zz (be B)))/IZR (2^n)) with (k*(vq z*un P-Rabs (IZR (zz (bm B)))+IZR (zz (be B)))) by (rewrite E; unfold Rdiv; ring).
 rewrite Rmult_assoc. apply Rmult_le_compat_l; auto. rewrite Rmult_minus_distr_r. assert (Rabs (IZR (zz (bm B)))<=Rabs x*un P+IZR (zz (be B))). { rewrite <- (Rabs_right (un P)) by lra. rewrite <- Rabs_mult. replace (IZR (zz (bm B))) with (x*un P-(x*un P-IZR (zz (bm B)))) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. } lra. Qed.
Section Pas.
Variable mu:ms. Variables h:R. Variables y:etat. Variable Z:mz. Variable st:eb.
Notation M := (fun p c => vq (Z p c)).
Hypotheses (h0:0<h)(HM:majo mu h y M)(Hy:dans y st).
Lemma tube_ok s : 0<=s<=1 -> dans (Y mu h y s) (tube P Sc st Z).
Proof. intros Hs p c. unfold tube. rewrite tab_ok. apply elarg_ok with (x := y p c); auto. rewrite BigZ.spec_succ,BigZ.spec_shiftr,BigZ.spec_add,BigZ.spec_sub,BigZ.spec_abs,shlP. change (zz 3%bigZ) with 3%Z.
 pose proof (tube_gen (y p c) (Y mu h y s p c) (Z p c) (st p c) (1/8) 3 1 ltac:(lia) ltac:(lra) ltac:(change (2^3)%Z with 8%Z; lra) (Hy p c)) as T. rewrite Z.mul_1_l in T. apply T.
 pose proof (ecart_fin mu h y _ (Rlt_le _ _ h0) HM p c s ltac:(rewrite Rabs_right; lra)) as E. unfold Y. eapply Rle_trans; [exact E|]. rewrite (Rabs_right s) by lra. apply Rmult_le_compat_r. pose proof (Nf_terme (coef mu h y p c) 0) as W. simpl in W. rewrite coef_0 in W. pose proof (bF mu h y _ (Rlt_le _ _ h0) HM p c 0%nat) as W2. cbv beta in W2. lra. lra. Qed.
Lemma tubeF_ok s : 0<=s<=9/8 -> dans (Y mu h y s) (tubeF P Sc st Z).
Proof. intros Hs p c. unfold tubeF. rewrite tab_ok. apply elarg_ok with (x := y p c); auto. rewrite BigZ.spec_succ,BigZ.spec_shiftr,BigZ.spec_mul,BigZ.spec_add,BigZ.spec_sub,BigZ.spec_abs,shlP. change (zz 6%bigZ) with 6%Z. change (zz 9%bigZ) with 9%Z.
 pose proof (tube_gen (y p c) (Y mu h y s p c) (Z p c) (st p c) (9/64) 6 9 ltac:(lia) ltac:(lra) ltac:(change (2^6)%Z with 64%Z; lra) (Hy p c)) as T. apply T.
 pose proof (ecart_fin mu h y _ (Rlt_le _ _ h0) HM p c s ltac:(rewrite Rabs_right; lra)) as E. unfold Y. eapply Rle_trans; [exact E|]. rewrite (Rabs_right s) by lra. apply Rmult_le_compat_r. pose proof (Nf_terme (coef mu h y p c) 0) as W. simpl in W. rewrite coef_0 in W. pose proof (bF mu h y _ (Rlt_le _ _ h0) HM p c 0%nat) as W2. cbv beta in W2. lra. lra. Qed.
End Pas.
(* signes *)
Lemma sgn_ok x B : inb x B -> match sgn B with Gt => 0<x | Lt => x<0 | Eq => True end.
Proof. intros [H _]. pose proof (un0 P HP) as U. apply Rabs_le_between in H. unfold sgn. destruct (BigZ.ltb (be B) (bm B)) eqn:E.
 - rewrite BigZ.spec_ltb in E. apply Z.ltb_lt,IZR_lt in E. apply Rmult_lt_reg_r with (un P); auto. lra.
 - destruct (BigZ.ltb (be B) (-bm B)) eqn:E'; auto. rewrite BigZ.spec_ltb,BigZ.spec_opp in E'. apply Z.ltb_lt,IZR_lt in E'. rewrite opp_IZR in E'. apply Rmult_lt_reg_r with (un P); auto. lra. Qed.
Lemma moins_ok x y B C : inb x B -> inb y C -> inb (x-y) (moins Sc B C). Proof. intros. unfold moins,Rminus. apply plus_ok; auto. now apply opp_ok. Qed.
Lemma aire_ok y st : dans y st -> inb (aire y) (aireB P Sc st). Proof. intro H. unfold aire,aireB. apply moins_ok; apply mul_ok; auto; apply H. Qed.
Lemma daire_ok y st : dans y st -> inb (daire y) (daireB P Sc st). Proof. intro H. unfold daire,daireB. apply moins_ok; apply plus_ok; auto; apply mul_ok; auto; apply H. Qed.
Lemma ps_ok y st p q : dans y st -> inb (ps y p q) (psB P Sc st p q). Proof. intro H. unfold ps,psB. apply plus_ok; auto; apply mul_ok; auto; apply H. Qed.
Lemma typB_ok y st k : dans y st -> typB P Sc st = Some k -> aire y = 0 -> typ k y.
Proof. intros H E A. pose proof (sgn_ok _ _ (ps_ok y st A3 A2 H)) as h1. pose proof (sgn_ok _ _ (ps_ok y st A2 A1 H)) as h2. pose proof (sgn_ok _ _ (ps_ok y st A3 A1 H)) as h3. unfold typB in E.
 destruct (sgn (psB P Sc st A3 A2)); destruct (sgn (psB P Sc st A2 A1)); destruct (sgn (psB P Sc st A3 A1)); inversion E; subst; split; auto. Qed.
Section Al.
Variables (mu:ms) (h:R). Variables y M:etat. Hypotheses (h0:0<h)(HM:majo mu h y M)(By:bon y)(Hg:forall p, M p CG<=2*y p CG).
Variables st st1 T:eb. Hypotheses (H0:dans y st)(H1:dans (Y mu h y 1) st1)(HT:forall s, 0<=s<=1 -> dans (Y mu h y s) T).
Lemma dsg : sgn (daireB P Sc T) <> Eq -> exists e, (e = 1 \/ e = -1) /\ forall s, 0<=s<=1 -> 0<e*daire (Y mu h y s).
Proof. intro N. destruct (sgn (daireB P Sc T)) eqn:E; [congruence|exists (-1)|exists 1]; (split; [auto|]); intros s Hs; pose proof (sgn_ok _ _ (daire_ok _ _ (HT s Hs))) as K; rewrite E in K; lra. Qed.
Lemma alB_ok l : alB P Sc st st1 T = Some l -> arc mu h y (Y mu h y 1) l /\ aire (Y mu h y 1)<>0.
Proof. pose proof (sgn_ok _ _ (aire_ok _ _ H0)) as K0. pose proof (sgn_ok _ _ (aire_ok _ _ H1)) as K1.
 assert (KT: forall s, 0<=s<=1 -> match sgn (aireB P Sc T) with Gt => 0<aire (Y mu h y s) | Lt => aire (Y mu h y s)<0 | Eq => True end) by (intros s Hs; exact (sgn_ok _ _ (aire_ok _ _ (HT s Hs)))).
 pose proof dsg as DS. assert (KY: forall k, typB P Sc T = Some k -> forall s, 0<=s<=1 -> aire (Y mu h y s) = 0 -> typ k (Y mu h y s)) by (intros k Ek s Hs A; exact (typB_ok _ T k (HT s Hs) Ek A)).
 pose proof (fun e He D => pas_mono mu h y M h0 HM By Hg e He D) as PM. pose proof (fun e k He D => pas_croise mu h y M h0 HM By Hg e k He D) as PC. pose proof (pas_vide mu h y M h0 HM By Hg) as PV.
 unfold alB. destruct (sgn (aireB P Sc T)).
 - destruct (sgn (daireB P Sc T)); [discriminate| |]; (destruct DS as [e [He D]]; [discriminate|]); destruct (sgn (aireB P Sc st)); try discriminate; destruct (sgn (aireB P Sc st1)); try discriminate;
     try (intro E; injection E as <-; split; [apply (PM e He D); nra|lra]); (destruct (typB P Sc T) as [k|]; [|discriminate]); intro E; injection E as <-; (split; [apply (PC e k He D); [nra|exact (KY k eq_refl)]|lra]).
 - intro E; injection E as <-. split. apply PV. intros s Hs. pose proof (KT s Hs). lra. pose proof (KT 1 ltac:(lra)). lra.
 - intro E; injection E as <-. split. apply PV. intros s Hs. pose proof (KT s Hs). lra. pose proof (KT 1 ltac:(lra)). lra. Qed.
Lemma al0_ok l k : al0 P Sc st st1 T = Some l -> typ k y -> arc mu h y (Y mu h y 1) (k::l) /\ aire (Y mu h y 1)<>0.
Proof. unfold al0. intros E K. assert (L: l = [] /\ sgn (daireB P Sc T)<>Eq) by (destruct (sgn (daireB P Sc T)); [discriminate| |]; (split; [injection E; auto|congruence])). destruct L as [-> N]. destruct (dsg N) as [e [He D]]. now apply (pas_debut mu h y M h0 HM By Hg e). Qed.
End Al.
End Ok.
