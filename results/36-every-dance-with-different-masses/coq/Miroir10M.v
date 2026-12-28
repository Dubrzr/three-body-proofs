(* Renversement du temps combine a la symetrie par rapport a la droite de l'alignement : les corps gardent leurs noms. Un vol renverse ainsi est encore un vol. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import SuiteM FlotM ArcM BoutsM SymM Code6M Depart6M Vol6M Appli6M Norm6M Forme6M Unic6M Vols6M Point6M.
Import ListNotations. Open Scope R_scope.
Definition EE (w:v4) : v4 := fun i => match i with K1 => w K1 | K2 => w K2 | K3 => -w K3 | K4 => -w K4 end.
Lemma EE_EE w : EE (EE w) = w. Proof. apply functional_extensionality. intros [| | |]; unfold EE; ring. Qed.
Lemma EE_RR w : EE (RR w) = RR (EE w). Proof. apply functional_extensionality. intros [| | |]; unfold EE,RR; ring. Qed.
Lemma gam_EE mu w : gam mu (EE w) = gam mu w.
Proof. unfold gam,nu6,g12,ra,rb,EE. f_equal. f_equal. f_equal. f_equal. ring. Qed.
Lemma mir_mir y : mir (mir y) = y. Proof. et; unfold mir; ring. Qed.
Lemma mir_rot c s y : mir (rot c s y) = rot c (-s) (mir y). Proof. et; unfold mir,rot; ring. Qed.
Lemma mir_pm k y : mir (pm k y) = pm k (mir y). Proof. destruct k as [|[|[|[|k]]]]; auto; et; unfold mir,pm,ng; ring. Qed.
Lemma mir_S6 mu w : mir (S6 mu w) = S6 mu (EE w).
Proof. assert (C: cc mu (EE w) = cc mu w) by (unfold cc; now rewrite gam_EE). assert (Ra: ra (EE w) = -ra w) by (unfold ra,EE; ring). assert (Rb: rb (EE w) = -rb w) by (unfold rb,EE; ring). assert (G: g12 (EE w) = g12 w) by reflexivity.
 et; unfold mir; cbn [S6]; rewrite ?C,?Ra,?Rb,?G; unfold EE; ring. Qed.
Lemma sain_EE mu w : sain mu w -> sain mu (EE w). Proof. intros [a [b c]]. split; [|split]; auto. now rewrite gam_EE. Qed.
Theorem vol_mir mu tm k w w' T : vol mu tm k w w' T -> vol (pms k mu) tm k (EE w') (EE w) T.
Proof. intros [Hk [Sw [Sw' [Tm [T0 [f [d [c [s [d0 [Sf [F0 [cs [FT NZ]]]]]]]]]]]]]]. assert (cs': c^2+(-s)^2 = 1) by (rewrite <- cs; ring).
 unfold vol. rewrite pms_pms. split; auto. split. now apply sain_EE. split. now apply sain_EE. split; auto. split; auto. exists (fun t => pm k (rot c s (mir (f (-(t-T)))))),d,c,s. split; auto. split.
 { apply sol_pm. apply (sol_rot mu c s (fun t => mir (f (-(t-T)))) (-d) (T+d) cs). pose proof (sol_dec mu (fun t => mir (f (-t))) _ _ T (sol_mir mu f _ _ Sf)) as Q. replace (- -d+T) with (T+d) in Q by ring. replace (-(T+d)+T) with (-d) in Q by ring. exact Q. }
 split. { replace (-(0-T)) with T by ring. rewrite FT,mir_rot. pose proof (rot_inv c (-s) (mir (pm k (S6 (pms k mu) w'))) cs') as r. rewrite Ropp_involutive in r. rewrite r,mir_pm,pm_pm. apply mir_S6. }
 split; auto. split. { replace (-(T-T)) with 0 by ring. rewrite F0,pm_rot,mir_S6. reflexivity. }
 intros t Ht A. destruct (Sf (-(t-T)) ltac:(lra)) as [B _]. assert (B2: bon (mir (f (-(t-T))))) by now apply bon_mir. rewrite aire_pm in A; [|auto|now apply bon_rot]. rewrite aire_rot,aire_mir in A by auto. apply (NZ (-(t-T)) ltac:(lra)). lra. Qed.
Definition mC (c:v4->v4) : v4->v4 := fun z => EE (c (sw z)).
Lemma maillon_mir mu tm k cL cR N TT : maillon mu tm k cL cR N TT -> maillon (pms k mu) tm k (mC cR) (mC cL) (rN N) TT.
Proof. intros [[L IN] F]. split; [constructor|].
 - intros z z' t u u' s de Hz Hz' Ht Hu Hu' Hs d0 D1 D2 D3 i. unfold rN. apply L; auto using sw_bx; intros [| | |]; unfold sw; auto.
 - intros z z' t Hz Hz' Ht i. unfold rN. apply IN; auto using sw_bx.
 - intros z z' t Hz Hz' Ht H. unfold mC. apply vol_mir. apply F; auto using sw_bx. intro i. replace i with (io (io i)) by (destruct i; reflexivity). rewrite own_sw. apply (H (io i)). Qed.
Lemma rC_rC c : rC (rC c) = c. Proof. apply functional_extensionality; intro z. unfold rC. now rewrite sw_sw,RR_RR. Qed.
Lemma mC_mC c : mC (mC c) = c. Proof. apply functional_extensionality; intro z. unfold mC. now rewrite sw_sw,EE_EE. Qed.
Lemma mC_rC c : mC (rC c) = rC (mC c). Proof. apply functional_extensionality; intro z. unfold mC,rC. now rewrite EE_RR. Qed.
