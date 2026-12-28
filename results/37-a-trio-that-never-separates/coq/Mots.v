(* Polynomes homogenes a coefficients complexes, donnes par un coefficient pour chaque mot de k lettres (quatre lettres). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Norm. Import ListNotations. Open Scope C_scope.
Notation S4c := (S4 Rplus). Notation gsubc := (gsub Rplus Rminus Rmult). Notation x2c := (x2 Rplus Rminus Rmult IZR). Notation uwc := (uw Rplus Rminus Rmult IZR).
Lemma S4_c f : S4c f = f 0%nat+f 1%nat+f 2%nat+f 3%nat. Proof. reflexivity. Qed.
Lemma cm_c a b : cm Rplus Rminus Rmult a b = a*b. Proof. reflexivity. Qed.
Lemma ca_c a b : ca Rplus a b = a+b. Proof. reflexivity. Qed.
Lemma cu_c a b : cu Rminus a b = a-b. Proof. unfold cu,Cminus,Cplus,Copp,Rminus. reflexivity. Qed.
Fixpoint pw (k:nat) (c:list nat->C) (Z:nat->C) : C := match k with O => c [] | S k => S4c (fun i => Z i*pw k (fun w => c (i::w)) Z) end.
Lemma S4_ext f g : (forall i, (i<4)%nat -> f i = g i) -> S4c f = S4c g. Proof. intro H. rewrite !S4_c,!H by lia. reflexivity. Qed.
Lemma pw_ext k : forall c c' Z Z', (forall w, length w = k -> List.Forall (fun i => (i<4)%nat) w -> c w = c' w) -> (forall i, (i<4)%nat -> Z i = Z' i) -> pw k c Z = pw k c' Z'.
Proof. induction k as [|k IH]; intros c c' Z Z' H HZ; cbn [pw]. now apply H. apply S4_ext. intros i Hi. rewrite HZ by auto. f_equal. apply IH; auto. intros w L W. apply H. cbn; lia. constructor; auto. Qed.
Lemma pw_ext' k c c' Z : (forall w, c w = c' w) -> pw k c Z = pw k c' Z. Proof. intro H. apply pw_ext; auto. Qed.
Lemma pw_plus k : forall c c' Z, pw k (fun w => c w+c' w) Z = pw k c Z+pw k c' Z.
Proof. induction k as [|k IH]; intros; cbn [pw]. reflexivity. rewrite !S4_c,!IH. ring. Qed.
Lemma pw_scal k a : forall c Z, pw k (fun w => a*c w) Z = a*pw k c Z.
Proof. induction k as [|k IH]; intros; cbn [pw]. reflexivity. rewrite !S4_c,!IH. ring. Qed.
Lemma pw_moins k c c' Z : pw k (fun w => c w-c' w) Z = pw k c Z-pw k c' Z.
Proof. rewrite (pw_ext' k _ (fun w => c w+-(1)*c' w)) by (intros; ring). rewrite pw_plus,pw_scal. ring. Qed.
Lemma pw_0 k Z : pw k (fun _ => 0) Z = 0. Proof. rewrite (pw_ext' k _ (fun w => 0*0)) by (intros; ring). rewrite pw_scal. ring. Qed.
Lemma pw_S4 k : forall (c:nat->list nat->C) (a:nat->C) Z, pw k (fun w => S4c (fun i => a i*c i w)) Z = S4c (fun i => a i*pw k (c i) Z).
Proof. intros. rewrite (pw_ext' k _ (fun w => a 0%nat*c 0%nat w+a 1%nat*c 1%nat w+a 2%nat*c 2%nat w+a 3%nat*c 3%nat w)) by (intros; apply S4_c). rewrite !pw_plus,!pw_scal. now rewrite S4_c. Qed.
(* tourner chaque lettre *)
Lemma uw_S u i w : uwc u (i::w) = u i*uwc u w. Proof. reflexivity. Qed.
Lemma pw_rot k u : forall c Z, pw k c (fun i => u i*Z i) = pw k (fun w => uwc u w*c w) Z.
Proof. induction k as [|k IH]; intros; cbn [pw]. cbn [uw]. change (IZR 1,IZR 0) with (RtoC 1). ring. rewrite !S4_c,!IH.
 rewrite (pw_ext' k (fun w => uwc u (0%nat::w)*c (0%nat::w)) (fun w => u 0%nat*(uwc u w*c (0%nat::w)))) by (intros; rewrite uw_S; ring). rewrite (pw_ext' k (fun w => uwc u (1%nat::w)*c (1%nat::w)) (fun w => u 1%nat*(uwc u w*c (1%nat::w)))) by (intros; rewrite uw_S; ring).
 rewrite (pw_ext' k (fun w => uwc u (2%nat::w)*c (2%nat::w)) (fun w => u 2%nat*(uwc u w*c (2%nat::w)))) by (intros; rewrite uw_S; ring). rewrite (pw_ext' k (fun w => uwc u (3%nat::w)*c (3%nat::w)) (fun w => u 3%nat*(uwc u w*c (3%nat::w)))) by (intros; rewrite uw_S; ring).
 rewrite !pw_scal. ring. Qed.
(* conjuguer *)
Lemma Cc_plus a b : Cconj (a+b) = Cconj a+Cconj b. Proof. apply injective_projections; cbn; ring. Qed.
Lemma Cc_mult a b : Cconj (a*b) = Cconj a*Cconj b. Proof. apply injective_projections; cbn; ring. Qed.
Lemma pw_conj k : forall c Z Z', (forall i, (i<4)%nat -> Z' i = Cconj (Z i)) -> Cconj (pw k c Z) = pw k (fun w => Cconj (c w)) Z'.
Proof. induction k as [|k IH]; intros c Z Z' H; cbn [pw]. reflexivity. rewrite !S4_c,!Cc_plus,!Cc_mult. rewrite !(IH _ Z Z' H). rewrite !H by lia. reflexivity. Qed.
Lemma sw4 i : (i<4)%nat -> (sw i<4)%nat. Proof. intro H. destruct i as [|[|[|[|i]]]]; cbn; lia. Qed.
Lemma swsw i : (i<4)%nat -> sw (sw i) = i. Proof. intro H. destruct i as [|[|[|[|i]]]]; try lia; reflexivity. Qed.
Lemma pw_sw k : forall c Z, pw k c (fun i => Z (sw i)) = pw k (fun w => c (map sw w)) Z.
Proof. induction k as [|k IH]; intros; cbn [pw]. reflexivity. rewrite !S4_c,!IH. cbn [sw map]. ring. Qed.
(* changement lineaire *)
Lemma pw_sub M k : forall c Z, pw k c (fun i => S4c (fun j => M i j*Z j)) = pw k (gsubc M c) Z.
Proof. induction k as [|k IH]; intros; cbn [pw]. reflexivity. rewrite !S4_c. rewrite !IH.
 assert (E: forall j, pw k (fun w => gsubc M c (j::w)) Z = S4c (fun i => M i j*pw k (gsubc M (fun v => c (i::v))) Z)). { intro j. cbn [gsub]. rewrite <- pw_S4. apply pw_ext'. intro w. reflexivity. } rewrite !E. rewrite !S4_c. ring. Qed.
