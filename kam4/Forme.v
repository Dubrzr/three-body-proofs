(* Les etapes d'ordre 2 et 3 : il ne reste que les termes resonnants, dont les coefficients sont b. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Subst Subst2 Norm Mots Grando Etape Etape2 Lineaire Base. Import ListNotations. Open Scope C_scope.
(* equation homologique, en un mot *)
Lemma homol (u w c:C) : Cconj u*u = 1 -> snd (Cconj u*w)<>0%R -> let g := (snd (Cconj u*c)%C*/snd (Cconj u*w)%C)%R in let f := (fst (Cconj u*w)%C*g-fst (Cconj u*c)%C)%R in c+u*RtoC f-w*RtoC g = 0.
Proof. intros U N g f. assert (E: Cconj u*(c+u*RtoC f-w*RtoC g) = 0). { transitivity (Cconj u*c+(Cconj u*u)*RtoC f-Cconj u*w*RtoC g). ring. rewrite U. unfold f,g. destruct (Cconj u*c) as [a b]. destruct (Cconj u*w) as [p q]. cbn [fst snd] in *. apply injective_projections; cbn; field; exact N. }
 transitivity (u*(Cconj u*(c+u*RtoC f-w*RtoC g))). transitivity ((Cconj u*u)*(c+u*RtoC f-w*RtoC g)). rewrite U. ring. ring. rewrite E. ring. Qed.
Lemma homol_r (u c:C) : Cconj u*u = 1 -> c+u*RtoC (-fst (Cconj u*c)) = u*(Ci*RtoC (snd (Cconj u*c))).
Proof. intro U. transitivity (u*(Cconj u*c)+u*RtoC (-fst (Cconj u*c))). transitivity ((Cconj u*u)*c+u*RtoC (-fst (Cconj u*c))). rewrite U. ring. ring. destruct (Cconj u*c) as [a b]. cbn [fst snd]. apply injective_projections; cbn; ring. Qed.
(* un mot est resonnant pour j quand il tourne exactement comme la lettre j *)
Definition nb_ (a:nat) (w:list nat) := List.length (filter (Nat.eqb a) w).
Definition reso (j:nat) (w:list nat) : bool := match j with 0%nat => Nat.eqb (nb_ 0 w) (S (nb_ 2 w)) && Nat.eqb (nb_ 1 w) (nb_ 3 w) | _ => Nat.eqb (nb_ 1 w) (S (nb_ 3 w)) && Nat.eqb (nb_ 0 w) (nb_ 2 w) end.
Definition let4 (w:list nat) := List.Forall (fun i => (i<4)%nat) w.
Lemma mot3 w : length w = 3%nat -> let4 w -> exists a b d, w = [a;b;d] /\ (a<4)%nat /\ (b<4)%nat /\ (d<4)%nat.
Proof. intros L H. destruct w as [|a [|b [|d [|]]]]; try discriminate. inversion H as [|? ? Ha H1]; subst. inversion H1 as [|? ? Hb H2]; subst. inversion H2 as [|? ? Hd _]; subst. exists a,b,d. auto. Qed.
Ltac cs4 a := destruct a as [|[|[|[|a]]]]; try lia.
Lemma reso_u u j w : u 0%nat*u 2%nat = 1 -> u 1%nat*u 3%nat = 1 -> (j<2)%nat -> length w = 3%nat -> let4 w -> reso j w = true -> @eq C (uwc u w) (u j).
Proof. intros E0 E1 Hj L H R. destruct (mot3 w L H) as [a [b [d [-> [Ha [Hb Hd]]]]]]. destruct j as [|[|j]]; try lia; cs4 a; cs4 b; cs4 d; try discriminate R; match goal with |- _ = ?y => match goal with |- context [uwc u [?a;?b;?d]] => change (@eq C (u a*(u b*(u d*1))) y) end end.
 all: first [transitivity (u 0%nat*(u 0%nat*u 2%nat)); [ring|rewrite E0; ring]|transitivity (u 0%nat*(u 1%nat*u 3%nat)); [ring|rewrite E1; ring]|transitivity (u 1%nat*(u 1%nat*u 3%nat)); [ring|rewrite E1; ring]|transitivity (u 1%nat*(u 0%nat*u 2%nat)); [ring|rewrite E0; ring]]. Qed.
(* la somme des termes resonnants d'ordre 3 *)
Definition som3 (j k:nat) (r:list nat->C) : C := if Nat.eqb j k then r [j;j;2+j]%nat+r [j;2+j;j]%nat+r [2+j;j;j]%nat
 else r [j;k;2+k]%nat+r [j;2+k;k]%nat+(r [k;j;2+k]%nat+r [2+k;j;k]%nat)+(r [k;2+k;j]%nat+r [2+k;k;j]%nat).
Lemma pw_reso j r Z : (j<2)%nat -> pw 3 (fun w => if reso j w then r w else 0) Z = Z j*(som3 j 0 r*(Z 0%nat*Z 2%nat)+som3 j 1 r*(Z 1%nat*Z 3%nat)).
Proof. intro Hj. destruct j as [|[|j]]; try lia; cbn [pw]; rewrite !S4_c; unfold reso,nb_; cbn [filter Nat.eqb length andb]; unfold som3; cbn [Nat.eqb Nat.add]; ring. Qed.
Section Fo.
Variable u : nat->C.
Hypotheses (Uc:forall i, (i<2)%nat -> u (2+i)%nat = Cconj (u i))(U1:forall i, (i<2)%nat -> Cconj (u i)*u i = 1).
Definition gs (c:C) (j:nat) (w:list nat) : R := if reso j w then 0%R else (snd (Cconj (u j)*c)%C*/snd (Cconj (u j)*uwc u w)%C)%R.
Definition fs (c:C) (j:nat) (w:list nat) : R := if reso j w then (-fst (Cconj (u j)*c)%C)%R else (fst (Cconj (u j)*uwc u w)%C*gs c j w-fst (Cconj (u j)*c)%C)%R.
Definition cx4 (f:nat->list nat->C) (i:nat) (w:list nat) : C := match i with 0%nat | 1%nat => f i w | S (S i) => Cconj (f i (map sw w)) end.
Definition Fs (c:nat->list nat->C) := cx4 (fun j w => RtoC (fs (c j w) j w)). Definition Gs (c:nat->list nat->C) := cx4 (fun j w => RtoC (gs (c j w) j w)).
Lemma cx4_cj f : cjF (cx4 f). Proof. intros i w Hi. destruct i as [|[|i]]; try lia; reflexivity. Qed.
Lemma solv c j w : (j<2)%nat -> (reso j w = false -> snd (Cconj (u j)*uwc u w)%C<>0%R) -> c j w+u j*Fs c j w-uwc u w*Gs c j w = if reso j w then u j*(Ci*RtoC (snd (Cconj (u j)*c j w)%C)) else 0.
Proof. intros Hj N. assert (E: Fs c j w = RtoC (fs (c j w) j w) /\ Gs c j w = RtoC (gs (c j w) j w)) by (destruct j as [|[|j]]; try lia; split; reflexivity). destruct E as [-> ->]. unfold fs,gs. destruct (reso j w) eqn:R.
 - rewrite <- (homol_r (u j) (c j w)) by auto. change (RtoC 0) with (0:C). ring. - apply homol; auto. Qed.
(* etendre aux deux lettres conjuguees *)
Lemma ext4 m (Q:vec->vec) (c3 ck:nat->list nat->C) k : (forall j, (j<2)%nat -> EQ m (fun X => zz (Q X) j) (fun X => u j*zz X j+pw 3 (c3 j) (zz X)+pw k (ck j) (zz X))) -> forall i, (i<4)%nat -> EQ m (fun X => zz (Q X) i) (fun X => u i*zz X i+pw 3 (cx4 c3 i) (zz X)+pw k (cx4 ck i) (zz X)).
Proof. intros H i Hi. destruct (Nat.lt_ge_cases i 2) as [h|h]. destruct i as [|[|i]]; try lia; exact (H _ h). replace i with (2+(i-2))%nat by lia. set (j := (i-2)%nat). assert (Hj: (j<2)%nat) by (unfold j; lia).
 apply (EQ_ext m (fun X => Cconj (zz (Q X) j)) (fun X => Cconj (u j*zz X j+pw 3 (c3 j) (zz X)+pw k (ck j) (zz X)))). intro X. now rewrite zz_conj. intro X. rewrite !Cc_plus,Cc_mult,Uc,zz_conj by auto. rewrite <- !pw_cj1. reflexivity. now apply EQ_conj, H. Qed.
(* une etape resolue *)
Definition ro (c:nat->list nat->C) (j:nat) (w:list nat) : C := if reso j w then u j*(Ci*RtoC (snd (Cconj (u j)*c j w)%C)) else 0.
Definition tour (k:nat) (c:nat->list nat->C) (Q:vec->vec) (X:vec) : vec := Ph k (fun i w => -Gs c i w) (Q (Ph k (Fs c) X)).
Theorem etape_r k (Q:vec->vec) (c3 ck:nat->list nat->C) : (2<=k)%nat -> (forall j w, (j<2)%nat -> length w = k -> let4 w -> reso j w = false -> snd (Cconj (u j)*uwc u w)%C<>0%R) ->
 (forall j, (j<2)%nat -> EQ (S k) (fun X => zz (Q X) j) (fun X => u j*zz X j+pw 3 (c3 j) (zz X)+pw k (ck j) (zz X))) ->
 forall j, (j<2)%nat -> EQ (S k) (fun X => zz (tour k ck Q X) j) (fun X => u j*zz X j+pw 3 (c3 j) (zz X)+pw k (ro ck j) (zz X)).
Proof. intros k2 N H j Hj. pose proof (etape u (cx4 c3) k (cx4 ck) (Fs ck) (Gs ck) Q k2 (cx4_cj _) (cx4_cj _) (ext4 (S k) Q c3 ck k H) j ltac:(lia)) as T. unfold tour. eapply EQ_trans; [exact T|]. assert (E: forall f:nat->list nat->C, cx4 f j = f j) by (intro f; destruct j as [|[|j]]; try lia; reflexivity).
 apply (EQ_ext (S k) (fun X => u j*zz X j+pw 3 (cx4 c3 j) (zz X)+pw k (fun w => cx4 ck j w+u j*Fs ck j w-uwc u w*Gs ck j w) (zz X)) (fun X => u j*zz X j+pw 3 (cx4 c3 j) (zz X)+pw k (fun w => cx4 ck j w+u j*Fs ck j w-uwc u w*Gs ck j w) (zz X))); [auto| |apply EQ_refl].
 intro X. rewrite !E. f_equal. apply pw_ext; auto. intros w L W. rewrite (solv ck j w Hj). reflexivity. intro R. now apply N. Qed.
End Fo.
