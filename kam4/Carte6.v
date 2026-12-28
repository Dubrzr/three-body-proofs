(* Assemblage : les vingt developpements calcules, le test, et le theoreme de stabilite. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Long2 Orb2 Geo2 Nomb2 Exist2 Dep2 Etats2 Inv2 Rel2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pas3b Pas3ok Chaine3 Fin3 Serie Alg Subst Subst2 An Germ FlotA FlotB Racine Arr Arr2 Arr3 Depart3 Vol Temps Carte4 Verif3 Fin3 Serie Kam1 Kam2 Norm NormB Mots Grando Etape Lineaire Base Forme Forme2 Dev Uni Fin4 Kamap Polar Juge JugeP Theo Reel Theo2 Carte5. Import ListNotations. Open Scope R_scope.
Lemma fini {A} (R_:nat->A->Prop) (a0:A) n : (forall m, (m<n)%nat -> exists a, R_ m a) -> exists f, forall m, (m<n)%nat -> R_ m (f m).
Proof. induction n as [|n IH]; intro H. exists (fun _ => a0). intros; lia. destruct IH as [f F]. intros; apply H; lia. destruct (H n ltac:(lia)) as [a Ha]. exists (fun m => if Nat.eqb m n then a else f m). intros m Hm. destruct (Nat.eqb_spec m n) as [->|N]; auto. apply F. lia. Qed.
Definition tabV (B:list (list bo)) (k i m:nat) : ob := if Nat.ltb i 4 && Nat.ltb m 20 then match k with 1%nat => Some (nb i (nth m B [])) | 2%nat => Some (nb (4+i) (nth m B [])) | 3%nat => Some (nb (8+i) (nth m B [])) | _ => None end else None.
Definition jv3 (a:nat->nat->jt) (k i m:nat) : R := match k with 1%nat => j1 (a m i) | 2%nat => j2 (a m i) | 3%nat => j3 (a m i) | _ => 0 end.
Section D.
Variables (Q:R->vec)(T:R)(p pT:vec). Hypothesis O : orbite etat_0 Q T p pT. Hypothesis HTl : T = duree lpas.
Variables (r:R)(z:vec->R->vec)(y:vec->vec)(w:vec->R->vec)(b:vec->vec)(eta e':R).
Hypotheses (r0:0<r)(e0:0<eta)(e1:0<e')(Hy:forall i, (i<11)%nat -> An (fun X => y X i))(Hy0:forall i, (i<11)%nat -> y z0 i = full pT i)(Hb:forall i, (i<13)%nat -> An (fun X => b X i))(Hb0:forall i, (i<13)%nat -> b z0 i = bas pT i).
Hypothesis H : forall X, bv X r -> (solB (z X) (-eta) (T+eta) /\ (forall i, (i<11)%nat -> z X 0 i = full (st p X) i) /\ (forall i, (i<11)%nat -> z X T i = y X i) /\ forall u i, 0<=u<=T -> (i<11)%nat -> Rabs (z X u i-Q u i)<=1) /\
  (forall t, -e'<t<31/32+e' -> forall i, (i<13)%nat -> is_derive (fun t => w X t i) t (cfin (w X t) i)) /\ (forall i, (i<13)%nat -> w X 0 i = wi (y X) i) /\ (forall i, (i<13)%nat -> w X (31/32) i = b X i) /\ (forall u i, 0<=u<=31/32 -> (i<13)%nat -> Rabs (w X u i-bas pT i)<=1).
Variables (sF:etat2)(DF:list dirv)(B:list (list bo))(N' K':nat).
Definition L20 := map (fun d => ini etat_0 (vect d)) dirs.
Hypotheses (HW:wf sF)(HM:mene etat_0 sF lpas)(HC:okC etat_0 L20 lpas sF DF)(HB:forall m, (m<20)%nat -> fin3 N' K' sF (nth m DF D0) = Some (nth m B [])).
Hypothesis HJ : juge (tabV B) = true.
Lemma dv_1 m l : (m<20)%nat -> Rabs (dv (nth m dirs []) l)<=1.
Proof. intro Hm. do 20 (destruct m as [|m]; [unfold dv; cbn [nth dirs]; do 5 (destruct l as [|l]; [cbn [nth]; apply Rabs_le; lra|]); cbn [nth]; destruct l; apply Rabs_le; lra|]). lia. Qed.
Lemma une m : (m<20)%nat -> exists a:nat->jt, (forall j, (j<4)%nat -> inb (j1 (a j)) (nb j (nth m B [])) /\ inb (j2 (a j)) (nb (4+j) (nth m B [])) /\ inb (j3 (a j)) (nb (8+j) (nth m B []))) /\ forall j, (j<4)%nat -> J3 (fun e => Pp b (ray m e) j) (Jt 0 (j1 (a j)) (j2 (a j)) (j3 (a j))).
Proof. intro Hm. assert (E: exists a1 a2 a3 a4, nth m dirs [] = [a1;a2;a3;a4] /\ nth m dirz [] = [a1;a2;a3;a4]). { do 20 (destruct m as [|m]; [cbn [nth dirs dirz]; do 4 eexists; split; reflexivity|]). lia. }
 destruct E as [a1 [a2 [a3 [a4 [E1 E2]]]]]. pose proof (dv_1 m) as D1. rewrite E1 in D1. unfold ray,dd. rewrite E2. fold (dv [a1;a2;a3;a4]).
 assert (LL: length L20 = 20%nat) by reflexivity.
 assert (EL: nth m L20 D0 = ini etat_0 (vect [a1;a2;a3;a4])). { rewrite <- E1. rewrite (nth_indep _ D0 (ini etat_0 (vect []))) by (rewrite LL; exact Hm). exact (map_nth (fun d => ini etat_0 (vect d)) dirs [] m). }
 refine (dir_ok Q T p pT O r z y w b eta e' r0 e0 e1 H L20 DF m sF N' K' a1 a2 a3 a4 (nth m B []) (fun l => D1 l Hm) HTl HW HM HC _ EL (HB m Hm)). rewrite LL. exact Hm. Qed.
Theorem applique : exists v e rho, 0<rho /\ bili (Phie v e) /\ bili (Psie v e) /\ forall eps, 0<eps<=rho -> exists c, 0<c /\ forall (Cv:nat->R*R*R) t, recouvre Cv (reste (Pe v (Pp b) e) eps) -> ser (fun n => snd (Cv n)*snd (Cv n)) t -> c<=t.
Proof. destruct (fini _ (fun _ => Jt 0 0 0 0) 20 une) as [a Ha]. exists (jv3 a). apply (kam_dir2 (Pp b) (jv3 a) (tabV B)); auto.
 - exact (Pp_an Q T p pT O b Hb Hb0).
 - exact (Pp_tr b).
 - intros i m Hi Hm. exact (proj2 (Ha m Hm) i Hi).
 - intros k i m. unfold tabV. destruct (Nat.ltb_spec i 4) as [Hi|]; [|exact I]. destruct (Nat.ltb_spec m 20) as [Hm|]; [|exact I]. cbn [andb]. destruct (proj1 (Ha m Hm) i Hi) as [h1 [h2 h3]]. destruct k as [|[|[|[|k]]]]; try exact I; [exact h1|exact h2|exact h3]. Qed.
End D.
