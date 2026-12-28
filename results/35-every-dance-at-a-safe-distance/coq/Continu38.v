(* Resultat XXXV. Les cartes qui servent a reperer les vols sont continues. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Boucle10 Reseau10 Tour10 Reduit10 Infini10 Figures10 Lien6 Voisin38.
Import ListNotations. Open Scope R_scope.
Definition contc (c:v4->v4) := forall z i, filterlim (fun u:v4 => c u i) (Fv z) (locally (c z i)).
Lemma contc_eps c z e : contc c -> 0<e -> exists d, 0<d /\ forall z', (forall i, Rabs (z' i-z i)<d) -> forall i, Rabs (c z' i-c z i)<e.
Proof. intros H He. assert (Q: forall i, Fv z (fun u => Rabs (c u i-c z i)<e)) by (intro i; apply (H z i (fun y => Rabs (y-c z i)<e)); exists (mkposreal e He); intros y Hy; exact Hy).
 destruct (filter_and _ _ (filter_and _ _ (Q K1) (Q K2)) (filter_and _ _ (Q K3) (Q K4))) as [d [d0 Hd]]. exists d. split; auto. intros z' Hz i. destruct (Hd z' Hz) as [[a b] [c' d']]. destruct i; auto. Qed.
Lemma lim_sw z : filterlim sw (Fv z) (Fv (sw z)).
Proof. intros P [e [e0 He]]. exists e. split; auto. intros u Hu. apply He. intros [| | |]; unfold sw; apply Hu. Qed.
Lemma contc_sw c z i : contc c -> filterlim (fun u => c (sw u) i) (Fv z) (locally (c (sw z) i)).
Proof. intro H. apply (filterlim_comp _ _ _ sw (fun u => c u i) (Fv z) (Fv (sw z)) (locally (c (sw z) i))). apply lim_sw. apply H. Qed.
Lemma contc_rC c : contc c -> contc (rC c).
Proof. intros H z i. unfold rC. destruct i; cbn [RR]; try (apply (contc_sw c z _ H)); try (apply l_opp; apply (contc_sw c z _ H)). Qed.
Lemma contc_mC c : contc c -> contc (mC c).
Proof. intros H z i. unfold mC. destruct i; cbn [EE]; try (apply (contc_sw c z _ H)); try (apply l_opp; apply (contc_sw c z _ H)). Qed.
Lemma contc_carte P A : contc (carte P A).
Proof. intros z i. assert (T: forall a b j, filterlim (fun u:v4 => a*(b*u j)) (Fv z) (locally (a*(b*z j)))). { intros a b j. apply (l_mult z (fun _ => a) (fun u => b*u j)). apply l_c. apply (l_mult z (fun _ => b) (fun u => u j)). apply l_c. apply l_pr. }
 unfold carte,s4. apply (l_plus z (fun _ => _) (fun u => _)). apply l_c. apply (l_plus z (fun u => _) (fun u => _)). apply (l_plus z (fun u => _) (fun u => _)). apply (l_plus z (fun u => _) (fun u => _)). all: apply T. Qed.
(* tous les maillons d'un mot *)
Definition cl (a:lien) := contc (lg a) /\ contc (ld a).
Lemma cl_rvl a : cl a -> cl (rvl a). Proof. intros [h1 h2]. split; cbn [rvl lg ld]; now apply contc_rC. Qed.
Lemma cl_mvl a : cl a -> cl (mvl a). Proof. intros [h1 h2]. split; cbn [mvl lg ld]; now apply contc_mC. Qed.
Lemma cl_avl a : cl a -> cl (avl a). Proof. intro H. unfold avl. now apply cl_rvl,cl_mvl. Qed.
Lemma cl_map f L : (forall a, cl a -> cl (f a)) -> List.Forall cl L -> List.Forall cl (map f L). Proof. intros H F. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as [y [<- Hy]]. apply H. now apply (proj1 (Forall_forall _ _) F). Qed.
Lemma cl_rev L : List.Forall cl L -> List.Forall cl (List.rev L). Proof. apply Forall_rev. Qed.
Lemma cl_app L M : List.Forall cl L -> List.Forall cl M -> List.Forall cl (L++M). Proof. intros; apply Forall_app; auto. Qed.
Lemma cl_suite k c N T n : (forall i, contc (c i)) -> List.Forall cl (suite k c N T n).
Proof. intro H. unfold suite. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as [i [<- _]]. split; cbn [lg ld]; apply H. Qed.
