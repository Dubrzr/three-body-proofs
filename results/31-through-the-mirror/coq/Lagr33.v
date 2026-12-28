(* Pres du choc triple, quand le triangle doit changer de sens : du triangle equilateral a son image dans un miroir, tournee d'un angle quelconque.
   Deux cas : la face voisine (un seul des trois signes change) et la face opposee (les trois signes changent). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Relie31 Coupe31 Deck31 RotS31 Seg31 Tour31 Cert31 Iso31 Hopf31 Lagr31 Data33. Import ListNotations. Open Scope R_scope.
Lemma v0 : bon31 MV0 aV0 bV0 25 HV0 PV0 = true. Proof. vm_compute. reflexivity. Qed.
Lemma v1 : bon31 MV1 aV1 bV1 17 HV1 PV1 = true. Proof. vm_compute. reflexivity. Qed.
Lemma v2 : bon31 MV2 aV2 bV2 17 HV2 PV2 = true. Proof. vm_compute. reflexivity. Qed.
Lemma v3 : bon31 MV3 aV3 bV3 25 HV3 PV3 = true. Proof. vm_compute. reflexivity. Qed.
Lemma u0 : bon31 MA0 aA0 bA0 25 HA0 PA0 = true. Proof. vm_compute. reflexivity. Qed.
Lemma u1 : bon31 MA1 aA1 bA1 65 HA1 PA1 = true. Proof. vm_compute. reflexivity. Qed.
Lemma u2 : bon31 MA2 aA2 bA2 65 HA2 PA2 = true. Proof. vm_compute. reflexivity. Qed.
Lemma u3 : bon31 MA3 aA3 bA3 25 HA3 PA3 = true. Proof. vm_compute. reflexivity. Qed.
Lemma u4 : bon31 MA4 aA4 bA4 65 HA4 PA4 = true. Proof. vm_compute. reflexivity. Qed.
Lemma u5 : bon31 MA5 aA5 bA5 65 HA5 PA5 = true. Proof. vm_compute. reflexivity. Qed.
(* l'image dans le miroir : les trois signes changent *)
Definition an (z:vec) : vec := gm 0 1 (mi z).
Lemma an_relS z : relS z -> relS (an z). Proof. intro R. apply gm_relS; [lia|ring|now apply mi_relS]. Qed.
Lemma an_w z : wa (an z) = wd z /\ wb (an z) = wc z /\ wc (an z) = -wb z /\ wd (an z) = -wa z.
Proof. unfold an. destruct (gm_w 0 1 (mi z) ltac:(lia)) as [-> [-> [-> ->]]]. destruct (mi_w z) as [-> [-> [-> ->]]]. repeat split; ring. Qed.
Lemma iso_an : isoS an. Proof. apply (isoS_c (gm 0 1) mi). apply iso_gm; [lia|ring]. apply iso_mi. Qed.
(* un polygone accepte donne tout un intervalle d'angles *)
Lemma bon33_ok FE M ta tb f H P th : relS FE -> (0<f)%Z -> M = (156*f)%Z -> (ta<tb)%Z -> (0<H)%Z -> P<>[] -> bon31 M ta tb f H P = true -> exw (rv M (last P (vv f))) (rotS (4*th) FE) -> relS (rv M (last P (vv f))) ->
 exists Mc, 0<=Mc /\ forall dl h psi, 0<=dl -> 0<=h -> 4*th+IZR ta*IZR H/10^9<=psi<=4*th+IZR tb*IZR H/10^9 -> atteintS 1 1 1 dl h EE (rotS psi FE) (IZR BZ/10^9+Mc*(dl+h)).
Proof. intros RF f0 EM Ht H0 NP Hb Ew Rl. unfold bon31 in Hb. destruct (poly31 M ta tb (vv f) P) as [[[h c1] c2]|] eqn:E; [|discriminate]. bz. apply Z.eqb_eq in H1. subst h. destruct (poly31_ok M ta tb Ht P (vv f) H c1 c2 NP E) as [Mc [m0_ K]]. exists Mc. split; auto. intros dl h psi d0 h0 Hp. apply IZR_lt in H0. apply IZR_lt in Ht. apply IZR_le in H2,H3.
 set (t := (psi-4*th)*10^6/IZR H). assert (Et: t*(IZR H/10^6) = psi-4*th) by (unfold t; field; lra).
 assert (Ht': IZR ta/1000<=t<=IZR tb/1000). { split; apply (Rmult_le_reg_r (IZR H/10^6)); try lra; rewrite Et; lra. }
 pose proof (K dl h 0 t d0 h0 Ht') as Q. rewrite Et in Q. apply (aS_ext 1 1 1 dl h (rotS 0 (rv M (vv f))) (rotS (0+(psi-4*th)) (rv M (last P (vv f))))).
 - eapply exS_t. apply rotS_0. subst M. apply IZR_lt in f0. split. intros i Hi. unfold EE,rv,vv. rewrite !mult_IZR. replace (112*IZR f/(156*IZR f)) with (112*1/156) by (field; lra). replace (0/(156*IZR f)) with (0/156) by (field; lra). replace (153*IZR f/(156*IZR f)) with (153*1/156) by (field; lra). replace (-153*IZR f/(156*IZR f)) with (-153*1/156) by (field; lra). reflexivity. unfold exw,EE,rv,vv,wa,wb,wc,wd,ptw. rewrite !mult_IZR. repeat split; field; lra.
 - eapply exS_t. apply rotS_ext. apply (relS_w _ (rotS (4*th) FE)); auto. now apply rotS_relS. eapply exS_t. apply rotS_rotS. replace (0+(psi-4*th)+4*th) with psi by ring. apply exS_r.
 - eapply aS_le; [|exact Q]. apply Rplus_le_compat_r. apply cv_le; lra. Qed.
(* les bouts des polygones *)
Lemma boutV M f p th c s : (0<f)%Z -> M = (156*f)%Z -> cos th = IZR c/IZR f -> sin th = IZR s/IZR f -> p = ((112*c)%Z,(112*s)%Z,(153*c-153*s)%Z,(153*c+153*s)%Z) -> exw (rv M p) (rotS (4*th) (mi EE)).
Proof. intros f0 EM Hc Hs Ep. subst M p. apply IZR_lt in f0. unfold exw. destruct (rotS_w (4*th) (mi EE)) as [-> [-> [-> ->]]]. destruct (mi_w EE) as [-> [-> [-> ->]]]. replace (4*th/4) with th by field. rewrite Hc,Hs. unfold EE,rv,vv,wa,wb,wc,wd,ptw. rewrite ?mult_IZR,?plus_IZR,?minus_IZR,?mult_IZR. repeat split; field; lra. Qed.
Lemma boutA M f p th c s : (0<f)%Z -> M = (156*f)%Z -> cos th = IZR c/IZR f -> sin th = IZR s/IZR f -> p = ((-153*c-153*s)%Z,(153*c-153*s)%Z,(112*s)%Z,(-112*c)%Z) -> exw (rv M p) (rotS (4*th) (an EE)).
Proof. intros f0 EM Hc Hs Ep. subst M p. apply IZR_lt in f0. unfold exw. destruct (rotS_w (4*th) (an EE)) as [-> [-> [-> ->]]]. destruct (an_w EE) as [-> [-> [-> ->]]]. replace (4*th/4) with th by field. rewrite Hc,Hs. unfold EE,rv,vv,wa,wb,wc,wd,ptw. rewrite ?mult_IZR,?plus_IZR,?minus_IZR,?mult_IZR. repeat split; field; lra. Qed.
