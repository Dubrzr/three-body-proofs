(* Pres du choc triple : d'un triangle equilateral a son image par n'importe quelle rotation et un changement de deux signes, pour moins cher que par le choc. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Relie31 Coupe31 Deck31 RotS31 Seg31 Tour31 Cert31 Iso31 Hopf31 Data31. Import ListNotations. Open Scope R_scope.
Definition vv (f:Z) : zv := ((112*f)%Z,0%Z,(153*f)%Z,(-153*f)%Z).
Definition EE : vec := rv 156 (vv 1).
Definition BZ := 9747400000%Z.
Definition bon31 (M ta tb f H:Z) (P:list zv) := match poly31 M ta tb (vv f) P with Some (h,c1,c2) => (h=?H)%Z && (c1<=?BZ)%Z && (c2<=?BZ)%Z | None => false end.
Lemma b0 : bon31 M0 ta0 tb0 29 3489796 P0 = true. Proof. vm_compute. reflexivity. Qed.
Lemma b1 : bon31 M1 ta1 tb1 13 6607357 P1 = true. Proof. vm_compute. reflexivity. Qed.
Lemma b2 : bon31 M2 ta2 tb2 29 13653246 P2 = true. Proof. vm_compute. reflexivity. Qed.
Lemma b3 : bon31 M3 ta3 tb3 53 17660292 P3 = true. Proof. vm_compute. reflexivity. Qed.
Lemma b4 : bon31 M4 ta4 tb4 37 19864689 P4 = true. Proof. vm_compute. reflexivity. Qed.
Lemma b5 : bon31 M5 ta5 tb5 113 20627403 P5 = true. Proof. vm_compute. reflexivity. Qed.
Lemma EE_relS : relS EE. Proof. apply rv_relS. lia. intros [|[|[|e]]] He; [vm_compute; reflexivity| vm_compute; reflexivity|vm_compute; reflexivity|lia]. Qed.
Lemma cv_le t1 t2 c1 c2 b t : t1<t2 -> t1<=t<=t2 -> c1<=b -> c2<=b -> cv t1 t2 c1 c2 t<=b.
Proof. intros H Ht H1 H2. unfold cv. apply (Rmult_le_reg_r (t2-t1)). lra. replace (((t2-t)*c1+(t-t1)*c2)/(t2-t1)*(t2-t1)) with ((t2-t)*c1+(t-t1)*c2) by (field; lra).
 assert ((t2-t)*c1<=(t2-t)*b) by (apply Rmult_le_compat_l; lra). assert ((t-t1)*c2<=(t-t1)*b) by (apply Rmult_le_compat_l; lra). lra. Qed.
(* un polygone accepte donne tout un intervalle d'angles *)
Lemma bon31_ok M ta tb f H P th : (0<f)%Z -> M = (156*f)%Z -> (ta<tb)%Z -> (0<H)%Z -> P<>[] -> bon31 M ta tb f H P = true -> exw (rv M (last P (vv f))) (gm 1 1 (rotS (4*th) EE)) -> relS (rv M (last P (vv f))) ->
 exists Mc, 0<=Mc /\ forall dl h psi, 0<=dl -> 0<=h -> 4*th+IZR ta*IZR H/10^9<=psi<=4*th+IZR tb*IZR H/10^9 -> atteintS 1 1 1 dl h EE (gm 1 1 (rotS psi EE)) (IZR BZ/10^9+Mc*(dl+h)).
Proof. intros f0 EM Ht H0 NP Hb Ew Rl. unfold bon31 in Hb. destruct (poly31 M ta tb (vv f) P) as [[[h c1] c2]|] eqn:E; [|discriminate]. bz. apply Z.eqb_eq in H1. subst h. destruct (poly31_ok M ta tb Ht P (vv f) H c1 c2 NP E) as [Mc [m0_ K]]. exists Mc. split; auto. intros dl h psi d0 h0 Hp. apply IZR_lt in H0. apply IZR_lt in Ht. apply IZR_le in H2,H3.
 set (t := (psi-4*th)*10^6/IZR H). assert (Et: t*(IZR H/10^6) = psi-4*th) by (unfold t; field; lra).
 assert (Ht': IZR ta/1000<=t<=IZR tb/1000). { split; apply (Rmult_le_reg_r (IZR H/10^6)); try lra; rewrite Et; lra. }
 pose proof (K dl h 0 t d0 h0 Ht') as Q. rewrite Et in Q. apply (aS_ext 1 1 1 dl h (rotS 0 (rv M (vv f))) (rotS (0+(psi-4*th)) (rv M (last P (vv f))))).
 - eapply exS_t. apply rotS_0. subst M. apply IZR_lt in f0. split. intros i Hi. unfold EE,rv,vv. rewrite !mult_IZR. replace (112*IZR f/(156*IZR f)) with (112*1/156) by (field; lra). replace (0/(156*IZR f)) with (0/156) by (field; lra). replace (153*IZR f/(156*IZR f)) with (153*1/156) by (field; lra). replace (-153*IZR f/(156*IZR f)) with (-153*1/156) by (field; lra). reflexivity. unfold exw,EE,rv,vv,wa,wb,wc,wd,ptw. rewrite !mult_IZR. repeat split; field; lra.
 - eapply exS_t. apply rotS_ext. apply (relS_w _ (gm 1 1 (rotS (4*th) EE))); auto. apply gm_relS; [lia|ring|]. apply rotS_relS. exact EE_relS. eapply exS_t. apply exS_s. apply gm_rot; [lia|ring|]. apply rotS_relS. exact EE_relS. apply gm_ext. lia. eapply exS_t. apply rotS_rotS. replace (0+(psi-4*th)+4*th) with psi by ring. apply exS_r.
 - eapply aS_le; [|exact Q]. apply Rplus_le_compat_r. apply cv_le; lra. Qed.
(* le bout d'un polygone *)
Lemma bout31 M f p th c s : (0<f)%Z -> M = (156*f)%Z -> cos th = IZR c/IZR f -> sin th = IZR s/IZR f -> p = ((153*c+153*s)%Z,(153*s-153*c)%Z,(112*c)%Z,(112*s)%Z) -> exw (rv M p) (gm 1 1 (rotS (4*th) EE)).
Proof. intros f0 EM Hc Hs Ep. subst M p. apply IZR_lt in f0. unfold exw. destruct (gm_w 1 1 (rotS (4*th) EE) ltac:(lia)) as [-> [-> [-> ->]]]. destruct (rotS_w (4*th) EE) as [-> [-> [-> ->]]]. replace (4*th/4) with th by field. rewrite Hc,Hs. unfold EE,rv,vv,wa,wb,wc,wd,ptw. rewrite ?mult_IZR,?plus_IZR,?minus_IZR,?mult_IZR. repeat split; field; lra. Qed.
