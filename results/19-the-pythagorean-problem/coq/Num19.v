(* Ce que disent les nombres a la fin du calcul : le corps 3 est loin, rapide, et le couple tourne. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen5 Prog2 Pas2 Base Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2 Long2 Cube Fuite Cert. Import ListNotations. Open Scope R_scope.
Lemma u200 : Num.un P = IZR (2^200). Proof. reflexivity. Qed.
Lemma qz z a b m : (0<m)%Z -> (a*2^200<=m*zz z<=b*2^200)%Z -> IZR a/IZR m<=q z<=IZR b/IZR m.
Proof. intros m0 [H1 H2]. assert (M: 0<IZR m) by now apply IZR_lt. assert (U: 0<IZR (2^200)) by (apply IZR_lt; reflexivity). apply IZR_le in H1,H2. rewrite !mult_IZR in H1,H2. unfold q. rewrite u200. set (u := IZR (2^200)) in *. set (v := IZR (zz z)) in *.
 split. - apply Rmult_le_reg_r with (IZR m*u). now apply Rmult_lt_0_compat. replace (IZR a/IZR m*(IZR m*u)) with (IZR a*u) by (field; lra). replace (v/u*(IZR m*u)) with (IZR m*v) by (field; lra). exact H1.
 - apply Rmult_le_reg_r with (IZR m*u). now apply Rmult_lt_0_compat. replace (IZR b/IZR m*(IZR m*u)) with (IZR b*u) by (field; lra). replace (v/u*(IZR m*u)) with (IZR m*v) by (field; lra). exact H2. Qed.
Lemma borne0 : IZR (3411591)/IZR 1000000<=q (nz 0 c_8)<=IZR (3411592)/IZR 1000000. Proof. apply qz. reflexivity. split; vm_compute; discriminate. Qed.
Lemma borne1 : IZR (8245623)/IZR 1000000<=q (nz 1 c_8)<=IZR (8245624)/IZR 1000000. Proof. apply qz. reflexivity. split; vm_compute; discriminate. Qed.
Lemma borne2 : IZR (-2390283)/IZR 1000000<=q (nz 2 c_8)<=IZR (-2390282)/IZR 1000000. Proof. apply qz. reflexivity. split; vm_compute; discriminate. Qed.
Lemma borne3 : IZR (-8515684)/IZR 1000000<=q (nz 3 c_8)<=IZR (-8515683)/IZR 1000000. Proof. apply qz. reflexivity. split; vm_compute; discriminate. Qed.
Lemma borne4 : IZR (489769)/IZR 1000000<=q (nz 4 c_8)<=IZR (489770)/IZR 1000000. Proof. apply qz. reflexivity. split; vm_compute; discriminate. Qed.
Lemma borne5 : IZR (2531377)/IZR 1000000<=q (nz 5 c_8)<=IZR (2531378)/IZR 1000000. Proof. apply qz. reflexivity. split; vm_compute; discriminate. Qed.
Lemma borne6 : IZR (-1348248)/IZR 1000000<=q (nz 6 c_8)<=IZR (-1348247)/IZR 1000000. Proof. apply qz. reflexivity. split; vm_compute; discriminate. Qed.
Lemma borne7 : IZR (-2633071)/IZR 1000000<=q (nz 7 c_8)<=IZR (-2633070)/IZR 1000000. Proof. apply qz. reflexivity. split; vm_compute; discriminate. Qed.
Lemma bY : q Y_8<=1/1000000. Proof. destruct (qz Y_8 0 1 1000000) as [_ H]. reflexivity. split; vm_compute; discriminate. exact H. Qed.
Lemma proche x : cube c_8 Y_8 x -> 3411590/1000000<=x 0%nat<=3411593/1000000 /\ 8245622/1000000<=x 1%nat<=8245625/1000000 /\ -2390284/1000000<=x 2%nat<=-2390281/1000000 /\ -8515685/1000000<=x 3%nat<=-8515682/1000000 /\ 489768/1000000<=x 4%nat<=489771/1000000 /\ 2531376/1000000<=x 5%nat<=2531379/1000000 /\ -1348249/1000000<=x 6%nat<=-1348246/1000000 /\ -2633072/1000000<=x 7%nat<=-2633069/1000000.
Proof. intro H. pose proof bY as Y0. pose proof (fun i Hi => proj1 (Rabs_le_between _ _) (H i Hi)) as K. pose proof (K 0%nat ltac:(lia)). pose proof (K 1%nat ltac:(lia)). pose proof (K 2%nat ltac:(lia)). pose proof (K 3%nat ltac:(lia)). pose proof (K 4%nat ltac:(lia)). pose proof (K 5%nat ltac:(lia)). pose proof (K 6%nat ltac:(lia)). pose proof (K 7%nat ltac:(lia)).
 pose proof borne0. pose proof borne1. pose proof borne2. pose proof borne3. pose proof borne4. pose proof borne5. pose proof borne6. pose proof borne7. repeat split; lra. Qed.
Theorem nombres x : net x -> cube c_8 Y_8 x -> 887/100<=Sx (full x) /\ 271/100<=Wx (full x) /\ Lb (full x)<=-(3355/10000) /\ 2/3<full x 10%nat.
Proof. intros N H. destruct (proche x H) as [h0 [h1 [h2 [h3 [h4 [h5 [h6 h7]]]]]]]. unfold Sx,Wx,Lb,X1,Y1,U1,V1. rewrite !full_lt by lia. split. lra. split. lra. split.
 - set (a := x 0%nat+x 2%nat). set (b := x 1%nat+x 3%nat). set (c := x 4%nat+x 6%nat). set (d := x 5%nat+x 7%nat). assert (A: 102130/100000<=a<=102132/100000) by (unfold a; lra). assert (B: -27007/100000<=b<=-27005/100000) by (unfold b; lra). assert (C: -85849/100000<=c<=-85847/100000) by (unfold c; lra). assert (D: -10170/100000<=d<=-10168/100000) by (unfold d; lra). nra.
 - cbn [full]. unfold r1,X1,Y1. set (a := x 0%nat+x 2%nat). set (b := x 1%nat+x 3%nat). assert (A: 102130/100000<=a<=102132/100000) by (unfold a; lra). assert (B: -27007/100000<=b<=-27005/100000) by (unfold b; lra). assert (P0: 0<a*a+b*b) by nra. assert (L: a*a+b*b<9/4) by nra.
   assert (S: sqrt (a*a+b*b)<3/2). { replace (3/2) with (sqrt (9/4)). apply sqrt_lt_1_alt. lra. replace (9/4) with (3/2*(3/2)) by field. apply sqrt_square. lra. } pose proof (sqrt_lt_R0 _ P0). replace (2/3) with (/(3/2)) by field. apply Rinv_lt_contravar; [|exact S]. apply Rmult_lt_0_compat; lra. Qed.
(* la duree totale *)
Definition somme (l:list BigZ.t) := fold_right (fun a t => zz a+t)%Z 0%Z l.
Lemma duree_z l : duree l = 31/32*(IZR (somme l)/IZR (2^48)).
Proof. induction l as [|a l IH]. unfold duree,somme. simpl fold_right. unfold Rdiv. ring. unfold duree,somme in *. cbn [fold_right]. rewrite IH,plus_IZR. unfold TT,sig,HH. field. apply IZR_neq. discriminate. Qed.
Definition tous_les_pas := l_1++l_2++l_3++l_4++l_5++l_6++l_7++l_8.
Lemma aux u v : 0<u -> 62*32*u<=31*v -> 10*31*v<=621*32*u -> 62<=31/32*(v/u)<=621/10.
Proof. intros U Z1 Z2. split; apply Rmult_le_reg_r with u; auto; replace (31/32*(v/u)*u) with (31/32*v) by (field; lra); lra. Qed.
Lemma duree_tot : 62<=duree tous_les_pas<=621/10.
Proof. rewrite duree_z. assert (Z: (62*32*2^48<=31*somme tous_les_pas)%Z /\ (10*31*somme tous_les_pas<=621*32*2^48)%Z) by (split; vm_compute; discriminate). destruct Z as [Z1 Z2]. apply IZR_le in Z1. apply IZR_le in Z2. rewrite !mult_IZR in Z1. rewrite !mult_IZR in Z2. apply aux; [apply IZR_lt; reflexivity|exact Z1|exact Z2]. Qed.
