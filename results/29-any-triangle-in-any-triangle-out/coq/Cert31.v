(* Un controleur, en nombres entiers, pour les chemins polygonaux.  Un sommet est un spineur entier divise par M ; le controleur calcule lui-meme les durees, les parts de rotation et les cordes, puis arrondit au-dessus. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Etat30 Rot30 Spin31 Exis31 Conc31 Rel31 Relie31 RotS31 Coupe31 Seg31 Tour31. Import ListNotations.
Definition zv := (Z*Z*Z*Z)%type.
Open Scope Z_scope.
Definition Ru (e:nat) (v:zv) : Z*Z := let '(a,b,c,d) := v in match e with 0%nat => (a*a-b*b+c*c-d*d,2*(a*b+c*d)) | 1%nat => (a*a-b*b-c*c+d*d,2*(a*b-c*d)) | _ => (2*(a*c-b*d),2*(a*d+b*c)) end.
Definition Zp (p:Z*Z) : Z*Z := let '(u,v) := p in (u*u-v*v,2*u*v).
Definition Nn (p:Z*Z) : Z := let '(u,v) := p in (u*u+v*v)*(u*u+v*v).
Definition pdt (p q:Z*Z) := fst p*fst q+snd p*snd q.
Definition Dn2 (p q:Z*Z) := (fst q-fst p)*(fst q-fst p)+(snd q-snd p)*(snd q-snd p).
Definition Qj (p q:Z*Z) := (fst q-fst p)*-snd p+(snd q-snd p)*fst p.
Definition Xi4 (x y:zv) := let '(a,b,c,d) := x in let '(a',b',c',d') := y in a*a'+b*b'+c*c'+d*d'.
Definition E6 := 1000000. Definition E9 := 1000000000.
(* corde au-dessus de 1/racine : S4 = 4S, lo et hi au meme facteur ; rend A, B *)
Definition corde (S4 lo hi:Z) : Z*Z*bool := let Fl := Z.sqrt (E6*E6*S4/lo)+1 in let Fh := Z.sqrt (E6*E6*S4/hi)+1 in let B := (Fl-Fh)*1000*S4/(hi-lo) in let A := Z.max (Fl*1000+B*lo/S4) (Fh*1000+B*hi/S4)+1 in
 (A,B,(0<?lo) && (lo<?hi) && (0<=?Fl) && (0<=?Fh) && (E6*E6*S4<=?Fl*Fl*lo) && (E6*E6*S4<=?Fh*Fh*hi) && (Fl*1000*S4<=?A*S4-B*lo) && (Fh*1000*S4<=?A*S4-B*hi)).
Record cote31 := Cote { cN : Z; cD : Z; cQ : Z; cA : Z; cB : Z; cL : Z; cO : bool }.
Definition cote (S4:Z) (p q:Z*Z) : cote31 := let zp := Zp p in let zq := Zp q in let nx := Nn p in let ny := Nn q in let D := Dn2 zp zq in let lo := 4*Z.min nx ny-D in let hi := 4*Z.max nx ny in let '(A,B,o) := corde S4 lo hi in Cote (nx+ny) D (Qj zp zq) A B lo (o && (0<?pdt p q) && (0<?pdt p p) && (0<?pdt q q)).
Definition pas31 (M t1 t2:Z) (x y:zv) : option (Z*Z*Z) :=
 let M2 := M*M in let M4 := M2*M2 in let S := 16*(M4*M4) in let S4 := 4*S in
 let c0 := cote S4 (Ru 0 x) (Ru 0 y) in let c1 := cote S4 (Ru 1 x) (Ru 1 y) in let c2 := cote S4 (Ru 2 x) (Ru 2 y) in
 let KK := cD c0+cD c1+cD c2 in let NN := cN c0+cN c1+cN c2 in let QQ := cQ c0+cQ c1+cQ c2 in let II := 3*NN-KK in
 let UU := (6*S*cA c0-cB c0*(3*cN c0-cD c0))+(6*S*cA c1-cB c1*(3*cN c1-cD c1))+(6*S*cA c2-cB c2*(3*cN c2-cD c2)) in
 let T := Z.sqrt (E9*E9*E9*KK/UU) in let H := T*36*S/(1000*II) in let st := S*T in
 let f := fun t => (6*(E9*E9*E9)*KK+12*(E9*E9)*(t*(H*QQ))+E9*(t*H*(t*H)*II)+6*(T*T*UU)) in
 let c := fun t => f t*1/(36*E9*st)+1 in
 if cO c0 && cO c1 && cO c2 && (0<?Xi4 x y) && (0<?T) && (0<?M) && (f t1<=?c t1*(36*E9*st)) && (f t2<=?c t2*(36*E9*st)) then Some (H,c t1,c t2) else None.
Fixpoint poly31 (M t1 t2:Z) (v:zv) (l:list zv) : option (Z*Z*Z) := match l with [] => Some (0,0,0) | w::l' => match pas31 M t1 t2 v w with Some (h,c1,c2) => match poly31 M t1 t2 w l' with Some (h',c1',c2') => Some (h+h',c1+c1',c2+c2') | None => None end | None => None end end.
Close Scope Z_scope.
Open Scope R_scope.
Lemma corde_R r L H al be f g : 0<L -> L<H -> 0<r -> L<=r^2<=H -> 0<=f -> 0<=g -> 1<=f^2*L -> 1<=g^2*H -> f<=al-be*L -> g<=al-be*H -> /r<=al-be*r^2.
Proof. intros L0 LH r0 Hr f0 g0 F G A B. set (a := sqrt L). set (b := sqrt H). assert (a0: 0<a) by (apply sqrt_lt_R0; auto). assert (b0: 0<b) by (apply sqrt_lt_R0; lra). assert (Ea: a^2 = L) by (unfold a; rewrite pow2_sqrt; lra). assert (Eb: b^2 = H) by (unfold b; rewrite pow2_sqrt; lra).
 assert (fa: 1<=f*a). { apply Rnot_lt_le. intro N. assert (0<=f*a) by (apply Rmult_le_pos; lra). assert ((f*a)*(f*a)<1*1) by (apply Rmult_le_0_lt_compat; lra). rewrite <- Ea in F. lra. } assert (gb: 1<=g*b). { apply Rnot_lt_le. intro N. assert (0<=g*b) by (apply Rmult_le_pos; lra). assert ((g*b)*(g*b)<1*1) by (apply Rmult_le_0_lt_compat; lra). rewrite <- Eb in G. lra. }
 assert (ar: a<=r). { apply Rnot_lt_le. intro N. assert (r*r<a*a) by (apply Rmult_le_0_lt_compat; lra). lra. } assert (rb: r<=b). { apply Rnot_lt_le. intro N. assert (b*b<r*r) by (apply Rmult_le_0_lt_compat; lra). lra. }
 assert (fa': /a<=al-be*L). { apply Rle_trans with f; auto. apply (Rmult_le_reg_r a); auto. rewrite Rinv_l by lra. exact fa. } assert (gb': /b<=al-be*H). { apply Rle_trans with g; auto. apply (Rmult_le_reg_r b); auto. rewrite Rinv_l by lra. exact gb. }
 assert (P: 0<=(b^2-r^2)*/a+(r^2-a^2)*/b-(b^2-a^2)*/r). { replace ((b^2-r^2)*/a+(r^2-a^2)*/b-(b^2-a^2)*/r) with ((b-r)*(r-a)*(b-a)*(a+b+r)*/(a*b*r)) by (field; lra). assert (0<a*b*r) by (repeat apply Rmult_lt_0_compat; auto). apply Rmult_le_pos; [|left; now apply Rinv_0_lt_compat]. repeat apply Rmult_le_pos; lra. }
 assert (Q1: (b^2-r^2)*/a<=(b^2-r^2)*(al-be*L)) by (apply Rmult_le_compat_l; lra). assert (Q2: (r^2-a^2)*/b<=(r^2-a^2)*(al-be*H)) by (apply Rmult_le_compat_l; lra).
 apply (Rmult_le_reg_l (b^2-a^2)). lra. rewrite <- Ea in Q1. rewrite <- Eb in Q2. replace ((b^2-a^2)*(al-be*r^2)) with ((b^2-r^2)*(al-be*a^2)+(r^2-a^2)*(al-be*b^2)) by ring. lra. Qed.
Ltac zr := repeat (rewrite ?mult_IZR,?plus_IZR,?minus_IZR,?opp_IZR).
Lemma andb4 a b : a && b = true -> a = true /\ b = true. Proof. apply andb_prop. Qed.
Ltac bz := repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H | H : (_ <? _)%Z = true |- _ => apply Z.ltb_lt in H | H : (_ <=? _)%Z = true |- _ => apply Z.leb_le in H end.
Lemma E6r : IZR E6 = 1000000. Proof. reflexivity. Qed.
Lemma E9r : IZR E9 = 1000000000. Proof. reflexivity. Qed.
Lemma corde_ok S4 lo hi A B r : (0<S4)%Z -> corde S4 lo hi = (A,B,true) -> 0<r -> IZR lo<=IZR S4*r^2<=IZR hi -> /r<=IZR A/10^9-IZR B/10^9*r^2 /\ 0<IZR lo.
Proof. intros S0 E r0 Hr. unfold corde in E. set (Fl := (Z.sqrt (E6*E6*S4/lo)+1)%Z) in *. set (Fh := (Z.sqrt (E6*E6*S4/hi)+1)%Z) in *. set (B' := ((Fl-Fh)*1000*S4/(hi-lo))%Z) in *. set (A' := (Z.max (Fl*1000+B'*lo/S4) (Fh*1000+B'*hi/S4)+1)%Z) in *. pose proof (f_equal (fun p => fst (fst p)) E) as EA. pose proof (f_equal (fun p => snd (fst p)) E) as EB. apply (f_equal snd) in E. unfold fst,snd in EA,EB,E. subst A B. clearbody A' B' Fl Fh. bz.
 repeat match goal with H : (_ < _)%Z |- _ => apply IZR_lt in H | H : (_ <= _)%Z |- _ => apply IZR_le in H end. repeat match goal with H : context [IZR (_ * _)] |- _ => rewrite mult_IZR in H | H : context [IZR (_ - _)] |- _ => rewrite minus_IZR in H end. rewrite E6r in *. set (s := IZR S4) in *. assert (s0: 0<s) by exact S0. split; [|assumption].
 apply (corde_R r (IZR lo/s) (IZR hi/s) _ _ (IZR Fl/10^6) (IZR Fh/10^6)); auto.
 - now apply Rdiv_lt_0_compat.
 - apply (Rmult_lt_reg_r s); auto. replace (IZR lo/s*s) with (IZR lo) by (field; lra). replace (IZR hi/s*s) with (IZR hi) by (field; lra). assumption.
 - split; apply (Rmult_le_reg_r s); auto. replace (IZR lo/s*s) with (IZR lo) by (field; lra). lra. replace (IZR hi/s*s) with (IZR hi) by (field; lra). lra.
 - apply Rmult_le_pos; lra.
 - apply Rmult_le_pos; lra.
 - apply (Rmult_le_reg_r (1000000*1000000*s)). lra. replace ((IZR Fl/10^6)^2*(IZR lo/s)*(1000000*1000000*s)) with (IZR Fl*IZR Fl*IZR lo) by (field; lra). lra.
 - apply (Rmult_le_reg_r (1000000*1000000*s)). lra. replace ((IZR Fh/10^6)^2*(IZR hi/s)*(1000000*1000000*s)) with (IZR Fh*IZR Fh*IZR hi) by (field; lra). lra.
 - apply (Rmult_le_reg_r (10^9*s)). lra. replace ((IZR A'/10^9-IZR B'/10^9*(IZR lo/s))*(10^9*s)) with (IZR A'*s-IZR B'*IZR lo) by (field; lra). replace (IZR Fl/10^6*(10^9*s)) with (IZR Fl*1000*s) by field. lra.
 - apply (Rmult_le_reg_r (10^9*s)). lra. replace ((IZR A'/10^9-IZR B'/10^9*(IZR hi/s))*(10^9*s)) with (IZR A'*s-IZR B'*IZR hi) by (field; lra). replace (IZR Fh/10^6*(10^9*s)) with (IZR Fh*1000*s) by field. lra. Qed.
(* du point entier au point reel *)
Definition rv (M:Z) (v:zv) : vec := let '(a,b,c,d) := v in ptw (IZR a/IZR M) (IZR b/IZR M) (IZR c/IZR M) (IZR d/IZR M).
Lemma ptw_l a b c d : l1 0 (ptw a b c d) = (a^2-b^2+c^2-d^2)/2 /\ l2 0 (ptw a b c d) = a*b+c*d /\ l1 1 (ptw a b c d) = (a^2-b^2-c^2+d^2)/2 /\ l2 1 (ptw a b c d) = a*b-c*d /\ l1 2 (ptw a b c d) = a*c-b*d /\ l2 2 (ptw a b c d) = a*d+b*c. Proof. repeat split. Qed.
Section V.
Variable M : Z. Hypothesis M0 : (0<M)%Z.
Notation m := (IZR M).
Lemma m0 : 0<m. Proof. now apply IZR_lt. Qed.
Lemma rv_l e v : (e<3)%nat -> l1 e (rv M v) = IZR (fst (Ru e v))/(2*m^2) /\ l2 e (rv M v) = IZR (snd (Ru e v))/(2*m^2).
Proof. intro He. pose proof m0 as H. destruct v as [[[a b] c] d]. unfold rv. destruct (ptw_l (IZR a/m) (IZR b/m) (IZR c/m) (IZR d/m)) as [h0 [h1 [h2 [h3 [h4 h5]]]]]. destruct e as [|[|[|e]]]; [rewrite h0,h1|rewrite h2,h3|rewrite h4,h5|lia]; unfold Ru,fst,snd; zr; split; field; lra. Qed.
Lemma rv_relS v : (forall e, (e<3)%nat -> (0<pdt (Ru e v) (Ru e v))%Z) -> relS (rv M v).
Proof. intro H. pose proof m0 as Hm. destruct v as [[[a b] c] d]. pose proof (H 0%nat ltac:(lia)) as h0. pose proof (H 1%nat ltac:(lia)) as h1. pose proof (H 2%nat ltac:(lia)) as h2. apply IZR_lt in h0,h1,h2. unfold pdt,Ru,fst,snd in h0,h1,h2. revert h0 h1 h2. zr. intros h0 h1 h2. unfold rv. apply ptw_relS. assert (q: 0</m^4) by (apply Rinv_0_lt_compat; apply pow_lt; auto). unfold nzw.
 split; [|split].
 - replace (((IZR a/m)^2-(IZR b/m)^2+(IZR c/m)^2-(IZR d/m)^2)^2+(2*(IZR a/m*(IZR b/m)+IZR c/m*(IZR d/m)))^2) with (((IZR a*IZR a-IZR b*IZR b+IZR c*IZR c-IZR d*IZR d)*(IZR a*IZR a-IZR b*IZR b+IZR c*IZR c-IZR d*IZR d)+2*(IZR a*IZR b+IZR c*IZR d)*(2*(IZR a*IZR b+IZR c*IZR d)))*/m^4) by (field; lra). now apply Rmult_lt_0_compat.
 - replace (((IZR a/m)^2-(IZR b/m)^2-(IZR c/m)^2+(IZR d/m)^2)^2+(2*(IZR a/m*(IZR b/m)-IZR c/m*(IZR d/m)))^2) with (((IZR a*IZR a-IZR b*IZR b-IZR c*IZR c+IZR d*IZR d)*(IZR a*IZR a-IZR b*IZR b-IZR c*IZR c+IZR d*IZR d)+2*(IZR a*IZR b-IZR c*IZR d)*(2*(IZR a*IZR b-IZR c*IZR d)))*/m^4) by (field; lra). now apply Rmult_lt_0_compat.
 - replace ((IZR a/m*(IZR c/m)-IZR b/m*(IZR d/m))^2+(IZR a/m*(IZR d/m)+IZR b/m*(IZR c/m))^2) with ((2*(IZR a*IZR c-IZR b*IZR d)*(2*(IZR a*IZR c-IZR b*IZR d))+2*(IZR a*IZR d+IZR b*IZR c)*(2*(IZR a*IZR d+IZR b*IZR c)))*(/4*/m^4)) by (field; lra). apply Rmult_lt_0_compat; auto. lra. Qed.
Lemma rv_xi x y : xi (rv M x) (rv M y) = IZR (Xi4 x y)/m^2.
Proof. pose proof m0 as Hm. destruct x as [[[a b] c] d]. destruct y as [[[a' b'] c'] d']. unfold rv,xi,wa,wb,wc,wd,ptw,Xi4. zr. field. lra. Qed.
Lemma rv_dt e x y : (e<3)%nat -> dt e (rv M x) (rv M y) = IZR (pdt (Ru e x) (Ru e y))/(4*m^4).
Proof. intro He. pose proof m0 as Hm. unfold dt. destruct (rv_l e x He) as [-> ->]. destruct (rv_l e y He) as [-> ->]. unfold pdt. zr. field. lra. Qed.
Lemma rv_s e v : (e<3)%nat -> relS (rv M v) -> s1 e (rv M v) = IZR (fst (Zp (Ru e v)))/(4*m^4) /\ s2 e (rv M v) = IZR (snd (Zp (Ru e v)))/(4*m^4).
Proof. intros He [Rz _]. pose proof m0 as Hm. destruct (Rz e He) as [<- [<- _]]. destruct (rv_l e v He) as [-> ->]. destruct (Ru e v) as [u w]. unfold Zp,fst,snd. zr. split; field; lra. Qed.
Lemma rv_n e v : (e<3)%nat -> relS (rv M v) -> ns e (rv M v)^2 = IZR (Nn (Ru e v))/(16*m^8).
Proof. intros He Rz. pose proof m0 as Hm. rewrite nsq. destruct (rv_s e v He Rz) as [-> ->]. destruct (Ru e v) as [u w]. unfold Zp,Nn,fst,snd. zr. field. lra. Qed.
Lemma dfr_s e x y : s1 e (dfr x y) = s1 e y-s1 e x /\ s2 e (dfr x y) = s2 e y-s2 e x. Proof. unfold dfr. destruct e as [|[|e]]; cbn [s1 s2]; split; ring. Qed.
Lemma rv_nd e x y : (e<3)%nat -> relS (rv M x) -> relS (rv M y) -> nd e (rv M x) (rv M y) = IZR (Dn2 (Zp (Ru e x)) (Zp (Ru e y)))/(16*m^8).
Proof. intros He Rx Ry. pose proof m0 as Hm. unfold nd. destruct (dfr_s e (rv M x) (rv M y)) as [-> ->]. destruct (rv_s e x He Rx) as [-> ->]. destruct (rv_s e y He Ry) as [-> ->]. unfold Dn2. zr. field. lra. Qed.
Definition qj e x y := s1 e (dfr x y)*-s2 e x+s2 e (dfr x y)*s1 e x.
Lemma rv_qj e x y : (e<3)%nat -> relS (rv M x) -> relS (rv M y) -> qj e (rv M x) (rv M y) = IZR (Qj (Zp (Ru e x)) (Zp (Ru e y)))/(16*m^8).
Proof. intros He Rx Ry. pose proof m0 as Hm. unfold qj. destruct (dfr_s e (rv M x) (rv M y)) as [-> ->]. destruct (rv_s e x He Rx) as [-> ->]. destruct (rv_s e y He Ry) as [-> ->]. unfold Qj. zr. field. lra. Qed.
End V.
Lemma Q1_qj x y : Q1 (dfr x y) (Jx x) = (qj 0 x y+qj 1 x y+qj 2 x y)/3. Proof. rewrite Q1_e. unfold qj,Jx. cbn [s1 s2]. field. Qed.
Lemma K1_nd x y : K1 (dfr x y) = (nd 0 x y+nd 1 x y+nd 2 x y)/6. Proof. rewrite K1_e. unfold nd. cbn [s1 s2]. field. Qed.
Lemma K1_ns x : K1 x = (ns 0 x^2+ns 1 x^2+ns 2 x^2)/6. Proof. rewrite K1_e,!nsq. cbn [s1 s2]. field. Qed.
(* la distance au carre, le long du segment, reste entre min - D/4 et max *)
Lemma entre n0 n1 D t : 0<=D -> 0<=t<=1 -> Rmin n0 n1-D/4<=n0+t*(n1-n0-D)+t^2*D<=Rmax n0 n1.
Proof. intros HD Ht. replace (n0+t*(n1-n0-D)+t^2*D) with ((1-t)*n0+t*n1-t*(1-t)*D) by ring. pose proof (Rmin_l n0 n1). pose proof (Rmin_r n0 n1). pose proof (Rmax_l n0 n1). pose proof (Rmax_r n0 n1).
 assert (t*(1-t)<=1/4) by (pose proof (pow2_ge_0 (t-1/2)); lra). assert (0<=t*(1-t)) by (apply Rmult_le_pos; lra). assert (t*(1-t)*D<=1/4*D) by (apply Rmult_le_compat_r; auto). assert (0<=t*(1-t)*D) by (apply Rmult_le_pos; auto).
 assert ((1-t)*Rmin n0 n1<=(1-t)*n0) by (apply Rmult_le_compat_l; lra). assert (t*Rmin n0 n1<=t*n1) by (apply Rmult_le_compat_l; lra). assert ((1-t)*n0<=(1-t)*Rmax n0 n1) by (apply Rmult_le_compat_l; lra). assert (t*n1<=t*Rmax n0 n1) by (apply Rmult_le_compat_l; lra). lra. Qed.
Lemma IZR_min a b : IZR (Z.min a b) = Rmin (IZR a) (IZR b). Proof. destruct (Z.min_spec a b) as [[H ->]|[H ->]]; symmetry; [apply Rmin_left|apply Rmin_right]; apply IZR_le; lia. Qed.
Lemma IZR_max a b : IZR (Z.max a b) = Rmax (IZR a) (IZR b). Proof. destruct (Z.max_spec a b) as [[H ->]|[H ->]]; symmetry; [apply Rmax_right|apply Rmax_left]; apply IZR_le; lia. Qed.
Lemma cote_inv S4 p q : cO (cote S4 p q) = true -> corde S4 (cL (cote S4 p q)) (4*Z.max (Nn p) (Nn q)) = (cA (cote S4 p q),cB (cote S4 p q),true) /\ (0<pdt p q)%Z /\ (0<pdt p p)%Z /\ (0<pdt q q)%Z.
Proof. unfold cote. destruct (corde S4 (4*Z.min (Nn p) (Nn q)-Dn2 (Zp p) (Zp q)) (4*Z.max (Nn p) (Nn q))) as [[A B] o] eqn:E. cbn [cO cL cA cB]. intro H. bz. subst o. auto. Qed.
Lemma cote_f S4 p q : cN (cote S4 p q) = (Nn p+Nn q)%Z /\ cD (cote S4 p q) = Dn2 (Zp p) (Zp q) /\ cQ (cote S4 p q) = Qj (Zp p) (Zp q) /\ cL (cote S4 p q) = (4*Z.min (Nn p) (Nn q)-Dn2 (Zp p) (Zp q))%Z.
Proof. unfold cote. destruct (corde S4 (4*Z.min (Nn p) (Nn q)-Dn2 (Zp p) (Zp q)) (4*Z.max (Nn p) (Nn q))) as [[A B] o]. now repeat split. Qed.
Lemma Dn2_0 p q : (0<=Dn2 p q)%Z. Proof. unfold Dn2. pose proof (Z.square_nonneg (fst q-fst p)). pose proof (Z.square_nonneg (snd q-snd p)). lia. Qed.
Lemma cote_ok M S4 e x y : (0<M)%Z -> IZR S4 = 64*IZR M^8 -> (e<3)%nat -> relS (rv M x) -> relS (rv M y) -> let c := cote S4 (Ru e x) (Ru e y) in cO c = true -> forall t, 0<=t<=1 ->
 /ns e (ligne (rv M x) (rv M y) t)<=IZR (cA c)/10^9-IZR (cB c)/10^9*ns e (ligne (rv M x) (rv M y) t)^2 /\ /ns e (ligne (rv M x) (rv M y) t)^2<=IZR S4/IZR (cL c) /\ 0<IZR (cL c).
Proof. intros M0 ES He Rx Ry c Hc t Ht. pose proof (m0 M M0) as Hm. assert (m8: 0<IZR M^8) by (apply pow_lt; auto). destruct (cote_inv _ _ _ Hc) as [Ec _]. fold c in Ec. destruct (cote_f S4 (Ru e x) (Ru e y)) as [_ [_ [_ EL]]]. fold c in EL.
 set (r := ns e (ligne (rv M x) (rv M y) t)). assert (r1: 0<=r) by apply sqrt_pos. assert (S0: (0<S4)%Z) by (apply lt_IZR; rewrite ES; lra).
 assert (Er: IZR S4*r^2 = 4*(IZR (Nn (Ru e x))+t*(IZR (Nn (Ru e y))-IZR (Nn (Ru e x))-IZR (Dn2 (Zp (Ru e x)) (Zp (Ru e y))))+t^2*IZR (Dn2 (Zp (Ru e x)) (Zp (Ru e y))))).
 { unfold r. rewrite nl,(rv_n M M0 e x He Rx),(rv_n M M0 e y He Ry),(rv_nd M M0 e x y He Rx Ry),ES. field. lra. }
 assert (B: IZR (cL c)<=IZR S4*r^2<=IZR (4*Z.max (Nn (Ru e x)) (Nn (Ru e y)))).
 { rewrite EL,Er. zr. rewrite IZR_min,IZR_max. pose proof (entre (IZR (Nn (Ru e x))) (IZR (Nn (Ru e y))) (IZR (Dn2 (Zp (Ru e x)) (Zp (Ru e y)))) t ltac:(apply IZR_le; apply Dn2_0) Ht). lra. }
 assert (L0: (0<cL c)%Z). { pose proof Ec as E'. unfold corde in E'. apply (f_equal snd) in E'. unfold snd in E'. bz. assumption. } apply IZR_lt in L0. assert (s0: 0<IZR S4) by now apply IZR_lt.
 assert (r0: 0<r). { destruct r1 as [r1|r1]; auto. exfalso. rewrite <- r1 in B. replace (IZR S4*0^2) with 0 in B by ring. lra. }
 destruct (corde_ok S4 (cL c) _ (cA c) (cB c) r S0 Ec r0 B) as [P _]. split; [exact P|split; auto]. apply (Rmult_le_reg_r (IZR (cL c)*r^2)). apply Rmult_lt_0_compat; auto. now apply pow_lt. replace (/r^2*(IZR (cL c)*r^2)) with (IZR (cL c)) by (field; lra). replace (IZR S4/IZR (cL c)*(IZR (cL c)*r^2)) with (IZR S4*r^2) by (field; lra). lra. Qed.
(* un pas du controleur *)
Definition cv (t1 t2 c1 c2 t:R) := ((t2-t)*c1+(t-t1)*c2)/(t2-t1).
Lemma convexe A B C t1 t2 c1 c2 t : 0<=C -> t1<t2 -> t1<=t<=t2 -> A+t1*B+t1^2*C<=c1 -> A+t2*B+t2^2*C<=c2 -> A+t*B+t^2*C<=cv t1 t2 c1 c2 t.
Proof. intros HC H Ht H1 H2. unfold cv. apply (Rmult_le_reg_r (t2-t1)). lra. replace (((t2-t)*c1+(t-t1)*c2)/(t2-t1)*(t2-t1)) with ((t2-t)*c1+(t-t1)*c2) by (field; lra).
 assert ((t2-t)*(A+t1*B+t1^2*C)<=(t2-t)*c1) by (apply Rmult_le_compat_l; lra). assert ((t-t1)*(A+t2*B+t2^2*C)<=(t-t1)*c2) by (apply Rmult_le_compat_l; lra). assert (0<=(t2-t)*(t-t1)*(t2-t1)*C) by (repeat apply Rmult_le_pos; lra). lra. Qed.
Theorem pas31_ok M t1 t2 x y H C1 C2 : pas31 M t1 t2 x y = Some (H,C1,C2) -> (t1<t2)%Z -> exists Mc, 0<=Mc /\ forall dl h phi t, 0<=dl -> 0<=h -> IZR t1/1000<=t<=IZR t2/1000 ->
 atteintS 1 1 1 dl h (rotS phi (rv M x)) (rotS (phi+t*(IZR H/10^6)) (rv M y)) (cv (IZR t1/1000) (IZR t2/1000) (IZR C1/10^9) (IZR C2/10^9) t+Mc*(dl+h)).
Proof. unfold pas31. cbv zeta. set (S := (16*(M*M*(M*M)*(M*M*(M*M))))%Z). set (S4 := (4*S)%Z). set (c0 := cote S4 (Ru 0 x) (Ru 0 y)). set (c1 := cote S4 (Ru 1 x) (Ru 1 y)). set (c2 := cote S4 (Ru 2 x) (Ru 2 y)). set (KK := (cD c0+cD c1+cD c2)%Z). set (NN := (cN c0+cN c1+cN c2)%Z). set (QQ := (cQ c0+cQ c1+cQ c2)%Z). set (II := (3*NN-KK)%Z).
 set (UU := (6*S*cA c0-cB c0*(3*cN c0-cD c0)+(6*S*cA c1-cB c1*(3*cN c1-cD c1))+(6*S*cA c2-cB c2*(3*cN c2-cD c2)))%Z). set (T := Z.sqrt (E9*E9*E9*KK/UU)). set (h0 := (T*36*S/(1000*II))%Z).
 set (f := fun t => (6*(E9*E9*E9)*KK+12*(E9*E9)*(t*(h0*QQ))+E9*(t*h0*(t*h0)*II)+6*(T*T*UU))%Z). set (c := fun t => (f t*1/(36*E9*(S*T))+1)%Z).
 match goal with |- _ -> ?P => change ((if (cO c0 && cO c1 && cO c2 && (0<?Xi4 x y)%Z && (0<?T)%Z && (0<?M)%Z && (f t1<=?c t1*(36*E9*(S*T)))%Z && (f t2<=?c t2*(36*E9*(S*T)))%Z) then Some (h0,c t1,c t2) else None) = Some (H,C1,C2) -> P) end.
 destruct (cO c0 && cO c1 && cO c2 && (0<?Xi4 x y)%Z && (0<?T)%Z && (0<?M)%Z && (f t1<=?c t1*(36*E9*(S*T)))%Z && (f t2<=?c t2*(36*E9*(S*T)))%Z) eqn:Eb; [|intros E; discriminate E]. intros E Ht12. assert (EH: h0 = H) by congruence. assert (EC1: c t1 = C1) by congruence. assert (EC2: c t2 = C2) by congruence. clear E. rewrite EC1,EC2 in Eb. clear EC1 EC2. clearbody c T. clearbody h0. subst h0. bz.
 match goal with K : (0<M)%Z |- _ => rename K into M0 end. pose proof (m0 M M0) as Hm. assert (m8: 0<IZR M^8) by (apply pow_lt; auto). assert (ES: IZR S = 16*IZR M^8) by (unfold S; zr; ring). assert (ES4: IZR S4 = 64*IZR M^8) by (unfold S4; zr; rewrite ES; ring).
 match goal with K : cO c0 = true |- _ => rename K into O0 end. match goal with K : cO c1 = true |- _ => rename K into O1 end. match goal with K : cO c2 = true |- _ => rename K into O2 end.
 destruct (cote_inv _ _ _ O0) as [_ [p0 [q0 r0]]]. destruct (cote_inv _ _ _ O1) as [_ [p1 [q1 r1]]]. destruct (cote_inv _ _ _ O2) as [_ [p2 [q2 r2]]].
 assert (Rx: relS (rv M x)) by (apply rv_relS; auto; intros [|[|[|e]]] He; auto; lia). assert (Ry: relS (rv M y)) by (apply rv_relS; auto; intros [|[|[|e]]] He; auto; lia).
 pose proof (cote_ok M S4 0 x y M0 ES4 ltac:(lia) Rx Ry O0) as K0. pose proof (cote_ok M S4 1 x y M0 ES4 ltac:(lia) Rx Ry O1) as K1'. pose proof (cote_ok M S4 2 x y M0 ES4 ltac:(lia) Rx Ry O2) as K2. fold c0 in K0. fold c1 in K1'. fold c2 in K2.
 set (al := fun e => match e with 0%nat => IZR (cA c0)/10^9 | 1%nat => IZR (cA c1)/10^9 | _ => IZR (cA c2)/10^9 end). set (be := fun e => match e with 0%nat => IZR (cB c0)/10^9 | 1%nat => IZR (cB c1)/10^9 | _ => IZR (cB c2)/10^9 end). set (ga := fun e => match e with 0%nat => IZR S4/IZR (cL c0) | 1%nat => IZR S4/IZR (cL c1) | _ => IZR S4/IZR (cL c2) end).
 set (th := IZR T/10^9). match goal with K : (0<T)%Z |- _ => rename K into T0 end. assert (T0r: 0<IZR T) by now apply IZR_lt. assert (th0: 0<th) by (unfold th; lra). assert (s40: 0<IZR S4) by lra.
 assert (g0: 0<=t3 ga). { unfold t3,ga. destruct (K0 0 ltac:(lra)) as [_ [_ l0]]. destruct (K1' 0 ltac:(lra)) as [_ [_ l1]]. destruct (K2 0 ltac:(lra)) as [_ [_ l2]]. assert (Dp: forall l, 0<l -> 0<=IZR S4/l) by (intros l Hl; apply Rlt_le,Rdiv_lt_0_compat; auto). pose proof (Dp _ l0). pose proof (Dp _ l1). pose proof (Dp _ l2). lra. }
 exists (th*(t3 ga+1)). split. apply Rmult_le_pos; lra. intros dl h phi t d0 h0' Ht.
 assert (Pr: forall k, atteintS 1 1 1 dl h (rotS phi (rv M x)) (rotS (phi+t*(IZR H/10^6)) (rv M y)) k -> forall k', k<=k' -> atteintS 1 1 1 dl h (rotS phi (rv M x)) (rotS (phi+t*(IZR H/10^6)) (rv M y)) k') by (intros k Hk k' L; eapply aS_le; eauto).
 eapply Pr. apply (segR dl h (rv M x) (rv M y) phi (t*(IZR H/10^6)) th al be ga); auto.
 - intros [|[|[|e]]] He; try lia; rewrite rv_dt by (auto; lia); (apply Rdiv_lt_0_compat; [now apply IZR_lt|]; assert (0<IZR M^4) by (apply pow_lt; auto); lra).
 - rewrite rv_xi by auto. apply Rdiv_lt_0_compat. now apply IZR_lt. now apply pow_lt.
 - intros [|[|[|e]]] He u Hu; try lia; [destruct (K0 u Hu) as [P [Q _]]|destruct (K1' u Hu) as [P [Q _]]|destruct (K2 u Hu) as [P [Q _]]]; split; auto.
 - destruct (cote_f S4 (Ru 0 x) (Ru 0 y)) as [n0 [d0' [j0 _]]]. destruct (cote_f S4 (Ru 1 x) (Ru 1 y)) as [n1 [d1 [j1 _]]]. destruct (cote_f S4 (Ru 2 x) (Ru 2 y)) as [n2 [d2 [j2 _]]]. fold c0 in n0,d0',j0. fold c1 in n1,d1,j1. fold c2 in n2,d2,j2.
   set (s := 16*IZR M^8) in *. assert (s0: 0<s) by (unfold s; lra).
   assert (F: K1 (dfr (rv M x) (rv M y)) = IZR KK/(6*s) /\ Q1 (dfr (rv M x) (rv M y)) (Jx (rv M x)) = IZR QQ/(3*s) /\ (K1 (rv M x)+K1 (rv M y))/2-K1 (dfr (rv M x) (rv M y))/6 = IZR II/(36*s)).
   { rewrite Q1_qj,K1_nd,!K1_ns. rewrite !(rv_n M M0) by (auto; lia). rewrite !(rv_nd M M0) by (auto; lia). rewrite !(rv_qj M M0) by (auto; lia). fold s. unfold II,KK,QQ,NN. rewrite n0,n1,n2,d0',d1,d2,j0,j1,j2. zr. repeat split; field; lra. }
   assert (FU: t3 (fun e => al e-be e*((ns e (rv M x)^2+ns e (rv M y)^2)/2-nd e (rv M x) (rv M y)/6)) = IZR UU/(6*10^9*s)).
   { unfold t3,al,be. rewrite !(rv_n M M0) by (auto; lia). rewrite !(rv_nd M M0) by (auto; lia). fold s. unfold UU. rewrite n0,n1,n2,d0',d1,d2. zr. rewrite ES. field. lra. }
   destruct F as [-> [-> ->]]. rewrite FU.
   assert (Cst_: forall tz Cz, (f tz<=Cz*(36*E9*(S*T)))%Z -> IZR KK/(6*s)/th+IZR tz/1000*(IZR H/10^6)*(IZR QQ/(3*s))/th+(IZR tz/1000*(IZR H/10^6))^2/th*(IZR II/(36*s))+th*(IZR UU/(6*10^9*s))<=IZR Cz/10^9).
   { intros tz Cz K. apply IZR_le in K. unfold f in K. revert K. zr. rewrite E9r,ES. fold s. intro K. apply (Rmult_le_reg_r (36*1000000000*(s*IZR T)*10^9)). { apply Rmult_lt_0_compat; [|lra]. apply Rmult_lt_0_compat; [lra|]. now apply Rmult_lt_0_compat. }
     replace (IZR Cz/10^9*(36*1000000000*(s*IZR T)*10^9)) with (IZR Cz*(36*1000000000*(s*IZR T))) by field. eapply Rle_trans; [|exact K]. right. unfold th. field. lra. }
   match goal with K : (f t1<=_)%Z, K' : (f t2<=_)%Z |- _ => pose proof (Cst_ _ _ K) as B1; pose proof (Cst_ _ _ K') as B2 end.
   assert (I0: 0<=IZR II/(36*s)). { apply Rmult_le_pos; [|left; apply Rinv_0_lt_compat; lra]. unfold II,NN,KK. rewrite n0,n1,n2,d0',d1,d2. zr. pose proof (rv_n M M0 0 x ltac:(lia) Rx) as a0. pose proof (rv_n M M0 1 x ltac:(lia) Rx) as a1. pose proof (rv_n M M0 2 x ltac:(lia) Rx) as a2. pose proof (rv_n M M0 0 y ltac:(lia) Ry) as b0. pose proof (rv_n M M0 1 y ltac:(lia) Ry) as b1. pose proof (rv_n M M0 2 y ltac:(lia) Ry) as b2. pose proof (rv_nd M M0 0 x y ltac:(lia) Rx Ry) as e0. pose proof (rv_nd M M0 1 x y ltac:(lia) Rx Ry) as e1. pose proof (rv_nd M M0 2 x y ltac:(lia) Rx Ry) as e2. fold s in a0,a1,a2,b0,b1,b2,e0,e1,e2.
     assert (Par: forall e, nd e (rv M x) (rv M y)<=2*(ns e (rv M x)^2+ns e (rv M y)^2)). { intro e. unfold nd. rewrite !nsq. destruct (dfr_s e (rv M x) (rv M y)) as [-> ->]. pose proof (pow2_ge_0 (s1 e (rv M x)+s1 e (rv M y))). pose proof (pow2_ge_0 (s2 e (rv M x)+s2 e (rv M y))). lra. }
     pose proof (Par 0%nat) as P0. pose proof (Par 1%nat) as P1. pose proof (Par 2%nat) as P2. rewrite a0,b0,e0 in P0. rewrite a1,b1,e1 in P1. rewrite a2,b2,e2 in P2.
     assert (Mu: forall u v w, u/s<=2*(v/s+w/s) -> u<=2*(v+w)). { intros u v w K. apply (Rmult_le_compat_r s) in K; [|lra]. replace (u/s*s) with u in K by (field; lra). replace (2*(v/s+w/s)*s) with (2*(v+w)) in K by (field; lra). exact K. } apply Mu in P0,P1,P2. assert (Np: forall p, 0<=IZR (Nn p)). { intros [u v]. unfold Nn. apply IZR_le. pose proof (Z.square_nonneg (u*u+v*v)). lia. } pose proof (Np (Ru 0 x)). pose proof (Np (Ru 1 x)). pose proof (Np (Ru 2 x)). pose proof (Np (Ru 0 y)). pose proof (Np (Ru 1 y)). pose proof (Np (Ru 2 y)). lra. }
   assert (t12: IZR t1/1000<IZR t2/1000) by (apply IZR_lt in Ht12; lra).
   pose proof (convexe (IZR KK/(6*s)/th+th*(IZR UU/(6*10^9*s))) (IZR H/10^6*(IZR QQ/(3*s))/th) ((IZR H/10^6)^2/th*(IZR II/(36*s))) (IZR t1/1000) (IZR t2/1000) (IZR C1/10^9) (IZR C2/10^9) t) as V.
   assert (V1: IZR KK/(6*s)/th+th*(IZR UU/(6*10^9*s))+t*(IZR H/10^6*(IZR QQ/(3*s))/th)+t^2*((IZR H/10^6)^2/th*(IZR II/(36*s)))<=cv (IZR t1/1000) (IZR t2/1000) (IZR C1/10^9) (IZR C2/10^9) t).
   { apply V; auto. apply Rmult_le_pos; auto. apply Rmult_le_pos. apply pow2_ge_0. left. now apply Rinv_0_lt_compat. eapply Rle_trans; [|exact B1]. right. field. lra. eapply Rle_trans; [|exact B2]. right. field. lra. }
   eapply Rle_trans. 2:{ apply Rplus_le_compat_r. exact V1. } assert (th*(dl*t3 ga+h)<=th*(t3 ga+1)*(dl+h)). { rewrite Rmult_assoc. apply Rmult_le_compat_l. lra. assert (0<=t3 ga*h) by (apply Rmult_le_pos; auto). lra. }
   replace (th*(IZR UU/(6*10^9*s)+dl*t3 ga+h)) with (th*(IZR UU/(6*10^9*s))+th*(dl*t3 ga+h)) by ring. replace ((t*(IZR H/10^6))^2/th*(IZR II/(36*s))) with (t^2*((IZR H/10^6)^2/th*(IZR II/(36*s)))) by (field; lra). replace (t*(IZR H/10^6)*(IZR QQ/(3*s))/th) with (t*(IZR H/10^6*(IZR QQ/(3*s))/th)) by (field; lra). lra. Qed.
(* tout un polygone *)
Lemma cv_add t1 t2 a b a' b' t : cv t1 t2 (a+a') (b+b') t = cv t1 t2 a b t+cv t1 t2 a' b' t. Proof. unfold cv,Rdiv. ring. Qed.
Theorem poly31_ok M t1 t2 : (t1<t2)%Z -> forall l v H C1 C2, l<>[] -> poly31 M t1 t2 v l = Some (H,C1,C2) -> exists Mc, 0<=Mc /\ forall dl h phi t, 0<=dl -> 0<=h -> IZR t1/1000<=t<=IZR t2/1000 ->
 atteintS 1 1 1 dl h (rotS phi (rv M v)) (rotS (phi+t*(IZR H/10^6)) (rv M (last l v))) (cv (IZR t1/1000) (IZR t2/1000) (IZR C1/10^9) (IZR C2/10^9) t+Mc*(dl+h)).
Proof. intro Ht12. induction l as [|w l IH]; intros v H C1 C2 N E. now destruct N. cbn [poly31] in E. destruct (pas31 M t1 t2 v w) as [[[h c1] c2]|] eqn:E1; [|discriminate]. destruct (poly31 M t1 t2 w l) as [[[h' c1'] c2']|] eqn:E2; [|discriminate]. assert (EH: H = (h+h')%Z) by congruence. assert (EC1: C1 = (c1+c1')%Z) by congruence. assert (EC2: C2 = (c2+c2')%Z) by congruence. subst H C1 C2. clear E.
 destruct (pas31_ok M t1 t2 v w h c1 c2 E1 Ht12) as [K1_ [k1 P1]]. destruct l as [|w' l].
 - cbn [poly31] in E2. assert (h' = 0%Z) by congruence. assert (c1' = 0%Z) by congruence. assert (c2' = 0%Z) by congruence. subst h' c1' c2'. rewrite !Z.add_0_r. exists K1_. split; auto.
 - destruct (IH w h' c1' c2' ltac:(discriminate) E2) as [K2 [k2 P2]]. exists (K1_+K2). split. lra. intros dl h_ phi t d0 h0 Ht. rewrite !plus_IZR. rewrite !Rdiv_plus_distr. rewrite cv_add.
   replace (last (w :: w' :: l) v) with (last (w' :: l) w). 2:{ cbn [last]. clear. revert w'. induction l as [|a l IH]; intro w'; auto. cbn [last]. apply IH. }
   replace (cv (IZR t1/1000) (IZR t2/1000) (IZR c1/10^9) (IZR c2/10^9) t+cv (IZR t1/1000) (IZR t2/1000) (IZR c1'/10^9) (IZR c2'/10^9) t+(K1_+K2)*(dl+h_)) with (cv (IZR t1/1000) (IZR t2/1000) (IZR c1/10^9) (IZR c2/10^9) t+K1_*(dl+h_)+(cv (IZR t1/1000) (IZR t2/1000) (IZR c1'/10^9) (IZR c2'/10^9) t+K2*(dl+h_))) by ring.
   apply (aS_tr 1 1 1 dl h_ _ (rotS (phi+t*(IZR h/10^6)) (rv M w))). now apply P1. replace (phi+t*(IZR h/10^6+IZR h'/10^6)) with (phi+t*(IZR h/10^6)+t*(IZR h'/10^6)) by ring. now apply P2. Qed.
