(* Les trois nombres N, rho, iota d'un spineur le determinent a une rotation pres. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Relie31 Coupe31 Deck31 RotS31 Seg31 Tour31 Iso31. Open Scope R_scope.
Definition Nw (z:vec) := wa z^2+wb z^2-wc z^2-wd z^2. Definition rh (z:vec) := 2*(wa z*wc z+wb z*wd z). Definition io (z:vec) := 2*(wa z*wd z-wb z*wc z).
Lemma nio z : Nw z^2+rh z^2+io z^2 = xi z z^2. Proof. unfold Nw,rh,io,xi. ring. Qed.
Lemma angle_ex c s : c^2+s^2 = 1 -> exists t, cos t = c /\ sin t = s.
Proof. intro H. assert (Hc: -1<=c<=1) by (split; pose proof (pow2_ge_0 s); [apply Rnot_lt_le; intro N; assert (1<(-c)*(-c)) by (replace 1 with (1*1) by ring; apply Rmult_le_0_lt_compat; lra); lra|apply Rnot_lt_le; intro N; assert (1*1<c*c) by (apply Rmult_le_0_lt_compat; lra); lra]).
 assert (E: sin (acos c) = sqrt (1-c^2)). { rewrite sin_acos by exact Hc. f_equal. unfold Rsqr. ring. } replace (1-c^2) with (s^2) in E by lra.
 destruct (Rle_dec 0 s) as [P|P].
 - exists (acos c). split. now apply cos_acos. rewrite E. now apply sqrt_pow2.
 - exists (-acos c). split. rewrite cos_neg. now apply cos_acos. rewrite sin_neg,E. replace (s^2) with ((-s)^2) by ring. rewrite sqrt_pow2 by lra. ring. Qed.
Theorem hopf x y : relS x -> relS y -> Nw x = Nw y -> rh x = rh y -> io x = io y -> exists phi, exS x (rotS phi y).
Proof. intros Rx Ry H1 H2 H3. destruct (xi_n x Rx) as [px _]. destruct (xi_n y Ry) as [py _].
 assert (E: xi x x = xi y y). { assert (S: xi x x^2 = xi y y^2) by (rewrite <- !nio,H1,H2,H3; reflexivity). apply Rsqr_inj; try lra. unfold Rsqr. lra. }
 set (n := xi y y) in *. set (h := xi y x). set (k := wa y*wb x-wb y*wa x+wc y*wd x-wd y*wc x).
 assert (N1: wa x^2+wb x^2 = wa y^2+wb y^2). { unfold Nw,n,xi in *. lra. } assert (N2: wc x^2+wd x^2 = wc y^2+wd y^2). { unfold Nw,n,xi in *. lra. }
 assert (R1: wa x*wc x+wb x*wd x = wa y*wc y+wb y*wd y) by (unfold rh in H2; lra). assert (R2: wa x*wd x-wb x*wc x = wa y*wd y-wb y*wc y) by (unfold io in H3; lra).
 assert (Ea: n*wa x = h*wa y-k*wb y). { unfold n,h,k,xi. replace ((wa y*wa y+wb y*wb y+wc y*wc y+wd y*wd y)*wa x) with (wa x*(wa y^2+wb y^2)+wa x*(wc y^2+wd y^2)) by ring. replace ((wa y*wa x+wb y*wb x+wc y*wc x+wd y*wd x)*wa y-(wa y*wb x-wb y*wa x+wc y*wd x-wd y*wc x)*wb y) with (wa x*(wa y^2+wb y^2)+(wc x*(wa y*wc y+wb y*wd y)+wd x*(wa y*wd y-wb y*wc y))) by ring. rewrite <- N2,<- R1,<- R2. ring. }
 assert (Eb: n*wb x = k*wa y+h*wb y). { unfold n,h,k,xi. replace ((wa y*wa y+wb y*wb y+wc y*wc y+wd y*wd y)*wb x) with (wb x*(wa y^2+wb y^2)+wb x*(wc y^2+wd y^2)) by ring. replace ((wa y*wb x-wb y*wa x+wc y*wd x-wd y*wc x)*wa y+(wa y*wa x+wb y*wb x+wc y*wc x+wd y*wd x)*wb y) with (wb x*(wa y^2+wb y^2)+(wd x*(wa y*wc y+wb y*wd y)-wc x*(wa y*wd y-wb y*wc y))) by ring. rewrite <- N2,<- R1,<- R2. ring. }
 assert (Ec: n*wc x = h*wc y-k*wd y). { unfold n,h,k,xi. replace ((wa y*wa y+wb y*wb y+wc y*wc y+wd y*wd y)*wc x) with (wc x*(wc y^2+wd y^2)+wc x*(wa y^2+wb y^2)) by ring. replace ((wa y*wa x+wb y*wb x+wc y*wc x+wd y*wd x)*wc y-(wa y*wb x-wb y*wa x+wc y*wd x-wd y*wc x)*wd y) with (wc x*(wc y^2+wd y^2)+(wa x*(wa y*wc y+wb y*wd y)-wb x*(wa y*wd y-wb y*wc y))) by ring. rewrite <- N1,<- R1,<- R2. ring. }
 assert (Ed: n*wd x = k*wc y+h*wd y). { unfold n,h,k,xi. replace ((wa y*wa y+wb y*wb y+wc y*wc y+wd y*wd y)*wd x) with (wd x*(wc y^2+wd y^2)+wd x*(wa y^2+wb y^2)) by ring. replace ((wa y*wb x-wb y*wa x+wc y*wd x-wd y*wc x)*wc y+(wa y*wa x+wb y*wb x+wc y*wc x+wd y*wd x)*wd y) with (wd x*(wc y^2+wd y^2)+(wb x*(wa y*wc y+wb y*wd y)+wa x*(wa y*wd y-wb y*wc y))) by ring. rewrite <- N1,<- R1,<- R2. ring. }
 assert (Q: h^2+k^2 = n^2). { assert (Z: n^2*xi x x = (h^2+k^2)*n). { unfold xi. replace (n^2*(wa x*wa x+wb x*wb x+wc x*wc x+wd x*wd x)) with ((n*wa x)^2+(n*wb x)^2+(n*wc x)^2+(n*wd x)^2) by ring. rewrite Ea,Eb,Ec,Ed. unfold n at 1. unfold xi. ring. } rewrite E in Z. apply (Rmult_eq_reg_r n); lra. }
 destruct (angle_ex (h/n) (k/n)) as [t [ct st]]. replace ((h/n)^2+(k/n)^2) with ((h^2+k^2)/n^2) by (field; lra). rewrite Q. field. lra.
 exists (4*t). apply relS_w; auto. now apply rotS_relS. unfold exw. destruct (rotS_w (4*t) y) as [-> [-> [-> ->]]]. replace (4*t/4) with t by field. rewrite ct,st.
 repeat split; apply (Rmult_eq_reg_l n); try lra; [rewrite Ea|rewrite Eb|rewrite Ec|rewrite Ed]; field; lra. Qed.
Lemma cyc_nio z : Nw (cyc z) = io z /\ rh (cyc z) = -Nw z /\ io (cyc z) = -rh z. Proof. unfold Nw,rh,io. destruct (cyc_w z) as [-> [-> [-> ->]]]. repeat split; field. Qed.
Lemma echS_nio c z : 0<=c -> Nw (echS c z) = sqrt c*Nw z /\ rh (echS c z) = sqrt c*rh z /\ io (echS c z) = sqrt c*io z.
Proof. intro Hc. unfold Nw,rh,io. destruct (echS_w c z) as [-> [-> [-> ->]]]. pose proof (rr2 c) as q. set (r := sqrt (sqrt c)) in *. rewrite <- q. repeat split; ring. Qed.
Lemma rotS_nio t z : Nw (rotS t z) = Nw z /\ rh (rotS t z) = rh z /\ io (rotS t z) = io z.
Proof. unfold Nw,rh,io. destruct (rotS_w t z) as [-> [-> [-> ->]]]. pose proof (cs1 (t/4)) as H. set (c := cos (t/4)) in *. set (s := sin (t/4)) in *. repeat split.
 - replace (wa z^2+wb z^2-wc z^2-wd z^2) with ((c*c+s*s)*(wa z^2+wb z^2-wc z^2-wd z^2)) by (rewrite H; ring). ring.
 - replace (2*(wa z*wc z+wb z*wd z)) with ((c*c+s*s)*(2*(wa z*wc z+wb z*wd z))) by (rewrite H; ring). ring.
 - replace (2*(wa z*wd z-wb z*wc z)) with ((c*c+s*s)*(2*(wa z*wd z-wb z*wc z))) by (rewrite H; ring). ring. Qed.
