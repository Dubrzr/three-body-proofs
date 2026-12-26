(* D'un mouvement de Newton aux douze variables normalisees : unite de longueur r, axe (c0,s0), ecarts transverses divises par q. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Bloc4 Lien2 Lien4 Trois Nouv Aire Mono Libre ProgH Huit3. Import ListNotations. Open Scope R_scope.
(* le champ du programme p_h, en clair *)
Definition Fh (x:vec) (i:nat) : R := let a := x 0%nat in let b := x 1%nat in let c := x 2%nat in let d := x 3%nat in let u2 := x 4%nat in let w2 := x 5%nat in let u3 := x 6%nat in let w3 := x 7%nat in let e1 := x 8%nat in let e2 := x 9%nat in let e3 := x 10%nat in let la := x 11%nat in
 match i with 0 => (u3-u2)%R | 1 => (w3-w2)%R | 2 => (-(u2+2*u3))%R | 3 => (-(w2+2*w3))%R | 4 => (a*e1^3+(a+c)*e3^3)%R | 5 => (b*e1^3+(b+d)*e3^3)%R | 6 => (c*e2^3-a*e1^3)%R | 7 => (d*e2^3-b*e1^3)%R
 | 8 => (-(e1^3*(a*(u3-u2)+la*(b*(w3-w2)))))%R | 9 => (e2^3*(c*(u2+2*u3)+la*(d*(w2+2*w3))))%R | 10 => (e3^3*((a+c)*(2*u2+u3)+la*((b+d)*(2*w2+w3))))%R | _ => (0)%R end%nat.
Lemma champ_h (e:env R) i s : (i<12)%nat -> champ p_h (oo o_h) e i s = Fh (fun k => e k s) i.
Proof. intro H. cas i 12%nat; try lia; lazy -[Rplus Rminus Rmult Ropp IZR]; ring. Qed.
Section Z.
Variables (y:R->vec)(A B r sr c0 s0 q:R).
Hypotheses (Dy_:forall t, A<t<B -> forall i, (i<11)%nat -> is_derive (fun t => y t i) t (Gn 1 (y t) i)).
Hypotheses (srp:0<sr)(sr2:sr*sr = r)(CS:c0*c0+s0*s0 = 1)(q0:q<>0).
Definition rr := r*sr.
Definition zz (t:R) (i:nat) : R := let v := y (rr*t) in match i with
 | 0 => ((c0*v 0%nat+s0*v 1%nat)/r)%R | 1 => ((-s0*v 0%nat+c0*v 1%nat)/(r*q))%R | 2 => ((c0*v 2%nat+s0*v 3%nat)/r)%R | 3 => ((-s0*v 2%nat+c0*v 3%nat)/(r*q))%R
 | 4 => (sr*(c0*v 4%nat+s0*v 5%nat))%R | 5 => (sr*(-s0*v 4%nat+c0*v 5%nat)/q)%R | 6 => (sr*(c0*v 6%nat+s0*v 7%nat))%R | 7 => (sr*(-s0*v 6%nat+c0*v 7%nat)/q)%R
 | 8 => (r*v 8%nat)%R | 9 => (r*v 9%nat)%R | 10 => (r*v 10%nat)%R | _ => (q*q)%R end%nat.
Lemma rp : 0<r. Proof. rewrite <- sr2. apply Rmult_lt_0_compat; exact srp. Qed.
Lemma rrp : 0<rr. Proof. unfold rr. apply Rmult_lt_0_compat. exact rp. exact srp. Qed.
Lemma dcomp i t : A<rr*t<B -> (i<11)%nat -> is_derive (fun t => y (rr*t) i) t (rr*Gn 1 (y (rr*t)) i).
Proof. intros Ht Hi. evar_last. apply (is_derive_comp (fun u => y u i) (fun t => rr*t)). now apply Dy_. apply (is_derive_scal (fun t => t) t rr 1). apply (is_derive_id (K:=R_AbsRing)). change (scal (rr*1) (Gn 1 (y (rr*t)) i) = rr*Gn 1 (y (rr*t)) i). change (rr*1*Gn 1 (y (rr*t)) i = rr*Gn 1 (y (rr*t)) i). ring. Qed.
Theorem zz_sol : solh zz (A/rr) (B/rr).
Proof. intros t Ht i s Hi. pose proof rrp as Rp. pose proof rp as r0. assert (Ht': A<rr*t<B). { split; apply (Rmult_lt_reg_l (/rr)); try (now apply Rinv_0_lt_compat). replace (/rr*(rr*t)) with t by (field; lra). unfold Rdiv in Ht. lra. replace (/rr*(rr*t)) with t by (field; lra). unfold Rdiv in Ht. lra. }
 rewrite champ_h by auto. pose proof (fun i Hi => dcomp i t Ht' Hi) as D.
 pose proof (D 0%nat ltac:(lia)) as D0; pose proof (D 1%nat ltac:(lia)) as D1; pose proof (D 2%nat ltac:(lia)) as D2; pose proof (D 3%nat ltac:(lia)) as D3; pose proof (D 4%nat ltac:(lia)) as D4; pose proof (D 5%nat ltac:(lia)) as D5; pose proof (D 6%nat ltac:(lia)) as D6; pose proof (D 7%nat ltac:(lia)) as D7; pose proof (D 8%nat ltac:(lia)) as D8; pose proof (D 9%nat ltac:(lia)) as D9; pose proof (D 10%nat ltac:(lia)) as D10. clear D. cbn [Gn Nat.add] in *.
 assert (H1: s0*s0 = 1-c0*c0) by lra.
 assert (PT: forall a b k f g l m, is_derive f t l -> is_derive g t m -> is_derive (fun t => (a*f t+b*g t)*k) t ((a*l+b*m)*k)). { intros a b k f g l m Hf Hg. eapply dval. apply (dmul (fun t => a*f t+b*g t) (fun _ => k) t (a*l+b*m) 0). apply dadd; apply dsca; assumption. apply dcst. ring. }
 cas i 12%nat; try lia; cbn [zz Fh].
 - eapply dval. exact (PT c0 s0 (/r) _ _ _ _ D0 D1). unfold rr. rewrite <- sr2. field. lra.
 - eapply dval. exact (PT (-s0) c0 (/(r*q)) _ _ _ _ D0 D1). unfold rr. rewrite <- sr2. field. lra.
 - eapply dval. exact (PT c0 s0 (/r) _ _ _ _ D2 D3). unfold rr. rewrite <- sr2. field. lra.
 - eapply dval. exact (PT (-s0) c0 (/(r*q)) _ _ _ _ D2 D3). unfold rr. rewrite <- sr2. field. lra.
 - apply (is_derive_ext (fun t => (c0*y (rr*t) 4%nat+s0*y (rr*t) 5%nat)*sr)). intro; cbv zeta beta; match goal with |- ?a = ?b => change (a = b) end; ring. eapply dval. exact (PT c0 s0 sr _ _ _ _ D4 D5). unfold rr. rewrite <- sr2. field. lra.
 - apply (is_derive_ext (fun t => (-s0*y (rr*t) 4%nat+c0*y (rr*t) 5%nat)*(sr/q))). intro; cbv zeta beta; match goal with |- ?a = ?b => change (a = b) end; field; auto. eapply dval. exact (PT (-s0) c0 (sr/q) _ _ _ _ D4 D5). unfold rr. rewrite <- sr2. field. lra.
 - apply (is_derive_ext (fun t => (c0*y (rr*t) 6%nat+s0*y (rr*t) 7%nat)*sr)). intro; cbv zeta beta; match goal with |- ?a = ?b => change (a = b) end; ring. eapply dval. exact (PT c0 s0 sr _ _ _ _ D6 D7). unfold rr. rewrite <- sr2. field. lra.
 - apply (is_derive_ext (fun t => (-s0*y (rr*t) 6%nat+c0*y (rr*t) 7%nat)*(sr/q))). intro; cbv zeta beta; match goal with |- ?a = ?b => change (a = b) end; field; auto. eapply dval. exact (PT (-s0) c0 (sr/q) _ _ _ _ D6 D7). unfold rr. rewrite <- sr2. field. lra.
 - eapply dval. apply dsca. exact D8. unfold rr. rewrite <- sr2. field_simplify_eq; [|repeat split; lra]. ring [H1].
 - eapply dval. apply dsca. exact D9. unfold rr. rewrite <- sr2. field_simplify_eq; [|repeat split; lra]. ring [H1].
 - eapply dval. apply dsca. exact D10. unfold rr. rewrite <- sr2. field_simplify_eq; [|repeat split; lra]. ring [H1].
 - eapply dval. apply dcst. ring. Qed.
End Z.
