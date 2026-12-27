(* Continuite des sommes, des produits, des inverses et des racines de fonctions continues. *)
From Coq Require Import Reals Lra. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Lemma cinv (U:UniformSpace) (f:U->R) x : continuous f x -> f x<>0 -> continuous (fun y => /f y) x.
Proof. intros C N. apply (continuous_comp f Rinv x C). apply (ex_derive_continuous (V:=R_NormedModule)). auto_derive; auto. Qed.
Lemma csq (U:UniformSpace) (f:U->R) x : continuous f x -> continuous (fun y => sqrt (f y)) x. Proof. intro C. apply (continuous_comp f sqrt x C). apply continuous_sqrt. Qed.
Lemma cpl (U:UniformSpace) (f g:U->R) x : continuous f x -> continuous g x -> continuous (fun y => f y+g y) x. Proof. apply (continuous_plus (V:=R_NormedModule)). Qed.
Lemma cmu (U:UniformSpace) (f g:U->R) x : continuous f x -> continuous g x -> continuous (fun y => f y*g y) x. Proof. apply (continuous_mult (K:=R_AbsRing)). Qed.
Lemma cmo (U:UniformSpace) (f g:U->R) x : continuous f x -> continuous g x -> continuous (fun y => f y-g y) x. Proof. apply (continuous_minus (V:=R_NormedModule)). Qed.
Lemma cco (U:UniformSpace) c (x:U) : continuous (fun _ => c:R) x. Proof. apply continuous_const. Qed.
