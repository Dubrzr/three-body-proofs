(* Five stars : the search, done by Coq. *)
From Coq Require Import ZArith Arith.
Require Import Lp Heur Low Prog Sums Sound Sym.
Theorem five : target 5.
Proof. apply (search_target 5 300); [repeat constructor|]. vm_cast_no_check (eq_refl true). Qed.
