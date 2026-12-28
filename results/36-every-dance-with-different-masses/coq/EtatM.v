(* Etats donnes en clair (listes de couples centre, rayon) *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Num SuiteM CodeM.
Import ListNotations. Local Open Scope bigZ_scope.
Section E.
Variable Sc : BigZ.t.
Definition ix p c := ((match p with A3 => 0 | A2 => 5 | A1 => 10 end)+(match c with CX => 0 | CY => 1 | CU => 2 | CV => 3 | CG => 4 end))%nat.
Definition lit (l:list (BigZ.t*BigZ.t)) : eb := tab (fun p c => let (m,e) := nth (ix p c) l (0,0) in mk Sc m e).
End E.
Definition egal (x:eb) (l:list (BigZ.t*BigZ.t)) := let t p c := let (m,e) := nth (ix p c) l (0,0) in BigZ.eqb (bm (x p c)) m && BigZ.eqb (be (x p c)) e in
 let u p := t p CX && t p CY && t p CU && t p CV && t p CG in u A3 && u A2 && u A1.
