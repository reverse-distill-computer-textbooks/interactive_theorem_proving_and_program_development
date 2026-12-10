From Stdlib Require Import List Arith.PeanoNat.
Import ListNotations.

Section StableSelection.
  Context {A : Type}.
  Variable keep : A -> bool.

  Fixpoint select (xs : list A) : list A :=
    match xs with
    | [] => []
    | x :: rest => if keep x then x :: select rest else select rest
    end.

  Theorem select_append (xs ys : list A) :
    select (xs ++ ys) = select xs ++ select ys.
  Proof.
    induction xs as [| x rest IH].
    - reflexivity.
    - simpl. destruct (keep x); simpl; rewrite IH; reflexivity.
  Qed.

  Theorem select_idempotent (xs : list A) :
    select (select xs) = select xs.
  Proof.
    induction xs as [| x rest IH].
    - reflexivity.
    - simpl. destruct (keep x) eqn:H.
      + simpl. rewrite H, IH. reflexivity.
      + exact IH.
  Qed.
End StableSelection.

Definition accept (n : nat) : bool := Nat.leb 5 n.
Example bounded_demo : select accept [2; 7; 5; 2; 9; 5] = [7; 5; 9; 5].
Proof. reflexivity. Qed.

Print Assumptions select_append.
Print Assumptions select_idempotent.
