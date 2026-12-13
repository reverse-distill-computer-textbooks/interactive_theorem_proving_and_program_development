# Appendix

## Learning goals

- State a complete specification of sorting: the output is sorted *and* is a permutation of the input. Explain why neither half suffices alone.
- Define `sorted` as an inductive predicate and read its induction principle; use `Permutation` from the standard library, or a counting definition.
- Write `insert` and `isort` parameterized by a boolean comparison, and name the one law (totality) that the sortedness proof needs.
- Prove `insert_sorted`, `isort_sorted`, `insert_perm`, `isort_perm` with complete tactic scripts. Package them as a certified function of type `{l' | Permutation l l' /\ sorted l'}` and extract it to OCaml.

**Setting.** Original companion code in modern syntax (Rocq 9: `From Stdlib Require Import …`; Coq 8.x: `Require Import …`; the book's era used `omega` where `lia` appears here).

```coq
From Stdlib Require Import Arith Lia List Permutation.
Import ListNotations.
```

## Insertion sort as a compact certification exercise

Insertion sort recursively sorts the tail and inserts the head. Require two properties: the result is sorted and it is a permutation of the input. The sorted empty list satisfies the first but is not an acceptable result for arbitrary nonempty input. Parameterize the comparison and name the laws needed by the proof.

**Worked example.** Insert 3 into [1,3,5]. It passes 1 and can be put next to the existing 3, giving [1,3,3,5]. Stability is a separate property: in this right-to-left recursive sort, insert an earlier record before equal-key records of the recursively sorted tail to preserve original order. A statement only about numbers cannot distinguish equal-key records with different identities.

#### The specification

Sortedness is a predicate on lists with one constructor for each shape of list (empty, singleton, two or more elements). The comparison is a boolean function `leb`, kept abstract so that the development works for any element type.

```coq
Section InsertionSort.
  Variable A : Type.
  Variable leb : A -> A -> bool.
  Hypothesis leb_total : forall x y, leb x y = false -> leb y x = true.

  Inductive sorted : list A -> Prop :=
  | sorted_nil  : sorted []
  | sorted_one  : forall x, sorted [x]
  | sorted_cons : forall x y l,
      leb x y = true -> sorted (y :: l) -> sorted (x :: y :: l).
```

The induction principle Coq generates (inside the section):

```text
sorted_ind : ∀ P : list A → Prop,
  P [] →
  (∀ x, P [x]) →
  (∀ x y l, leb x y = true → sorted (y :: l) → P (y :: l) → P (x :: y :: l)) →
  ∀ l, sorted l → P l
```

This is *local* sortedness: only neighbours are compared. The standard library's `Sorting.Sorted` offers `LocallySorted` (the same idea), `Sorted` and `StronglySorted` (every element is related to all later ones); with a transitive order they are equivalent.

Permutation is the standard library's inductive relation:

```text
perm_nil   : Permutation [] []
perm_skip  : Permutation l l' → Permutation (x :: l) (x :: l')
perm_swap  : Permutation (y :: x :: l) (x :: y :: l)
perm_trans : Permutation l l' → Permutation l' l'' → Permutation l l''
```

with lemmas such as `Permutation_refl`, `Permutation_sym`, `Permutation_length` and `Permutation_in`. The full specification of a sorting function f is ∀ l, `Permutation l (f l) ∧ sorted (f l)`, or as a type, `∀ l, {l' | Permutation l l' ∧ sorted l'}`.

#### The program

```coq
  Fixpoint insert (x : A) (l : list A) : list A :=
    match l with
    | [] => [x]
    | y :: l' => if leb x y then x :: l else y :: insert x l'
    end.

  Fixpoint isort (l : list A) : list A :=
    match l with
    | [] => []
    | x :: l' => insert x (isort l')
    end.
```

Both functions are structurally recursive (on `l`), so no termination argument is needed. `insert x l` walks down `l` until it meets the first y with `leb x y = true` and puts x in front of it. `isort` sorts the tail first and then inserts the head.

Hand run on [3; 1; 2] with `Nat.leb`:

```text
isort [3;1;2] = insert 3 (isort [1;2])
isort [1;2]   = insert 1 (isort [2]) = insert 1 [2]        1 <=? 2 true      -> [1;2]
insert 3 [1;2]: 3 <=? 1 false -> 1 :: insert 3 [2]
                3 <=? 2 false -> 2 :: insert 3 []  = [3]                     -> [1;2;3]
comparisons: 1 + 2 = 3
```

Cost: on an already sorted input each `insert` makes one comparison (n − 1 in total). On a strictly decreasing input, inserting the k-th element from the right makes k − 1 comparisons, n(n − 1)/2 in total, so the worst case is quadratic. (Both counts were checked in Python for n ≤ 8.)

#### Proof that the result is sorted

```coq
  Lemma insert_sorted : forall x l, sorted l -> sorted (insert x l).
  Proof.
    intros x l H. induction H as [| y | y z l Hyz Hs IH].
    - (* l = [] *) simpl. apply sorted_one.
    - (* l = [y] *) simpl. destruct (leb x y) eqn:E; simpl.
      + apply sorted_cons; [exact E | apply sorted_one].                  (* [x; y] *)
      + apply sorted_cons; [apply leb_total; exact E | apply sorted_one]. (* [y; x] *)
    - (* l = y :: z :: l, IH : sorted (insert x (z :: l)) *)
      simpl. destruct (leb x y) eqn:E; simpl.
      + (* x :: y :: z :: l *)
        apply sorted_cons; [exact E | apply sorted_cons; assumption].
      + (* y :: insert x (z :: l); which element comes after y? *)
        simpl in IH. revert IH.
        destruct (leb x z) eqn:E2; intro IH; simpl in IH |- *.
        * (* y :: x :: z :: l *) apply sorted_cons; [apply leb_total; exact E | exact IH].
        * (* y :: z :: insert x l *) apply sorted_cons; [exact Hyz | exact IH].
  Qed.

  Lemma isort_sorted : forall l, sorted (isort l).
  Proof.
    induction l as [| x l IH]; simpl.
    - apply sorted_nil.
    - apply insert_sorted. exact IH.
  Qed.
```

How the proof works:

- **Induction on the derivation of `sorted l`**, not on `l`. Each case then knows the shape of `l` and, in the last case, already has `leb y z = true` and `sorted (z :: l)`.
- In the hard case x goes after y (`leb x y = false`). The new list is `y :: insert x (z :: l)`, and its second element is either x (if `leb x z = true`) or z. For x we need `leb y x = true`, which is exactly **totality** applied to `leb x y = false`. For z we already have `Hyz`. Transitivity is never used: local sortedness only compares neighbours.
- After `destruct … eqn:E` the goal still contains `if true then … else …`; `simpl` performs that reduction. `revert IH` before the second `destruct` makes sure the case split also rewrites the induction hypothesis.

#### Proof that the result is a permutation

```coq
  Lemma insert_perm : forall x l, Permutation (x :: l) (insert x l).
  Proof.
    intros x l. induction l as [| y l IH]; simpl.
    - apply Permutation_refl.                         (* [x] ~ [x] *)
    - destruct (leb x y); simpl.
      + apply Permutation_refl.                       (* x :: y :: l ~ x :: y :: l *)
      + apply perm_trans with (y :: x :: l).
        * apply perm_swap.                            (* x :: y :: l ~ y :: x :: l *)
        * apply perm_skip. exact IH.                  (* y :: x :: l ~ y :: insert x l *)
  Qed.

  Lemma isort_perm : forall l, Permutation l (isort l).
  Proof.
    induction l as [| x l IH]; simpl.
    - apply perm_nil.
    - apply perm_trans with (x :: isort l).
      + apply perm_skip. exact IH.                    (* x :: l ~ x :: isort l *)
      + apply insert_perm.                            (* x :: isort l ~ insert x (isort l) *)
  Qed.
```

No property of `leb` is used here: whatever the comparison does, `insert` only moves x past some elements, which is a permutation.

#### The certified function

```coq
  Theorem isort_correct : forall l, Permutation l (isort l) /\ sorted (isort l).
  Proof. intro l. split; [apply isort_perm | apply isort_sorted]. Qed.

  Definition sort_cert (l : list A) : {l' : list A | Permutation l l' /\ sorted l'} :=
    exist _ (isort l) (isort_correct l).
End InsertionSort.

Arguments sorted {A} _ _.
Arguments insert {A} _ _ _.
Arguments isort {A} _ _.
Arguments sort_cert {A} _ _ _.
```

After `End InsertionSort` each name is abstracted over the section variables it uses: `isort : forall A, (A -> A -> bool) -> list A -> list A`, but `sort_cert` (through `isort_sorted`) also takes the totality hypothesis: `sort_cert : forall A leb, (forall x y, leb x y = false -> leb y x = true) -> forall l, {l' | …}`. The `Arguments` lines make `A` implicit. Instance for natural numbers:

```coq
Lemma nat_leb_total : forall x y, Nat.leb x y = false -> Nat.leb y x = true.
Proof. intros x y H. apply Nat.leb_gt in H. apply Nat.leb_le. lia. Qed.

Compute isort Nat.leb [5; 2; 8; 2; 1].          (* = [1; 2; 2; 5; 8] *)
Compute insert Nat.leb 3 [1; 3; 5].             (* = [1; 3; 3; 5] *)

Definition sort_nat := sort_cert Nat.leb nat_leb_total.
Compute proj1_sig (sort_nat [3; 1; 2]).         (* = [1; 2; 3] *)
```

The `Compute` results were reproduced by a Python model of the same functions, which also checked, for all lists of length ≤ 5 over {0, 1, 2}, that `isort` agrees with a reference sort and that sorting a sorted list changes nothing.

#### A second notion of permutation: counting occurrences

For a type with decidable equality, "same multiset" can be stated by counting:

```coq
Fixpoint count (x : nat) (l : list nat) : nat :=
  match l with
  | [] => 0
  | y :: l' => if Nat.eqb x y then S (count x l') else count x l'
  end.

Lemma insert_count : forall x y l, count y (insert Nat.leb x l) = count y (x :: l).
Proof.
  intros x y l. induction l as [| z l IH].
  - reflexivity.
  - simpl. destruct (Nat.leb x z).
    + reflexivity.
    + simpl. rewrite IH. simpl.
      destruct (Nat.eqb y z); destruct (Nat.eqb y x); reflexivity.
Qed.

Lemma isort_count : forall x l, count x (isort Nat.leb l) = count x l.
Proof.
  intros x l. induction l as [| y l IH].
  - reflexivity.
  - simpl. rewrite insert_count. simpl. rewrite IH. reflexivity.
Qed.
```

In the second case of `insert_count`, after `rewrite IH` both sides are nested `if`s on `Nat.eqb y z` and `Nat.eqb y x` in different orders. Destructing both booleans gives four cases, each closed by computation. The two notions agree: the standard library proves `Permutation_count_occ`, stating that `Permutation l l'` holds iff every element has the same `count_occ` in both lists. The 2004 book worked with a multiset-style definition of this kind; the inductive `Permutation` is the more common choice today.

#### Extraction

```coq
Require Extraction.
Extraction Language OCaml.
Recursive Extraction sort_nat.
```

The output is roughly:

```ocaml
type nat = O | S of nat
type 'a list = Nil | Cons of 'a * 'a list
(* … Nat.leb … *)
let rec insert leb x = function
  | Nil -> Cons (x, Nil)
  | Cons (y, l') ->
      (match leb x y with
       | True -> Cons (x, Cons (y, l'))
       | False -> Cons (y, insert leb x l'))
let rec isort leb = function
  | Nil -> Nil
  | Cons (x, l') -> insert leb x (isort leb l')
let sort_cert leb = isort leb
let sort_nat = sort_cert Nat.leb
```

Everything in `Prop` disappears: the hypothesis `leb_total`, the proofs of `Permutation` and `sorted`, and the second component of the `sig` (so `{l' | P l'}` extracts to plain `list`). Exactly the algorithm remains, and the theorems hold of it. By default Coq's own `bool`, `list` and `nat` are extracted as new OCaml types (as above). `Require Import ExtrOcamlBasic.` maps `bool`, `list`, `option`, … to OCaml's built-ins, and `ExtrOcamlNatInt` maps `nat` to `int`, which is efficient but no longer checked by the proofs, since `int` overflows. `Extraction Language Haskell.` produces Haskell instead.

#### Stability

Run the sort on records ordered by key only: `leb r1 r2 = Nat.leb (key r1) (key r2)`. Because `insert` stops at the first y with `key x ≤ key y`, an inserted record goes *before* equal-key records of the already-sorted tail, and those come later in the input. So equal keys keep their input order: [(1,a); (0,b); (1,c)] sorts to [(0,b); (1,a); (1,c)]. With a strict test (`key x < key y`) the result would be [(0,b); (1,c); (1,a)]: still sorted and a permutation, but not stable. The specification proved above does not mention stability. Stating it needs a predicate about the relative order of equal-key elements, for example that filtering by any fixed key gives the same list before and after sorting.

### Exam check

**Question.** Why does checking length preservation not replace proving permutation?

**Answer.** A length-preserving implementation can replace one value with another. A permutation proof preserves contents and multiplicities, not just aggregate length.

## Common mistakes / exam traps

- **Half a specification.** `fun _ => []` satisfies "the output is sorted"; `fun l => l` satisfies "the output is a permutation". Only the conjunction pins down sorting (up to the order of equal elements).
- **Length or set instead of multiset.** Equal lengths allow replacing values; equal sets (`In x l <-> In x l'`) allow losing or duplicating copies (`[2;2;1]` vs `[1;2]`). Permutation, or equal counts for every x, is required.
- **Inducting on the list in `insert_sorted`.** Induct on the derivation of `sorted l`, so that the neighbour fact `leb y z = true` and `sorted (z :: l)` are available.
- **Assuming transitivity is needed.** Local sortedness uses totality only; transitivity is needed to relate *non-adjacent* elements (for `StronglySorted`, or for lemmas like "the head is ≤ every element").
- **Forgetting that `destruct` does not reduce.** After `destruct (leb x y)`, the goal shows `if true then … else …`; use `simpl` before tactics that match on list shapes.
- **Thinking extraction checks anything.** Extraction erases proofs; correctness comes from the theorems about the Coq function. Mapping `nat` to machine integers afterwards changes the semantics.

## Cheat sheet

```text
sorted_nil : sorted []     sorted_one : sorted [x]
sorted_cons : leb x y = true → sorted (y :: l) → sorted (x :: y :: l)
insert x [] = [x]          insert x (y :: l) = if leb x y then x :: y :: l else y :: insert x l
isort [] = []              isort (x :: l) = insert x (isort l)
insert_sorted (needs totality: leb x y = false → leb y x = true)    isort_sorted
insert_perm : Permutation (x :: l) (insert x l)                     isort_perm : Permutation l (isort l)
sort_cert l : {l' | Permutation l l' ∧ sorted l'} := exist _ (isort l) (isort_correct l)
Permutation: perm_nil, perm_skip, perm_swap, perm_trans, Permutation_refl/sym/length/in
Comparisons: n − 1 (sorted input) … n(n − 1)/2 (reversed input)
```

| Tactic / command | Role here |
|---|---|
| `induction H as [| y | y z l Hyz Hs IH]` | induction on a `sorted` derivation |
| `destruct (leb x y) eqn:E; simpl` | split on a test, remember it, reduce the `if` |
| `revert IH; destruct …; intro IH` | let the case split rewrite the hypothesis too |
| `apply perm_trans with (l')` | chain permutations through a chosen middle list |
| `exist _ v p` | build an element of a `sig` type |
| `Recursive Extraction f` | print `f` and everything it depends on |

## Practice problems with solutions

**1. Tracing.** Compute `isort Nat.leb [4; 1; 3; 1]` step by step and count the comparisons.

**Solution.** From the right: `isort [1] = [1]`. `insert 3 [1]`: 3 ≤ 1 false, then end of list, giving [1; 3] (1 comparison). `insert 1 [1; 3]`: 1 ≤ 1 true, giving [1; 1; 3] (1 comparison; the new 1 goes before the old 1). `insert 4 [1; 1; 3]`: 4 ≤ 1, 4 ≤ 1, 4 ≤ 3 all false, giving [1; 1; 3; 4] (3 comparisons). Total 5 comparisons, result [1; 1; 3; 4].

**2. Length.** Prove `forall x l, length (insert Nat.leb x l) = S (length l)` directly, then give a one-line proof from `insert_perm`.

**Solution.**
```coq
Lemma insert_length : forall x l, length (insert Nat.leb x l) = S (length l).
Proof.
  intros x l. induction l as [| y l IH]; simpl.
  - reflexivity.
  - destruct (Nat.leb x y); simpl.
    + reflexivity.                       (* S (S (length l)) on both sides *)
    + rewrite IH. reflexivity.           (* S (length (insert x l)) = S (S (length l)) *)
Qed.

Lemma insert_length' : forall x l, length (insert Nat.leb x l) = S (length l).
Proof. intros x l. symmetry. exact (Permutation_length (@insert_perm nat Nat.leb x l)). Qed.
```
`Permutation_length` turns `Permutation (x :: l) (insert …)` into `length (x :: l) = length (insert …)`, and `length (x :: l)` is `S (length l)` by computation.

**3. Tail of a sorted list.** Prove `forall (A : Type) (leb : A -> A -> bool) x l, sorted leb (x :: l) -> sorted leb l`.

**Solution.**
```coq
Lemma sorted_tail : forall (A : Type) (leb : A -> A -> bool) x l,
  sorted leb (x :: l) -> sorted leb l.
Proof.
  intros A leb x l H. inversion H; subst.
  - apply sorted_nil.          (* case sorted_one: l = [] *)
  - assumption.                (* case sorted_cons: the premise sorted (y :: l') *)
Qed.
```
`inversion` keeps the constructors whose conclusion can match `x :: l` (`sorted_one` and `sorted_cons`, in that order) and adds their premises and the equations on `l`.

**4. Sorting a sorted list.** Prove that `insert leb x l = x :: l` when `sorted leb (x :: l)`, and deduce `sorted leb l -> isort leb l = l`. Conclude that `isort` is idempotent for a total `leb`.

**Solution.**
```coq
Lemma insert_head : forall (A : Type) (leb : A -> A -> bool) x l,
  sorted leb (x :: l) -> insert leb x l = x :: l.
Proof.
  intros A leb x l H. destruct l as [| y l'].
  - reflexivity.
  - inversion H; subst. simpl.          (* context contains leb x y = true *)
    destruct (leb x y) eqn:E; [reflexivity | congruence].
Qed.

Lemma isort_sorted_id : forall (A : Type) (leb : A -> A -> bool) l,
  sorted leb l -> isort leb l = l.
Proof.
  intros A leb l. induction l as [| x l IH]; intro H.
  - reflexivity.
  - simpl. rewrite IH.                 (* side goal: sorted leb l *)
    + apply insert_head. exact H.
    + exact (sorted_tail A leb x l H).
Qed.

Lemma isort_idem : forall (A : Type) (leb : A -> A -> bool),
  (forall x y, leb x y = false -> leb y x = true) ->
  forall l, isort leb (isort leb l) = isort leb l.
Proof.
  intros A leb Htot l. apply isort_sorted_id. apply isort_sorted. exact Htot.
Qed.
```
In `insert_head`, the false branch is contradictory: `E : leb x y = false` against the fact from `inversion`. The true branch reduces to `x :: y :: l' = x :: y :: l'`. `rewrite IH` with a conditional equation leaves its premise as a second goal.

**5. Incorrect sorts.** Show that `fun (l : list nat) => @nil nat` violates the permutation half, and that the identity violates the sortedness half.

**Solution.** For the first, `[1]` is not a permutation of `[]`:
```coq
Example nil_not_perm : ~ Permutation [1] (@nil nat).
Proof. intro H. apply Permutation_length in H. simpl in H. discriminate H. Qed.
```
For the second, `[2; 1]` is not sorted for `Nat.leb`:
```coq
Example not_sorted_21 : ~ sorted Nat.leb [2; 1].
Proof.
  intro H. inversion H; subst.
  match goal with E : Nat.leb 2 1 = true |- _ => simpl in E; discriminate E end.
Qed.
```
`inversion` keeps only `sorted_cons`, whose premise `Nat.leb 2 1 = true` computes to `false = true`, which `discriminate` refutes (the `match goal` finds that premise whatever name `inversion` gave it).

**6. Which laws?** Run `isort` with the comparison `fun _ _ => false` on [1; 2; 3]. Which of `isort_perm` and `isort_sorted` still applies, and why?

**Solution.** Every test fails, so `insert x l` puts x at the end of l, and `isort` reverses the list: [3; 2; 1]. `isort_perm` still holds, since it uses no property of `leb`. `isort_sorted` does not apply, because `fun _ _ => false` is not total (`leb x y = false` does not give `leb y x = true`). Indeed [3; 2; 1] is not sorted for this relation, as `sorted_cons` needs `leb 3 2 = true`.

**7. Stability.** With records (key, name) compared by key, sort [(2,p); (1,q); (2,r)] with `key x ≤ key y` and with `key x < key y`.

**Solution.** With ≤: `isort [(2,r)] = [(2,r)]`; `insert (1,q)` gives [(1,q); (2,r)]; `insert (2,p)`: 2 ≤ 1 false, 2 ≤ 2 true, so (2,p) goes before (2,r): [(1,q); (2,p); (2,r)], in input order (stable). With <: `insert (2,p)` passes (1,q) and also (2,r), since 2 < 2 is false: [(1,q); (2,r); (2,p)]. This is sorted and a permutation, but (2,p) and (2,r) have swapped (unstable).

**8. Extraction.** What does `sort_cert` extract to, and what happens to its argument `leb_total`? Would the extracted code change if `isort_sorted` were closed with `Defined` instead of `Qed`?

**Solution.** It extracts to `let sort_cert leb = isort leb` (up to eta): the `sig` becomes its first component, and `leb_total` (a proof, in `Prop`) is erased together with the proofs of `Permutation` and `sorted`. `Qed` versus `Defined` makes no difference to extraction, since erased terms are never run. The choice matters only for evaluating proofs inside Coq.
