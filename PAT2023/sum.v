Require Export Arith.
Require Export ArithRing.

Fixpoint sum (f:nat -> nat) (n:nat) : nat :=
match n with
| O => f O
| S p => f n + sum f p
end.

Lemma sum_integers : forall n, n*(n+1)=2*sum (fun i => i) n.
Proof.
induction n.
simpl; trivial.
replace (sum (fun i:nat => i) (S n)) with ((S n) + sum (fun i => i) n) by (solve [auto]).
rewrite (Nat.mul_add_distr_l 2).
rewrite <- IHn.
ring.
Qed.

Lemma carres : forall n, n*(n+1)*(2*n+1)=6*sum (fun i => i*i) n.
Proof.
induction n.
simpl; trivial.
replace (sum (fun i:nat => i*i) (S n)) with ((S n)* (S n) + sum (fun i => i*i) n) by (solve [auto]).
rewrite (Nat.mul_add_distr_l 6).
rewrite <- IHn.
ring.
Qed.
