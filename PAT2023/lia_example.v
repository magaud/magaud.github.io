Require Import ZArith Lia.
Open Scope Z_scope.

Lemma nightmare :
  forall x y : Z, 27 <= 11 * x + 13*y  <= 45 -> ~(-10 <= 7*x-9*y<=4).
Proof.
  intros; lia.
Qed.

