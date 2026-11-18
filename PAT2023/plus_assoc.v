Lemma plus_assoc: forall n m p : nat,
    (plus (plus n m) p) = (plus n (plus m p)).
Proof.
  induction n.
  intros;simpl; reflexivity.
  intros; simpl.
  rewrite IHn.
  reflexivity.
Qed.
