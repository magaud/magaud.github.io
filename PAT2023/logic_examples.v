Lemma or_comm: forall A B:Prop, A \/ B -> B \/ A.
Proof.
  intros A B H; destruct H.
  right; assumption.
  left; assumption.
Qed.
