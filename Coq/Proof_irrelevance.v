Section proof_irr.

Hypothesis iff_implies_eqT : forall A B:Prop,(A<->B) -> (A=B).

Lemma proof_irrelevance : forall A:Prop, forall p q:A, p=q.
intros A p.
cut (True<->A).
2:split; trivial.
intros Hcut.
generalize p; clear p.
rewrite <- (iff_implies_eqT True A Hcut).
intros p q; case p; case q; trivial.
Qed.

End proof_irr.