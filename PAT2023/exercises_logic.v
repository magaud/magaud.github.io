Lemma l0: forall A B C:Prop,((A->B)/\(B->C))->(A->C).
Proof.
Admitted.

Lemma l1 : forall A B:Prop,A\/B->B\/A.
Proof.
Admitted.

Lemma l2: forall A B C:Prop,((A/\B)->C)->A->B->C.
Proof.
Admitted.

Lemma l3: forall A B C:Prop,(A->B->C)->(A/\B)->C.
Proof.
Admitted.

Lemma l4: forall A B C:Prop,(A/\(B\/C))->((A/\B)\/(A/\C)).
Proof.
Admitted.

Lemma l5: forall A B C:Prop,((A/\B)\/(A/\C))->(A/\(B\/C)).
Proof.
Admitted.
