Check True.
Check False.

Check or.
Check (0=1)\/True.
Check not.
Check ~(0=1).

Lemma and_or' : forall A B C:Prop, A/\(B\/C) -> (A/\B)\/(A/\C).
intuition.
Qed.

Lemma and_or : forall A B C:Prop, A/\(B\/C) -> (A/\B)\/(A/\C).
intros A B C.
intros H.
elim H.
intros HA HBC.
elim HBC.
intros HB.
left.
split.
assumption.
assumption.

intros HC.
right.
split.
assumption.
assumption.
Qed.

Check and_or.

Lemma bidon : forall A: Prop, A -> A.
intros A HA.
assumption.
Qed.

Lemma imp1 : forall A B:Prop, A -> (A -> B) -> B.
intros A B.
intros HA.
intros HAB.
apply HAB.
assumption.
Qed.

Check conj.

Check and_ind.

Lemma and_comm : forall A B : Prop, A/\B -> B/\A.
intros A B.
intros HAB.
elim HAB.
intros HA HB.
split.
assumption.
assumption.
Qed.

Lemma not_twice : forall A : Prop, A -> ~~A.
intros A.
intros HA.
intros Hnot.
unfold not in Hnot.
elim Hnot.
assumption.
Qed.


Lemma terme_de_preuve : forall A B : Prop, A -> (A -> B) -> B.
Show Proof.
intros A B HA HB.
Show Proof.
apply HB.
Show Proof.
assumption.
Show Proof.
Qed.


