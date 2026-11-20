Require Export Arith.
Print le.


Lemma l1 : forall n, le n 0 -> n=0.
Proof.
intros n H.
inversion H.
reflexivity.
Qed.

Lemma l2 : forall n, le n 1 -> n=0\/n=1.
Proof.
intros n H.
inversion H.
right.
reflexivity.

inversion H1.
left.
reflexivity.
Qed.

Lemma l3 : forall n, le n 2 -> n=0\/n=1\/n=2.
Proof.
intros n H.
inversion H.
right;right;trivial.
inversion H1.
right; left; trivial.
inversion H3.
left; trivial.
Qed.

Definition ale (n m:nat):= exists p:nat, n+p=m.

Lemma ale_1 : forall n, ale n n.
Proof.
intros.
unfold ale.
exists 0.
auto.
Qed.

Lemma ale_2 : forall (n m p:nat), ale n m -> ale m p -> ale n p.
Proof.
intros.
unfold ale in *.
elim H.
intros a Ha.
elim H0.
intros b Hb.
exists (a+b).
subst p.
subst m.
SearchRewrite (plus _ _).
rewrite plus_assoc.
trivial.
Qed.

Lemma le_trans2 : forall a b c, le a b -> le b c -> le a c.
Proof.
intros.
Check le_ind.
elim H0.
assumption.
intros.
apply le_S.
assumption.
Qed.

Inductive even : nat -> Prop :=
even_0 : even 0 | even_SS : forall x:nat, even x -> even (S (S x)).

Lemma even_mult : forall x, even x -> exists y:nat,x=2*y.
Proof.
intros x Hx.
induction Hx.
exists 0.
ring.
elim IHHx.
intros y Hy.
exists (y+1).
subst x.
ring.
Qed.

Lemma not_even_1 : ~even 1.
Proof.
intro.
inversion H.
Qed.

Inductive n : Set := s : n -> n.

Check n_rect.
(*
Lemma f : forall P: n-> Type, forall x, P x.
Proof.
intros.
inversion x.
Abort.
*)











