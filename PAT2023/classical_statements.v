Require Import List.
Import ListNotations.

Lemma ABC : forall A B C: Prop, (A->C) /\ (B->C) -> ((A\/B) -> C).
Proof.
intros.
destruct H.
destruct H0.
apply H; assumption.
apply H1; assumption.
Qed.

Lemma intuitionist_impl : forall P Q:Prop, (~P\/Q)->P->Q.
Proof.
  intros P Q HPQ HP.
  destruct HPQ.
  exfalso.
  apply H; assumption.
  assumption.
Qed.

Definition EM := (forall A:Prop, A\/~A).
Definition DN := (forall A:Prop, ~~A->A).
Definition contrap := (forall A B:Prop,(~B->~A) -> (A->B)).
Definition Pierce := (forall A B:Prop, ((A->B)->A)  -> A).
Definition neg_impl := forall P Q:Prop, (P->Q)->(~P\/Q).

Definition all := [EM; DN; contrap; Pierce; neg_impl].

Lemma l1 : EM -> DN.
Proof.
  unfold EM, DN; intros.
  elim (H A).
  intros; assumption.
  intros.
  exfalso.
  apply H0; apply H1.  
Qed.

Lemma l2 : DN -> contrap.
Proof.
  unfold DN, contrap; intros.
  apply (H B).
  intro.
  exfalso.
  apply H0.
  assumption.
  assumption.
Qed.

Lemma l3 : contrap -> Pierce.
Proof.
  unfold contrap, Pierce; intros.
 Print Pierce. 
 apply (H ((A -> B) -> A) A).
 intros.
 intro.
apply H1.
apply H0. 
intros.
exfalso.
apply H1.
apply H3.
assumption.
Qed.


Lemma l4 : Pierce -> EM.
Proof.
  unfold Pierce, EM; intros.
  apply (H (A\/~A) False). 
  intros.
  assert (~A).
  intro.
  assert (A\/~A).
  left; assumption.
  apply H0; assumption.
  right; assumption.
Qed.

Lemma l5 : EM <-> neg_impl.
Proof.
  unfold EM, neg_impl.
  split; intros.
  destruct (H P).
  right; apply H0; assumption.
  left; assumption.
  assert (~A\/A).
  apply H; intros; assumption.
  destruct H0.
  right; assumption.
  left; assumption.
Qed.
  
Lemma all_equiv : forall x y, In x all -> In y all -> x <-> y.
Proof.
  intros x y Hx Hy; inversion_clear Hx; subst.
  inversion_clear Hy; subst.
  reflexivity.
  inversion_clear H; subst.
  split.
  intros; apply l1; assumption.
  intros; apply l4; apply l3; apply l2; assumption.
  inversion_clear H0; subst.
  split.
  intros; apply l2; apply l1; assumption.
  intros; apply l4; apply l3; assumption.
  inversion_clear H; subst.
  split.
  intros; apply l3; apply l2; apply l1; assumption.
  intros; apply l4; assumption.
  inversion_clear H0; subst.
  split.
  apply l5; assumption.
  apply l5; assumption.
  inversion_clear H.

  inversion_clear H; subst.
  inversion_clear Hy; subst.
  split.
  intros; apply l4; apply l3; apply l2; assumption.
  intros; apply l1; assumption.
  inversion_clear H; subst.
  reflexivity. 
  inversion_clear H0; subst.
  split.
  intros; apply l2; assumption.
  intros; apply l1; apply l4; apply l3; assumption.
  inversion_clear H; subst.
  split.
  intros; apply l3; apply l2; assumption.
  intros; apply l1; apply l4; assumption.
  inversion_clear H0; subst.
  split.
  intros; apply l5; apply l4; apply l3; apply l2; assumption.
  intros; apply l1; apply l5; assumption.
  inversion_clear H.

  inversion_clear H0; subst.
  inversion_clear Hy; subst.
  split.
  intros; apply l4; apply l3; assumption.
  intros; apply l2; apply l1; assumption.
  inversion_clear H; subst.
  split.
  intros; apply l1; apply l4; apply l3; assumption.
  intros; apply l2; assumption.
  inversion_clear H0; subst.
  reflexivity.
  inversion_clear H; subst.
  split.
  intros; apply l3; assumption.
  intros; apply l2; apply l1; apply l4; assumption.
  inversion H0.
  inversion_clear H; subst.
  split.
  intros; apply l5; apply l4; apply l3; assumption.
  intros; apply l2; apply l1; apply l5; assumption.
  inversion_clear H.

  inversion_clear H; subst.
  inversion_clear Hy; subst.
  split.
  intros; apply l4; assumption.
  intros; apply l3; apply l2; apply l1; assumption.
  inversion_clear H; subst.
  split.
  intros; apply l1; apply l4; assumption.
  intros; apply l3; apply l2; assumption.
  inversion_clear H0; subst.
  split.
  intros; apply l2; apply l1; apply l4; assumption.
  intros; apply l3; assumption.
  inversion_clear H; subst.
  reflexivity.
  inversion_clear H0; subst.
  split.
  intros; apply l5; apply l4; assumption.
  intros; apply l3; apply l2; apply l1; apply l5; assumption.
  inversion H.

  inversion_clear H0; subst.
  inversion_clear Hy; subst.
  split.
  intros; apply l5; assumption.
  intros; apply l5; assumption.
  inversion_clear H; subst.
  split.
  intros; apply l1; apply l5; assumption.
  intros; apply l5; apply l4; apply l3; apply l2; assumption.
  inversion_clear H0; subst.
  split.
  intros; apply l2; apply l1; apply l5; assumption.
  intros; apply l5; apply l4; apply l3; assumption.
  inversion_clear H; subst.
  split.
  intros; apply l3; apply l2; apply l1; apply l5; assumption.
  intros; apply l5; apply l4; assumption.
  inversion_clear H0; subst.
  reflexivity.
  inversion H.
  inversion H.
Qed.


Axiom nn : forall A:Prop, ~~A->A.

Lemma x: forall A B:Prop, (~B->~A) -> (A->B).
Proof.
  intros.
  apply nn.
  intro.
  apply H.
  assumption.
  assumption.
Qed.

Lemma z : forall A:Prop, A -> ~~A.
Proof.
  intros.  
intro.
apply H0.
apply H.
Qed.

Axiom cont : forall A B : Prop, (~B->~A) -> (A -> B).

Lemma y : forall A :Prop, ~~A->A.
Proof.
  intro.
  apply cont with (A:=~~A) (B:=A).
  intros.
  intro.
  apply H0; apply H.
Qed.
