Require Export Omega.

Inductive Marque : Set :=
| Renault : Marque 
| Peugeot : Marque
| Citroen : Marque.

Inductive Modele : Marque -> Set :=
| Twingo : (Modele Renault)
| Laguna : (Modele Renault)
| Kangoo : (Modele Renault)
| P206 : (Modele Peugeot)
| P1008 : (Modele Peugeot)
| C3 : (Modele Citroen).
(*
Definition prix (c:Marque)(m: Modele c) : nat :=
match m with
Twingo => 25
| Laguna => 34
| Kangoo => 52
| P206 =>29
| P1008 => 57
| C3 => 42
end.

Print prix.

Eval compute in prix Renault Twingo.
Eval compute in prix _ C3.

Implicit Arguments prix [c].

Eval compute in prix Twingo.
Eval compute in prix C3.

Eval compute in (@prix Citroen C3).
(*Eval compute in (@prix Renault C3).*)
*)
Definition poids (m: Modele Peugeot) : nat :=
match m with
| P206 =>290
| P1008 => 570
| _ => 0
end.

Eval compute in (poids P1008).
(*Eval compute in (poids Kangoo).*)

Definition pref (c:Marque) : (Modele c) :=
match c with 
| Renault => Twingo
| Peugeot => P1008
| Citroen => C3
end.


Definition pref' (c:Marque) : (Modele c) :=
match c with 
| Renault => Twingo
| Peugeot => P1008
| Citroen => C3
end.

Fixpoint even n :=
match n with
| O => True
| 1 => False
| S (S p) => even p
end.


Definition ens_nat_even := sig even.

Print sig.

Definition ens_nat_even' := {n:nat | even n}.

Definition poidsP (m:Modele Peugeot)
:= poids m = 290.
Check poidsP.

Definition ens_poidsP := sig poidsP.
Definition ens_poidsP' := {m:Modele Peugeot | poidsP m}.

Definition ens_poidsP'' := sig (fun (m:Modele Peugeot) =>
poids m = 290).

Print ens_poidsP.
Print ens_poidsP'.
Print ens_poidsP''.

Lemma equal : ens_poidsP = ens_poidsP''.
Proof.
unfold ens_poidsP, ens_poidsP''.
reflexivity.
Qed.

Theorem inhabited : ens_poidsP.
Proof.
unfold ens_poidsP.
unfold poidsP.
exists P206.
simpl; reflexivity.
Qed.

Definition poids' (c:Marque) (m: Modele c) : nat :=
match m with
| P206 =>290
| P1008 => 5
| _ => 0
end.

Implicit Arguments poids' [c].

Definition ens_poidsQ := sig (fun (m:Modele Peugeot) =>
poids' m = 300).

Theorem not_inhabited : ens_poidsQ -> False.
Proof.
intros.
unfold ens_poidsQ in H.
elim H.
intros x.

Lemma lx : forall c:Marque, forall m:(Modele c), c=Peugeot -> poids' m = 300 -> False.
Proof.
intros c m.
induction m; simpl; omega.
Qed.
intros.

apply lx with (m:=x).
reflexivity.
assumption.
Qed.

Definition ens_mod := {c: Marque & Modele c}.

Definition ens_mod' := sigT Modele.

Print sig.

(*Conjecture (fausse) ens_mod_eq : eq ens_mod ens_mod'.
unfold ens_mod, ens_mod'.*)

Definition ens_mod_5 := {c:Marque & {m:Modele c | poids' m = 5}}.

Lemma inhabited2 : ens_mod_5.
Proof.
unfold ens_mod_5.
exists Peugeot.
exists P1008.
simpl; reflexivity.
Qed.

Definition ens_mod_7 := {c:Marque & {m:Modele c | poids' m = 7}}.
Theorem not_inhabited2 : ens_mod_7 -> False.
Proof.
intros.
unfold ens_mod_7 in H.
elim H.
intros x Hx.
elim Hx; intros m Hxm.

Lemma lx2 : forall c:Marque, forall m:(Modele c), poids' m = 7 -> False.
Proof.
intros c m.
induction m; simpl; omega.
Qed.

Check lx2.
apply lx2  with (c:=x) (m:=m).
assumption.
Qed.






