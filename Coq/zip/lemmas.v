Require Export definitions.
(* This lemma is taken from Bruno Barras , see coq-club msg # Fri, 17 May 2002 17:17:49 +0200 *)
(* It does not require any axiom because equality over nat is decidable *)
Require Export Eqdep. (* required for vcons *)
Require Export Eqdep_dec.
Require Export Peano_dec.

Lemma uniq : (A:Set)(v:(vect A O))(v=(vnil A)).
Intros A v.
Change v=(eq_rec ? ? (vect A) (vnil A) ? (refl_equal ? O)) .
Generalize (refl_equal ? O).
Change ([n:nat; v:(vect A n)](e:(O=n))v=(eq_rec ? ? (vect A) (vnil A) ? e)
O v) .
Case v; Intros.
Apply K_dec_set with p:=e.
Exact eq_nat_dec.
Reflexivity.
Discriminate e.
Save.

(* This following theorems are derived from the hardware contrib of Coq *)
Definition eq_vect := [A:Set](eq_dep nat (vect A)).

Lemma decompose_dep : 
   (A:Set)(n,m:nat)(m=(S n))->(v:(vect A (S n)))
{v':(vect A n) & {a: A | (eq_vect A (S n) v (S n) (vcons A n v' a))}}.
Intros A n m H v.
(Generalize H ; Clear H).
Dependent Inversion_clear v with 
  [n':nat][vl:(vect A n')]m=n'
   ->{v':(vect A n) & {a: A | (eq_vect A n' vl (S n) (vcons A n v' a))}}.
Unfold eq_vect.
Intros H ; Exists v0 ; Exists a.
Apply eq_dep_intro.
Qed.

Lemma decompose : (A:Set)(n:nat)(v:(vect A (S n))){v':(vect A n) & { x: A | (v=(vcons A n v' x))}}.
  Intros A n v.
  Cut (sigS (vect A n) [t:(vect A n)](sig A 
              [a:A](eq_vect A (S n) v (S n) (vcons A n t a)))).
  (Intros H;Elim H;Clear  H).
  (Intros v' H;Elim H;Clear  H).
  Intros a H.
  (Exists v' ;Exists a ).
  Apply eq_dep_eq with U:=nat P:=(vect A) p:=(S n) .
  (Unfold eq_vect  in H;Trivial).
  (Apply (decompose_dep A n (S n)) ; Trivial).
Qed.

(* 
   Local Variables: 
   mode: coq 
   coq-prog-name: "/usr/local/coq-7.2/bin/coqtop -emacs -q"
   compile-command: "make lemmas.vo"
   End:
*)
