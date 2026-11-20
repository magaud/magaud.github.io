Check Prop.
Check Set.
Check Type.

Inductive mois : Set :=
  Janvier : mois
| Fevrier :mois
| Mars : mois
| Avril : mois
| Mai : mois
| Juin : mois
| Juillet : mois
| Aout : mois
| Septembre : mois
| Octobre : mois
| Novembre : mois
| Decembre : mois.

Print mois.

Print mois_ind.

Check Juin.

Definition mois_suiv (m:mois) : mois :=
match m return mois with
| Janvier => Fevrier 
| Fevrier => Mars 
| Mars => Avril
| Avril => Mai
| Mai => Juin
| Juin => Juillet
| Juillet => Aout
| Aout => Septembre
| Septembre => Octobre
| Octobre => Novembre
| Novembre => Decembre
| Decembre => Janvier
end.

Definition mois_prec (m:mois) : mois :=
match m return mois with
| Janvier => Decembre
| Fevrier => Janvier
| Mars => Fevrier
| Avril => Mars
| Mai => Avril
| Juin => Mai
| Juillet => Juin
| Aout => Juillet
| Septembre => Aout
| Octobre => Septembre
| Novembre => Octobre
| Decembre => Novembre
end.

Eval compute in (mois_suiv Mars).
Eval compute in (mois_prec Juin).

Lemma mois_suiv_prec : forall m:mois, mois_suiv (mois_prec m)=m.
intros m; elim m; simpl; reflexivity.
Qed.

Lemma mois_prec_suiv : forall m:mois, mois_prec (mois_suiv m)=m.
intros m; elim m; simpl; reflexivity.
Qed.

Inductive bool : Set := true : bool | false : bool.

Definition nb_jours (m:mois) (b:bool) : nat := match m with
| Janvier => 31 | Mars => 31 | Mai => 31 | Juillet => 31
| Aout => 31 | Octobre => 31 | Decembre => 31
| Avril => 30 | Juin => 30 | Septembre => 30 | Novembre => 30
| Fevrier  => if b then 29 else 28
end.

Lemma nb_jours_1 : forall b : bool, nb_jours Mars b=31.
intros b; simpl; reflexivity.
Qed.

Lemma nb_jours_2 : forall b : bool, nb_jours Fevrier b=28\/nb_jours Fevrier b=29.
intros b; elim b.
simpl; right; reflexivity.
simpl; left; reflexivity.
Qed.

Lemma nb_jours_3 : forall m : mois, forall b:bool, 28 <= nb_jours m b <= 31.
intros m; elim m; intros b; elim b; simpl; auto.
Qed.

