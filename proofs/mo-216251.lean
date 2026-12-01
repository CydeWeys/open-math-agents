import OMAStatements.S_mo_216251

open OMA.S_mo_216251

private lemma addTerm_eval_eq {m : ℕ} (t : AddTerm m) (x : Fin m → ℤ) :
    t.eval x = t.constant + ∑ j : Fin m, t.coeffs j * x j := by
  induction t with
  | atom i =>
    simp [AddTerm.eval, AddTerm.constant, AddTerm.coeffs]
  | integer z =>
    simp [AddTerm.eval, AddTerm.constant, AddTerm.coeffs]
  | plus a b iha ihb =>
    simp only [AddTerm.eval, AddTerm.constant, AddTerm.coeffs, add_mul, Finset.sum_add_distrib]
    rw [iha, ihb]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_216251.main := by
  intro n m s _ F G
  refine ⟨fun i => (F i).constant, fun i => (G i).constant,
    fun i j => (F i).coeffs j, fun i j => (G i).coeffs j, ?_⟩
  have hiff : ∀ x : Fin m → ℤ,
      (∀ i : Fin s, localDivides n ((F i).eval x) ((G i).eval x)) ↔
      (∀ i : Fin s, localDivides n ((F i).constant + ∑ j, (F i).coeffs j * x j)
        ((G i).constant + ∑ j, (G i).coeffs j * x j)) := by
    intro x
    simp only [← addTerm_eval_eq]
  exact ⟨hiff, exists_congr hiff⟩
