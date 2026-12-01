import OMAStatements.S_mo_372353

namespace OMA.P_mo_372353

private lemma term_lt_zero (j : ℕ) :
    Real.exp (-((2 * (j : ℝ) + 2) ^ 2)) - Real.exp (-((2 * (j : ℝ) + 1) ^ 2)) < 0 := by
  refine sub_lt_zero.mpr (Real.exp_lt_exp.mpr (neg_lt_neg ?_))
  have h1 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  have h2 : 2 * (j : ℝ) + 1 < 2 * (j : ℝ) + 2 := by linarith
  nlinarith

theorem solve (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ Finset.range n,
      (Real.exp (-((2 * (j : ℝ) + 2) ^ 2)) - Real.exp (-((2 * (j : ℝ) + 1) ^ 2)))) < 0 := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m ih =>
    rcases m with _ | k
    · simpa using term_lt_zero 0
    · rw [Finset.sum_range_succ]
      exact add_neg (ih (Nat.succ_pos k)) (term_lt_zero (k + 1))

end OMA.P_mo_372353

theorem OMA.solution : type_of% @OMA.S_mo_372353.main :=
  fun n hn => OMA.P_mo_372353.solve n hn
