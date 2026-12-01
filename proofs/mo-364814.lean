import OMAStatements.S_mo_364814

open OMA.S_mo_364814

theorem OMA.solution : type_of% @OMA.S_mo_364814.main := by
  intro c p
  have h : ∀ n : ℕ, ∀ q : Polynomial (Polynomial ℂ), q.natDegree < n →
      (fun x : Polynomial (Polynomial ℂ) => Polynomial.C c * Polynomial.derivative x)^[n] q = 0 := by
    intro n
    induction n with
    | zero =>
      intro q hq
      exact absurd hq (Nat.not_lt_zero _)
    | succ n ih =>
      intro q hq
      rw [Function.iterate_succ_apply]
      by_cases hq0 : q.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, Polynomial.derivative_C, mul_zero]
        clear hq hq0 q ih
        induction n with
        | zero => rfl
        | succ k ihk => simp [Function.iterate_succ_apply, ihk]
      · have hdeg : (Polynomial.C c * Polynomial.derivative q).natDegree < n := by
          have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C c) (q := Polynomial.derivative q)
          rw [Polynomial.natDegree_C, zero_add] at h1
          have h2 : (Polynomial.derivative q).natDegree < q.natDegree :=
            Polynomial.natDegree_derivative_lt hq0
          omega
        exact ih _ hdeg
  exact ⟨p.natDegree + 1, h (p.natDegree + 1) p (Nat.lt_succ_self _)⟩
