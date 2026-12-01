import OMAStatements.S_mo_451503

theorem OMA.solution : type_of% @OMA.S_mo_451503.main := by
  intro n hn c hc
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hsq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hsum : (∑ _i : Fin n, (c / Real.sqrt n) ^ 2) = c ^ 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, hsq]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp [hn0]
  refine ⟨fun x hx => ?_, ⟨fun _ => c / Real.sqrt n, fun _ => rfl, hsum⟩⟩
  calc c ^ 2
      = ∑ _i : Fin n, (c / Real.sqrt n) ^ 2 := hsum.symm
    _ ≤ ∑ i : Fin n, (x i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h0 : 0 ≤ c / Real.sqrt n := div_nonneg hc hsqrt_pos.le
        exact sq_le_sq' (by linarith [hx i]) (hx i)
