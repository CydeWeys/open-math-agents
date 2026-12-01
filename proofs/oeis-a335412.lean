import OMAStatements.S_oeis_a335412

open OMA.S_oeis_a335412 PowerSeries

private lemma coeff_mul_X_pow' (f : PowerSeries ℤ) (k m : ℕ) :
    (coeff k) (f * X ^ m) = if m ≤ k then (coeff (k - m)) f else 0 := by
  rw [mul_comm, coeff_X_pow_mul']

theorem OMA.solution : type_of% @OMA.S_oeis_a335412.main := by
  have hQ : ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) *
      (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℤ) =
      1 - X ^ 1 - X ^ 2 + X ^ 3 - X ^ 10 + X ^ 11 + X ^ 12 - X ^ 13 := by
    ring
  have hP : (3 * X * (1 + 3 * X + 8 * X ^ 2 + 2 * X ^ 3 + 14 * X ^ 4 + 2 * X ^ 5 +
      14 * X ^ 6 + 2 * X ^ 7 + 14 * X ^ 8 - 10 * X ^ 9 + 25 * X ^ 10 + 11 * X ^ 11 -
      6 * X ^ 12) : PowerSeries ℤ) =
      C 3 * X ^ 1 + C 9 * X ^ 2 + C 24 * X ^ 3 + C 6 * X ^ 4 + C 42 * X ^ 5 + C 6 * X ^ 6 +
      C 42 * X ^ 7 + C 6 * X ^ 8 + C 42 * X ^ 9 - C 30 * X ^ 10 + C 75 * X ^ 11 +
      C 33 * X ^ 12 - C 18 * X ^ 13 := by
    simp only [map_ofNat]
    ring
  rw [hQ, hP]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow',
    coeff_C, coeff_mk]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · simp [a]
  · simp [a]
  · simp [a]
  · simp [a]
  · simp [a]
  · simp [a]
  · simp [a]
  · simp [a]
  · simp [a]
  · simp [a]
  · simp [a]
  · simp [a]
  · simp [a]
  · simp [a]
  · have hge : ∀ m ≤ 13, m ≤ k + 14 := fun m hm => by omega
    have hsub : ∀ m ≤ 13, k + 14 - m = k + (14 - m) := fun m hm => by omega
    simp only [hge 1 (by omega), hge 2 (by omega), hge 3 (by omega), hge 4 (by omega),
      hge 5 (by omega), hge 6 (by omega), hge 7 (by omega), hge 8 (by omega),
      hge 9 (by omega), hge 10 (by omega), hge 11 (by omega), hge 12 (by omega),
      hge 13 (by omega), ↓reduceIte,
      hsub 1 (by omega), hsub 2 (by omega), hsub 3 (by omega), hsub 4 (by omega),
      hsub 5 (by omega), hsub 6 (by omega), hsub 7 (by omega), hsub 8 (by omega),
      hsub 9 (by omega), hsub 10 (by omega), hsub 11 (by omega), hsub 12 (by omega),
      hsub 13 (by omega)]
    simp [a, Nat.add_eq_zero_iff]
    ring
