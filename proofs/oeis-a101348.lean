import OMAStatements.S_oeis_a101348

open PowerSeries OMA.S_oeis_a101348

namespace OMA.P_oeis_a101348

private lemma coeff_mk_mul_X_pow (f : ℕ → ℤ) (k n : ℕ) :
    coeff n (PowerSeries.mk f * X ^ k) = if k ≤ n then f (n - k) else 0 := by
  rw [mul_comm]
  by_cases h : k ≤ n
  · rw [if_pos h]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Nat.add_sub_cancel, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
  · rw [if_neg h, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    simp at hp
    rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]

private lemma coeff_mk_mul_X (f : ℕ → ℤ) (n : ℕ) :
    coeff n (PowerSeries.mk f * X) = if 1 ≤ n then f (n - 1) else 0 := by
  simpa using coeff_mk_mul_X_pow f 1 n

private lemma coeff_X_pow_eq (k n : ℕ) :
    coeff n (X ^ k : PowerSeries ℤ) = if n = k then 1 else 0 := by
  rw [PowerSeries.coeff_X_pow]

end OMA.P_oeis_a101348

theorem OMA.solution : type_of% @OMA.S_oeis_a101348.main := by
  have hD : ((1 - X) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) * (1 - X ^ 2 + X ^ 4) ^ 2 :
      PowerSeries ℤ) =
      1 - X - X ^ 3 + X ^ 4 + C 2 * X ^ 6 - C 2 * X ^ 7 - C 2 * X ^ 9 + C 2 * X ^ 10 +
        X ^ 12 - X ^ 13 - X ^ 15 + X ^ 16 := by
    have h2 : (C 2 : PowerSeries ℤ) = 2 := map_ofNat C 2
    rw [h2]; ring
  have hN : (X * (1 + X ^ 2 - X ^ 3 - 2 * X ^ 4 + 2 * X ^ 5 - X ^ 6 + 2 * X ^ 7 - X ^ 8 + X ^ 9) :
      PowerSeries ℤ) =
      X ^ 1 + X ^ 3 - X ^ 4 - C 2 * X ^ 5 + C 2 * X ^ 6 - X ^ 7 + C 2 * X ^ 8 - X ^ 9 + X ^ 10 := by
    have h2 : (C 2 : PowerSeries ℤ) = 2 := map_ofNat C 2
    rw [h2]; ring
  rw [hD, hN]
  have hmul : PowerSeries.mk a *
      (1 - X - X ^ 3 + X ^ 4 + C 2 * X ^ 6 - C 2 * X ^ 7 - C 2 * X ^ 9 + C 2 * X ^ 10 +
        X ^ 12 - X ^ 13 - X ^ 15 + X ^ 16) =
      PowerSeries.mk a - PowerSeries.mk a * X - PowerSeries.mk a * X ^ 3 +
        PowerSeries.mk a * X ^ 4 + C 2 * (PowerSeries.mk a * X ^ 6) -
        C 2 * (PowerSeries.mk a * X ^ 7) - C 2 * (PowerSeries.mk a * X ^ 9) +
        C 2 * (PowerSeries.mk a * X ^ 10) + PowerSeries.mk a * X ^ 12 -
        PowerSeries.mk a * X ^ 13 - PowerSeries.mk a * X ^ 15 +
        PowerSeries.mk a * X ^ 16 := by
    ring
  rw [hmul]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    OMA.P_oeis_a101348.coeff_mk_mul_X, OMA.P_oeis_a101348.coeff_mk_mul_X_pow,
    OMA.P_oeis_a101348.coeff_X_pow_eq]
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    decide
  | m + 16 =>
    simp only [show 1 ≤ m + 16 by omega, show 3 ≤ m + 16 by omega, show 4 ≤ m + 16 by omega,
      show 6 ≤ m + 16 by omega, show 7 ≤ m + 16 by omega, show 9 ≤ m + 16 by omega,
      show 10 ≤ m + 16 by omega, show 12 ≤ m + 16 by omega, show 13 ≤ m + 16 by omega,
      show 15 ≤ m + 16 by omega, show 16 ≤ m + 16 by omega,
      show ¬ m + 16 = 1 by omega, show ¬ m + 16 = 3 by omega, show ¬ m + 16 = 4 by omega,
      show ¬ m + 16 = 5 by omega, show ¬ m + 16 = 6 by omega, show ¬ m + 16 = 7 by omega,
      show ¬ m + 16 = 8 by omega, show ¬ m + 16 = 9 by omega, show ¬ m + 16 = 10 by omega,
      ↓reduceIte]
    have hs1 : m + 16 - 1 = m + 15 := by omega
    have hs3 : m + 16 - 3 = m + 13 := by omega
    have hs4 : m + 16 - 4 = m + 12 := by omega
    have hs6 : m + 16 - 6 = m + 10 := by omega
    have hs7 : m + 16 - 7 = m + 9 := by omega
    have hs9 : m + 16 - 9 = m + 7 := by omega
    have hs10 : m + 16 - 10 = m + 6 := by omega
    have hs12 : m + 16 - 12 = m + 4 := by omega
    have hs13 : m + 16 - 13 = m + 3 := by omega
    have hs15 : m + 16 - 15 = m + 1 := by omega
    have hs16 : m + 16 - 16 = m + 0 := by omega
    rw [hs1, hs3, hs4, hs6, hs7, hs9, hs10, hs12, hs13, hs15, hs16]
    have ha16 : a (m + 16) = a (m + 15) + a (m + 13) - a (m + 12) - 2 * a (m + 10) +
        2 * a (m + 9) + 2 * a (m + 7) - 2 * a (m + 6) - a (m + 4) + a (m + 3) +
        a (m + 1) - a (m + 0) := rfl
    rw [ha16]
    ring
