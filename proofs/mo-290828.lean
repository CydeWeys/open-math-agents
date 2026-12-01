import OMAStatements.S_mo_290828

open MeasureTheory

section
open scoped Pointwise

private theorem spectrum_smul_eq {n : ℕ} (c : ℝ) (hc : c ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    spectrum ℝ (c • A) = c • spectrum ℝ A := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc]
  simp only [spectrum.mem_iff, smul_eq_mul, not_iff_not]
  have h1 : algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) x - c • A =
      c • (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (c⁻¹ * x) - A) := by
    rw [smul_sub, Algebra.smul_def c (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (c⁻¹ * x)),
      ← map_mul, mul_inv_cancel_left₀ hc]
  rw [h1, Algebra.smul_def]
  have hu : IsUnit (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) c) :=
    (isUnit_iff_ne_zero.mpr hc).map _
  have hu_inv : IsUnit (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) c⁻¹) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map _
  constructor
  · intro h
    have h2 := hu_inv.mul h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h2
  · intro h
    exact hu.mul h

theorem OMA.solution : type_of% @OMA.S_mo_290828.main := by
  intro n p hn μ _ _
  have hc_pos : 0 < (Real.sqrt (n : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  congr 1
  ext s
  simp only [OMA.S_mo_290828.largestEigenvalue, spectrum_smul_eq _ hc_pos.ne',
    Real.sSup_smul_of_nonneg hc_pos.le, smul_eq_mul, div_eq_inv_mul]

end
