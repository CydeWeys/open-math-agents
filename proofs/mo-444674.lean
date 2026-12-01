import OMAStatements.S_mo_444674

namespace OMA.S_mo_444674.Proof

open scoped Matrix

private noncomputable def E1 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 3 : ℂ) • !![1, 1; 2, 2]
private noncomputable def E2 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 3 : ℂ) • !![2, -1; -2, 1]

private lemma E1_add_E2 : E1 + E2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E1, E2] <;> norm_num

private lemma E1_sq : E1 * E1 = E1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E1, Matrix.mul_apply] <;> norm_num

private lemma E2_sq : E2 * E2 = E2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E2, Matrix.mul_apply] <;> norm_num

private lemma E1_mul_E2 : E1 * E2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E1, E2, Matrix.mul_apply]

private lemma E2_mul_E1 : E2 * E1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E1, E2, Matrix.mul_apply] <;> norm_num

private lemma sys_eq : systemMatrix = (2 : ℂ) • E1 + (-1 : ℂ) • E2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [systemMatrix, E1, E2] <;> norm_num

private lemma hasSum_exp_c (c : ℂ) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * c ^ n) (Complex.exp c) := by
  have h0 := (NormedSpace.expSeries_summable (𝕂 := ℂ) c).hasSum
  have h1 : (fun n : ℕ => (NormedSpace.expSeries ℂ ℂ n) fun _ => c) =
      fun n : ℕ => (n.factorial : ℂ)⁻¹ * c ^ n := by
    ext n
    rw [NormedSpace.expSeries_apply_eq, smul_eq_mul]
  rw [h1] at h0
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  simp_rw [smul_eq_mul]
  rw [h0.tsum_eq]
  exact h0

private lemma exp_sys (t : ℂ) :
    NormedSpace.exp (t • systemMatrix) = Complex.exp (2 * t) • E1 + Complex.exp (-t) • E2 := by
  have hsplit : t • systemMatrix = (2 * t) • E1 + (-t) • E2 := by
    rw [sys_eq, smul_add, smul_smul, smul_smul]
    ring_nf
  have hpow : ∀ n : ℕ, (t • systemMatrix) ^ n = (2 * t) ^ n • E1 + (-t) ^ n • E2 := by
    intro n
    induction n with
    | zero => simp [E1_add_E2]
    | succ n ih =>
      rw [pow_succ, ih, hsplit]
      rw [add_mul, mul_add, mul_add]
      rw [Matrix.smul_mul, Matrix.mul_smul, E1_sq]
      rw [Matrix.smul_mul, Matrix.mul_smul, E1_mul_E2, smul_zero, smul_zero]
      rw [Matrix.smul_mul, Matrix.mul_smul, E2_mul_E1, smul_zero, smul_zero]
      rw [Matrix.smul_mul, Matrix.mul_smul, E2_sq]
      rw [add_zero, zero_add, smul_smul, smul_smul, ← pow_succ, ← pow_succ]
  have h1 := (hasSum_exp_c (2 * t)).smul_const E1
  have h2 := (hasSum_exp_c (-t)).smul_const E2
  have hsum_eq : (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (t • systemMatrix) ^ n) =
      (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * (2 * t) ^ n) • E1 +
        ((n.factorial : ℂ)⁻¹ * (-t) ^ n) • E2) := by
    ext n
    rw [hpow n, smul_add, smul_smul, smul_smul]
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (t • systemMatrix) ^ n)
      (Complex.exp (2 * t) • E1 + Complex.exp (-t) • E2) := by
    rw [hsum_eq]
    exact h1.add h2
  rw [NormedSpace.exp_eq_tsum ℂ]
  exact hsum.tsum_eq

private lemma linear_forms (t : ℂ) (z₀ : Fin 2 → ℂ) :
    let z := NormedSpace.exp (t • systemMatrix) *ᵥ z₀
    (2 * z 0 - z 1 = Complex.exp (-t) * (2 * z₀ 0 - z₀ 1)) ∧
    (z 0 + z 1 = Complex.exp (2 * t) * (z₀ 0 + z₀ 1)) := by
  dsimp only
  rw [exp_sys, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  have hE1 : E1 *ᵥ z₀ = ((z₀ 0 + z₀ 1) / 3) • ![1, 2] := by
    ext i; fin_cases i <;> simp [E1, Matrix.mulVec, dotProduct] <;> ring
  have hE2 : E2 *ᵥ z₀ = ((2 * z₀ 0 - z₀ 1) / 3) • ![1, -1] := by
    ext i; fin_cases i <;> simp [E2, Matrix.mulVec, dotProduct] <;> ring
  rw [hE1, hE2]
  constructor <;> simp <;> ring

lemma solve (z₀ : Fin 2 → ℂ) (hz₀ : cubic z₀ ≠ 0) :
    Set.range (fun t : ℂ => NormedSpace.exp (t • systemMatrix) *ᵥ z₀) =
      {z | cubic z = cubic z₀} := by
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨hv, hu⟩ := linear_forms t z₀
    dsimp [cubic]
    rw [hv, hu]
    have hexp : Complex.exp (-t) ^ 2 * Complex.exp (2 * t) = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      norm_cast
      ring_nf
      exact Complex.exp_zero
    calc
      (Complex.exp (-t) * (2 * z₀ 0 - z₀ 1)) ^ 2 * (Complex.exp (2 * t) * (z₀ 0 + z₀ 1))
          = (Complex.exp (-t) ^ 2 * Complex.exp (2 * t)) *
              ((2 * z₀ 0 - z₀ 1) ^ 2 * (z₀ 0 + z₀ 1)) := by ring
      _ = 1 * ((2 * z₀ 0 - z₀ 1) ^ 2 * (z₀ 0 + z₀ 1)) := by rw [hexp]
      _ = (2 * z₀ 0 - z₀ 1) ^ 2 * (z₀ 0 + z₀ 1) := one_mul _
  · intro hcub
    dsimp [cubic] at hz₀ hcub
    have hv₀ : 2 * z₀ 0 - z₀ 1 ≠ 0 := by intro h; simp [h] at hz₀
    have hu₀ : z₀ 0 + z₀ 1 ≠ 0 := by intro h; simp [h] at hz₀
    have hv : 2 * z 0 - z 1 ≠ 0 := by
      intro h; rw [h] at hcub; norm_num at hcub
      rcases hcub with h' | h' <;> exact hz₀ (by simp [h'])
    have hu : z 0 + z 1 ≠ 0 := by
      intro h; rw [h] at hcub; norm_num at hcub
      rcases hcub with h' | h' <;> exact hz₀ (by simp [h'])
    let t : ℂ := Complex.log ((2 * z₀ 0 - z₀ 1) / (2 * z 0 - z 1))
    refine ⟨t, ?_⟩
    have hexp_t : Complex.exp t = (2 * z₀ 0 - z₀ 1) / (2 * z 0 - z 1) :=
      Complex.exp_log (div_ne_zero hv₀ hv)
    have hexp_neg : Complex.exp (-t) = (2 * z 0 - z 1) / (2 * z₀ 0 - z₀ 1) := by
      rw [Complex.exp_neg, hexp_t, inv_div]
    have hexp_2t : Complex.exp (2 * t) = (z 0 + z 1) / (z₀ 0 + z₀ 1) := by
      rw [show (2 : ℂ) * t = (2 : ℕ) * t by norm_num, Complex.exp_nat_mul, hexp_t]
      field_simp [hv, hv₀, hu₀]
      linear_combination -hcub
    obtain ⟨hv_eq, hu_eq⟩ := linear_forms t z₀
    rw [hexp_neg, div_mul_cancel₀ _ hv₀] at hv_eq
    rw [hexp_2t, div_mul_cancel₀ _ hu₀] at hu_eq
    ext i
    fin_cases i
    · have : 3 * (NormedSpace.exp (t • systemMatrix) *ᵥ z₀) 0 = 3 * z 0 := by
        linear_combination hv_eq + hu_eq
      exact mul_left_cancel₀ (by norm_num) this
    · have : 3 * (NormedSpace.exp (t • systemMatrix) *ᵥ z₀) 1 = 3 * z 1 := by
        linear_combination 2 * hu_eq - hv_eq
      exact mul_left_cancel₀ (by norm_num) this

end OMA.S_mo_444674.Proof

theorem OMA.solution : type_of% @OMA.S_mo_444674.main :=
  OMA.S_mo_444674.Proof.solve
