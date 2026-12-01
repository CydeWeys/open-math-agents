import OMAStatements.S_mo_453712

open OMA.S_mo_453712

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453712.main) := by
  intro hmain
  let v : Fin 3 → Fin 3 → ℤ := ![ ![1, 1, 1], ![1, 1, -1], ![1, -1, 1] ]
  have hdet : (Matrix.of fun r c => v c r).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    decide
  have hprim : ∀ i, Primitive (v i) := by
    intro i k u hku
    have hv0 : v i 0 = 1 := by fin_cases i <;> rfl
    have h0 := congrFun hku 0
    rw [hv0, Pi.smul_apply, smul_eq_mul] at h0
    exact Int.eq_one_or_neg_one_of_mul_eq_one h0.symm
  obtain ⟨B, _, i, j, _, hi, hj⟩ := hmain v hdet hprim
  have h0i := congrFun hi 0
  have h0j := congrFun hj 0
  simp only [Pi.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one] at h0i h0j
  have hdiff : (Matrix.mulVec B (v i)) 0 - (Matrix.mulVec B (v j)) 0 = 1 := by
    rw [h0i, h0j]; norm_num
  have hsum : (Matrix.mulVec B (v i)) 0 - (Matrix.mulVec B (v j)) 0 =
      B 0 0 * (v i 0 - v j 0) + B 0 1 * (v i 1 - v j 1) + B 0 2 * (v i 2 - v j 2) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [hsum] at hdiff
  have hv0 : 2 ∣ v i 0 - v j 0 := by fin_cases i <;> fin_cases j <;> decide
  have hv1 : 2 ∣ v i 1 - v j 1 := by fin_cases i <;> fin_cases j <;> decide
  have hv2 : 2 ∣ v i 2 - v j 2 := by fin_cases i <;> fin_cases j <;> decide
  rcases hv0 with ⟨c0, hc0⟩
  rcases hv1 with ⟨c1, hc1⟩
  rcases hv2 with ⟨c2, hc2⟩
  rw [hc0, hc1, hc2] at hdiff
  have h2 : B 0 0 * (2 * c0) + B 0 1 * (2 * c1) + B 0 2 * (2 * c2) =
      2 * (B 0 0 * c0 + B 0 1 * c1 + B 0 2 * c2) := by ring
  rw [h2] at hdiff
  omega
