import OMAStatements.S_mo_151893

open scoped Matrix

private noncomputable def H0 : OMA.S_mo_151893.RealMatrix 4 :=
  Matrix.of ![![1 / 2, 1 / 2, 1 / 2, 1 / 2],
              ![1 / 2, 1 / 2, -1 / 2, -1 / 2],
              ![1 / 2, -1 / 2, 1 / 2, -1 / 2],
              ![1 / 2, -1 / 2, -1 / 2, 1 / 2]]

private noncomputable def Rmat (c s : ℝ) : OMA.S_mo_151893.RealMatrix 4 :=
  Matrix.of ![![c, -s, -s, -s],
              ![s, c, s, -s],
              ![s, -s, c, s],
              ![s, s, -s, c]]

private noncomputable def Upath (t : ℝ) : OMA.S_mo_151893.RealMatrix 4 :=
  let c := Real.cos (Real.pi / 3 * t)
  let s := Real.sin (Real.pi / 3 * t) / Real.sqrt 3
  Rmat c s * H0

private lemma H0_orth : H0 * H0ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma Rmat_orth {c s : ℝ} (hcs : c ^ 2 + 3 * s ^ 2 = 1) :
    Rmat c s * (Rmat c s)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rmat, Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith

private lemma Rmat_mul_H0 (c s : ℝ) :
    Rmat c s * H0 = Matrix.of
      ![![(c - 3 * s) / 2, (c + s) / 2, (c + s) / 2, (c + s) / 2],
        ![(c + s) / 2, (c + s) / 2, -((c - 3 * s) / 2), -((c + s) / 2)],
        ![(c + s) / 2, -((c + s) / 2), (c + s) / 2, -((c - 3 * s) / 2)],
        ![(c + s) / 2, -((c - 3 * s) / 2), -((c + s) / 2), (c + s) / 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rmat, H0, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma abs_U_sum (c s : ℝ) :
    ∑ i : Fin 4, ∑ j : Fin 4, |(Rmat c s * H0) i j| =
      6 * |c + s| + 2 * |c - 3 * s| := by
  rw [Rmat_mul_H0]
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, abs_neg, abs_div,
    show |(2 : ℝ)| = 2 by norm_num]
  ring

private lemma Upath_orth (t : ℝ) : Upath t * (Upath t)ᵀ = 1 := by
  let c := Real.cos (Real.pi / 3 * t)
  let s := Real.sin (Real.pi / 3 * t) / Real.sqrt 3
  have hcs : c ^ 2 + 3 * s ^ 2 = 1 := by
    dsimp [c, s]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    have htri := Real.cos_sq_add_sin_sq (Real.pi / 3 * t)
    nlinarith
  change (Rmat c s * H0) * (Rmat c s * H0)ᵀ = 1
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc H0, H0_orth,
    Matrix.one_mul, Rmat_orth hcs]

theorem OMA.solution : type_of% @OMA.S_mo_151893.main := by
  refine ⟨4, Upath, 16 - 8 * Real.sqrt 3, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Continuous.continuousOn ?_
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Upath, Rmat, H0, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      fun_prop
  · refine ⟨Upath_orth 0, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [Upath, Rmat, H0] <;> norm_num
  · refine ⟨Upath_orth 1, fun i j => ?_⟩
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    fin_cases i <;> fin_cases j <;>
      simp [Upath, Rmat, H0, Real.cos_pi_div_three, Real.sin_pi_div_three] <;>
      · field_simp [hs]
        norm_num
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    simp [Upath, Rmat, H0, Real.cos_pi_div_three, Real.sin_pi_div_three] at h00
    field_simp [hs] at h00
    norm_num at h00
  · have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have h4sqrt2 : 4 * Real.sqrt 2 < 6 := by nlinarith
    have h2 : (2 + Real.sqrt 2) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
      have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hlt : 2 + Real.sqrt 2 < 2 * Real.sqrt 3 := by
      have hpos : 0 ≤ 2 * Real.sqrt 3 := by positivity
      nlinarith
    norm_num
    linarith
  · intro t ht
    refine ⟨Upath_orth t, ?_⟩
    let c := Real.cos (Real.pi / 3 * t)
    let s := Real.sin (Real.pi / 3 * t) / Real.sqrt 3
    have hcs : c ^ 2 + 3 * s ^ 2 = 1 := by
      dsimp [c, s]
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      have htri := Real.cos_sq_add_sin_sq (Real.pi / 3 * t)
      nlinarith
    have hθ_lo : 0 ≤ Real.pi / 3 * t := mul_nonneg (by positivity) ht.1
    have hθ_hi : Real.pi / 3 * t ≤ Real.pi / 2 := by
      have h1 : Real.pi / 3 * t ≤ Real.pi / 3 * 1 := by
        gcongr
        exact ht.2
      linarith [Real.pi_pos]
    have hc_nn : 0 ≤ c :=
      Real.cos_nonneg_of_mem_Icc ⟨hθ_lo.trans' (by linarith [Real.pi_pos]), hθ_hi⟩
    have hs_nn : 0 ≤ s := by
      refine div_nonneg ?_ (Real.sqrt_nonneg 3)
      exact Real.sin_nonneg_of_nonneg_of_le_pi hθ_lo (hθ_hi.trans (by linarith [Real.pi_pos]))
    have hsum_eq : ∑ i, ∑ j, |Upath t i j| = 6 * |c + s| + 2 * |c - 3 * s| :=
      abs_U_sum c s
    have hsum_ge : 4 * Real.sqrt 3 ≤ 6 * |c + s| + 2 * |c - 3 * s| := by
      rw [abs_of_nonneg (add_nonneg hc_nn hs_nn)]
      have hsqrt3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      by_cases hcmp : 3 * s ≤ c
      · rw [abs_of_nonneg (sub_nonneg.mpr hcmp)]
        have hval : 6 * (c + s) + 2 * (c - 3 * s) = 8 * c := by ring
        rw [hval]
        have hcsq : 3 ≤ 4 * c ^ 2 := by nlinarith
        have h4c : 3 ≤ (2 * c) ^ 2 := by linarith
        have h2c : Real.sqrt 3 ≤ 2 * c := by nlinarith
        linarith
      · push Not at hcmp
        rw [abs_of_neg (sub_neg.mpr hcmp)]
        have hval : 6 * (c + s) + 2 * -(c - 3 * s) = 4 * (c + 3 * s) := by ring
        rw [hval]
        have hsq : 3 ≤ (c + 3 * s) ^ 2 := by nlinarith
        have hle : Real.sqrt 3 ≤ c + 3 * s := by nlinarith
        linarith
    have he : OMA.S_mo_151893.energy (Upath t) =
        (4 : ℝ) ^ 2 - Real.sqrt (4 : ℝ) * ∑ i, ∑ j, |Upath t i j| := rfl
    rw [he, hsum_eq, show Real.sqrt (4 : ℝ) = 2 by norm_num]
    linarith
