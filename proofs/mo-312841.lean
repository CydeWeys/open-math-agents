import OMAStatements.S_mo_312841

open scoped MatrixOrder ComplexOrder

namespace OMA_mo_312841_aux

private lemma posDef_sqrt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) :
    (CFC.sqrt M).PosDef := by
  have hS_psd : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hS_sq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hS_det_sq : IsUnit ((CFC.sqrt M).det * (CFC.sqrt M).det) := by
    rw [← Matrix.det_mul, hS_sq]
    exact hM_det
  have hS_det : IsUnit (CFC.sqrt M).det := isUnit_of_mul_isUnit_left hS_det_sq
  exact hS_psd.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (CFC.sqrt M)).mpr hS_det)

private lemma posDef_conj_self {n : ℕ} {U B : Matrix (Fin n) (Fin n) ℂ}
    (hU : U.PosDef) (hB : B.PosDef) : (U * B * U).PosDef := by
  have h := (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := B) hU.isUnit).mpr hB
  rwa [Matrix.star_eq_conjTranspose, hU.1.eq] at h

end OMA_mo_312841_aux

theorem OMA.solution : type_of% @OMA.S_mo_312841.main := by
  intro n A B hA hB
  let S := CFC.sqrt A
  have hS_pd : S.PosDef := OMA_mo_312841_aux.posDef_sqrt hA
  have hSinv_pd : S⁻¹.PosDef := hS_pd.inv
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_pd.isUnit
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hSS' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hAA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_det
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_det
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hAinv : A⁻¹ = S⁻¹ * S⁻¹ := by
    calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * ((S * S) * (S⁻¹ * S⁻¹)) := by
          congr 1
          calc (1 : Matrix (Fin n) (Fin n) ℂ) = S * S⁻¹ := hSS.symm
            _ = S * (1 * S⁻¹) := by rw [Matrix.one_mul]
            _ = S * ((S * S⁻¹) * S⁻¹) := by rw [hSS]
            _ = (S * S) * (S⁻¹ * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (A⁻¹ * A) * (S⁻¹ * S⁻¹) := by rw [hS_sq, ← Matrix.mul_assoc A⁻¹ A]
      _ = S⁻¹ * S⁻¹ := by rw [hAA', Matrix.one_mul]
  let C := S⁻¹ * B * S⁻¹
  have hC_pd : C.PosDef := OMA_mo_312841_aux.posDef_conj_self hSinv_pd hB
  let R := CFC.sqrt C
  have hR_pd : R.PosDef := OMA_mo_312841_aux.posDef_sqrt hC_pd
  have hR_sq : R * R = C := CFC.sqrt_mul_sqrt_self C hC_pd.posSemidef.nonneg
  have hgm_pd : (OMA.S_mo_312841.geomMean A B).PosDef :=
    OMA_mo_312841_aux.posDef_conj_self hS_pd hR_pd
  have hgm_eq : OMA.S_mo_312841.geomMean A B * A⁻¹ * OMA.S_mo_312841.geomMean A B = B := by
    change (S * R * S) * A⁻¹ * (S * R * S) = B
    rw [hAinv]
    calc (S * R * S) * (S⁻¹ * S⁻¹) * (S * R * S)
        = S * R * (S * S⁻¹) * (S⁻¹ * S) * R * S := by simp only [Matrix.mul_assoc]
      _ = S * (R * R) * S := by simp only [hSS, hSS', Matrix.mul_one, Matrix.mul_assoc]
      _ = S * (S⁻¹ * B * S⁻¹) * S := by rw [hR_sq]
      _ = (S * S⁻¹) * B * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [hSS, hSS', Matrix.one_mul, Matrix.mul_one]
  refine ⟨hgm_pd, hgm_eq, ?_, ?_⟩
  · intro X hX hXeq
    let Y := S⁻¹ * X * S⁻¹
    have hY_pd : Y.PosDef := OMA_mo_312841_aux.posDef_conj_self hSinv_pd hX
    have hY_sq : Y * Y = C := by
      calc Y * Y = S⁻¹ * X * (S⁻¹ * S⁻¹) * X * S⁻¹ := by simp only [Y, Matrix.mul_assoc]
        _ = S⁻¹ * (X * A⁻¹ * X) * S⁻¹ := by rw [← hAinv]; simp only [Matrix.mul_assoc]
        _ = C := by rw [hXeq]
    have hRY : R = Y := CFC.sqrt_unique hY_sq hY_pd.posSemidef.nonneg
    calc X = (S * S⁻¹) * X * (S⁻¹ * S) := by rw [hSS, hSS', Matrix.one_mul, Matrix.mul_one]
      _ = S * Y * S := by simp only [Y, Matrix.mul_assoc]
      _ = S * R * S := by rw [hRY]
      _ = OMA.S_mo_312841.geomMean A B := rfl
  · intro X hX
    have hX_det : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
    have hXX : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hX_det
    have hXX' : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hX_det
    constructor
    · intro h
      calc X⁻¹ * A * X⁻¹ * B = X⁻¹ * A * X⁻¹ * (X * A⁻¹ * X) := by rw [h]
        _ = X⁻¹ * A * (X⁻¹ * X) * A⁻¹ * X := by simp only [Matrix.mul_assoc]
        _ = X⁻¹ * (A * A⁻¹) * X := by rw [hXX', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = X⁻¹ * X := by rw [hAA, Matrix.mul_one]
        _ = 1 := hXX'
    · intro h
      calc X * A⁻¹ * X = (X * A⁻¹ * X) * 1 := (Matrix.mul_one _).symm
        _ = (X * A⁻¹ * X) * (X⁻¹ * A * X⁻¹ * B) := by rw [h]
        _ = X * A⁻¹ * (X * X⁻¹) * A * X⁻¹ * B := by simp only [Matrix.mul_assoc]
        _ = X * (A⁻¹ * A) * X⁻¹ * B := by rw [hXX, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (X * X⁻¹) * B := by rw [hAA', Matrix.mul_one]
        _ = B := by rw [hXX, Matrix.one_mul]
