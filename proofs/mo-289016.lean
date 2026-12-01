import OMAStatements.S_mo_289016

open OMA.S_mo_289016

theorem OMA.solution : type_of% @OMA.S_mo_289016.main := by
  intro h
  let p : ℂ →L[ℂ] ℂ := 1
  let Y : ℂ →L[ℂ] ℂ := (Real.sqrt 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  have hp0 : p ≠ 0 := one_ne_zero
  have hp_star : star p = p := star_one (ℂ →L[ℂ] ℂ)
  have hp_sq : p * p = p := mul_one p
  have hY : star Y * Y = 1 + p := by
    change star ((Real.sqrt 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) * ((Real.sqrt 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) =
      1 + (1 : ℂ →L[ℂ] ℂ)
    rw [star_smul, star_one, smul_mul_smul_comm, mul_one]
    have hsq : star (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [hsq]
    refine ContinuousLinearMap.ext fun x => ?_
    simp [smul_eq_mul]
    ring
  obtain ⟨S, hS_shift, ⟨e⟩⟩ := h ℂ Y p hp0 hp_star hp_sq hY
  have h_comm : ∀ a b : StarAlgebra.elemental ℂ Y, a * b = b * a := by
    intro a b
    ext1
    refine ContinuousLinearMap.ext fun x => ?_
    have ha : ∀ z : ℂ, (a : ℂ →L[ℂ] ℂ) z = (a : ℂ →L[ℂ] ℂ) 1 * z := fun z => by
      simpa [smul_eq_mul, mul_comm] using map_smul (a : ℂ →L[ℂ] ℂ) z 1
    have hb : ∀ z : ℂ, (b : ℂ →L[ℂ] ℂ) z = (b : ℂ →L[ℂ] ℂ) 1 * z := fun z => by
      simpa [smul_eq_mul, mul_comm] using map_smul (b : ℂ →L[ℂ] ℂ) z 1
    change (a : ℂ →L[ℂ] ℂ) ((b : ℂ →L[ℂ] ℂ) x) = (b : ℂ →L[ℂ] ℂ) ((a : ℂ →L[ℂ] ℂ) x)
    rw [hb x, ha ((b : ℂ →L[ℂ] ℂ) 1 * x), ha x, hb ((a : ℂ →L[ℂ] ℂ) 1 * x)]
    ring
  let sEl : StarAlgebra.elemental ℂ S := ⟨S, StarAlgebra.elemental.self_mem ℂ S⟩
  let sStarEl : StarAlgebra.elemental ℂ S := ⟨star S, StarAlgebra.elemental.star_self_mem ℂ S⟩
  have hs_comm : sEl * sStarEl = sStarEl * sEl := by
    apply e.symm.injective
    rw [e.symm.map_mul, e.symm.map_mul]
    exact h_comm (e.symm sEl) (e.symm sStarEl)
  have hs_clm : S * star S = star S * S := congrArg Subtype.val hs_comm
  let e0 : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have h_lhs : @inner ℂ _ _ e0 ((S * star S) e0) = 0 := by
    have h0 : ((S * star S) e0) 0 = 0 := (hS_shift (star S e0)).1
    have hinner : ∀ v : lp (fun _ : ℕ => ℂ) 2, @inner ℂ _ _ e0 v = v 0 := fun v => by
      simp [e0, lp.inner_single_left]
    rw [hinner, h0]
  have h_rhs : @inner ℂ _ _ e0 ((star S * S) e0) = @inner ℂ _ _ (S e0) (S e0) := by
    change @inner ℂ _ _ e0 ((star S) (S e0)) = @inner ℂ _ _ (S e0) (S e0)
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_right S e0 (S e0)
  have h_eq : @inner ℂ _ _ (S e0) (S e0) = 0 := by
    rw [← h_rhs, ← hs_clm, h_lhs]
  have h_Se0_ne : S e0 ≠ 0 := by
    intro h0
    have h1 : (S e0) 1 = e0 0 := (hS_shift e0).2 0
    rw [h0] at h1
    simp [e0] at h1
  exact h_Se0_ne (inner_self_eq_zero.mp h_eq)
