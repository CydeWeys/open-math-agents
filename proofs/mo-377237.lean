import OMAStatements.S_mo_377237

open OMA.S_mo_377237

private lemma closedBall_sub_closure_ball_im_ne :
    Metric.closedBall (0 : ℂ) 1 ⊆ closure {w : ℂ | ‖w‖ < 1 ∧ w.im ≠ 0} := by
  intro w₀ hw₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hw₀_le : ‖w₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw₀
  let r : ℝ := min (1 / 2) (ε / 4)
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_eps : r ≤ ε / 4 := min_le_right _ _
  let w₁ : ℂ := ((1 - r : ℝ) : ℂ) * w₀
  have hw₁_norm : ‖w₁‖ ≤ 1 - r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg w₀]
  have hw₁_dist : dist w₁ w₀ ≤ r := by
    rw [dist_eq_norm]
    have hsub : w₁ - w₀ = ((-r : ℝ) : ℂ) * w₀ := by simp [w₁]; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
    nlinarith [norm_nonneg w₀]
  by_cases him : w₁.im ≠ 0
  · refine ⟨w₁, ⟨by linarith, him⟩, ?_⟩
    rw [dist_comm]
    linarith
  · push Not at him
    let w : ℂ := w₁ + ((r / 2 : ℝ) : ℂ) * Complex.I
    have hr_half_norm : ‖((r / 2 : ℝ) : ℂ) * Complex.I‖ = r / 2 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hw_norm : ‖w‖ < 1 := by
      calc ‖w‖ ≤ ‖w₁‖ + ‖((r / 2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = ‖w₁‖ + r / 2 := by rw [hr_half_norm]
        _ ≤ (1 - r) + r / 2 := add_le_add hw₁_norm le_rfl
        _ < 1 := by linarith
    have hw_im : w.im ≠ 0 := by
      simp [w, him]
      linarith
    have hw_dist : dist w w₀ < ε := by
      calc dist w w₀ ≤ dist w w₁ + dist w₁ w₀ := dist_triangle _ _ _
        _ = ‖((r / 2 : ℝ) : ℂ) * Complex.I‖ + dist w₁ w₀ := by
            rw [dist_eq_norm]; simp [w]
        _ = r / 2 + dist w₁ w₀ := by rw [hr_half_norm]
        _ ≤ r / 2 + r := add_le_add le_rfl hw₁_dist
        _ < ε := by linarith
    exact ⟨w, ⟨hw_norm, hw_im⟩, by rw [dist_comm]; exact hw_dist⟩

private lemma quadratic_conjugate_vanishes (w : ℂ) :
    w ^ 2 - (2 * w.re : ℂ) * w + (‖w‖ ^ 2 : ℂ) = 0 := by
  apply Complex.ext
  · have h := Complex.sq_norm w
    rw [Complex.normSq_apply, sq] at h
    simp [sq]
    linarith
  · simp [sq]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_377237.main := by
  refine closedBall_sub_closure_ball_im_ne.trans (closure_minimal ?_ isClosed_closure)
  rintro w ⟨hw_norm, hw_im⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min ε (min (1 - ‖w‖) |w.im|)
  have hδ_pos : 0 < δ := lt_min hε (lt_min (by linarith) (abs_pos.mpr hw_im))
  have hδ_ε : δ ≤ ε := min_le_left _ _
  have hδ_norm : δ ≤ 1 - ‖w‖ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_im : δ ≤ |w.im| := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨k, hk⟩ := exists_nat_gt (7 + 3 / δ ^ 2)
  have hk7 : (7 : ℝ) < k := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hk
  let M : ℤ := 2 * (k : ℤ)
  have hM_ge : (14 : ℝ) ≤ (M : ℝ) := by
    push_cast [M]
    linarith
  have hM_bound : (3 : ℝ) / ((M : ℝ) - 4) < δ ^ 2 := by
    have hk_gt : 3 / δ ^ 2 < (k : ℝ) - 7 := by linarith
    have hM_sub : 3 / δ ^ 2 < (M : ℝ) - 4 := by
      push_cast [M]
      linarith
    rw [div_lt_iff₀ (sq_pos_of_pos hδ_pos)] at hM_sub
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [sq_pos_of_pos hδ_pos]
  let b : ℤ := 2 * ⌊(M : ℝ) * w.re⌋ + 1
  let c : ℤ := -(2 * ⌊(M : ℝ) * ‖w‖ ^ 2 / 2⌋ + 1)
  have hb_err : |(b : ℝ) - 2 * (M : ℝ) * w.re| ≤ 1 := by
    have h1 := Int.floor_le ((M : ℝ) * w.re)
    have h2 := Int.lt_floor_add_one ((M : ℝ) * w.re)
    push_cast [b]
    rw [abs_le]
    constructor <;> linarith
  have hc_err : |(c : ℝ) + (M : ℝ) * ‖w‖ ^ 2| ≤ 1 := by
    have h1 := Int.floor_le ((M : ℝ) * ‖w‖ ^ 2 / 2)
    have h2 := Int.lt_floor_add_one ((M : ℝ) * ‖w‖ ^ 2 / 2)
    push_cast [c]
    rw [abs_le]
    constructor <;> linarith
  have hb_abs : |(b : ℝ)| ≤ 2 * (M : ℝ) + 1 := by
    have hre : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw_norm.le
    calc |(b : ℝ)| = |((b : ℝ) - 2 * (M : ℝ) * w.re) + 2 * (M : ℝ) * w.re| := by ring_nf
      _ ≤ |(b : ℝ) - 2 * (M : ℝ) * w.re| + |2 * (M : ℝ) * w.re| := abs_add_le _ _
      _ ≤ 1 + 2 * (M : ℝ) * |w.re| := by
          gcongr
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
            abs_of_pos (by linarith)]
      _ ≤ 1 + 2 * (M : ℝ) * 1 := by gcongr
      _ = 2 * (M : ℝ) + 1 := by ring
  have hc_abs : |(c : ℝ)| ≤ (M : ℝ) + 1 := by
    have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    calc |(c : ℝ)| = |((c : ℝ) + (M : ℝ) * ‖w‖ ^ 2) - (M : ℝ) * ‖w‖ ^ 2| := by ring_nf
      _ ≤ |(c : ℝ) + (M : ℝ) * ‖w‖ ^ 2| + |(M : ℝ) * ‖w‖ ^ 2| := abs_sub _ _
      _ ≤ 1 + (M : ℝ) * ‖w‖ ^ 2 := by
          gcongr
          rw [abs_mul, abs_of_pos (by linarith), abs_of_nonneg (sq_nonneg _)]
      _ ≤ 1 + (M : ℝ) * 1 := by gcongr
      _ = (M : ℝ) + 1 := by ring
  let P : Polynomial ℤ :=
    Polynomial.X ^ 3 - Polynomial.C M * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c
  have hP_deg_tail : (-Polynomial.C M * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).degree < (Polynomial.X ^ 3 : Polynomial ℤ).degree := by
    compute_degree!
  have hP_eq : P = Polynomial.X ^ 3 +
      (-Polynomial.C M * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) := by
    simp [P]; ring
  have hP_monic : P.Monic := hP_eq ▸ (Polynomial.monic_X_pow 3).add_of_left hP_deg_tail
  have hP_deg : P.natDegree = 3 := by
    rw [hP_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hP_deg_tail]
    compute_degree!
  have hP_mod2 : P.map (Int.castRingHom (ZMod 2)) = Polynomial.X ^ 3 + Polynomial.X + 1 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    have hM2 : (Int.castRingHom (ZMod 2)) M = 0 := by
      change (M : ZMod 2) = 0
      dsimp [M]
      push_cast
      simp [h2]
    have hb2 : (Int.castRingHom (ZMod 2)) b = 1 := by
      change (b : ZMod 2) = 1
      dsimp [b]
      push_cast
      simp [h2]
    have hc2 : (Int.castRingHom (ZMod 2)) c = 1 := by
      change (c : ZMod 2) = 1
      dsimp [c]
      push_cast
      simp [h2]
    simp only [P, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, hM2, hb2, hc2, map_zero, map_one]
    ring
  have h_irr_mod2 : Irreducible (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have hdeg3 : (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 3 := by
        compute_degree!
      rw [hdeg3]
      decide
    · intro x
      rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      fin_cases x <;> decide
  have hP_irr : Irreducible P :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) P hP_monic
      (by rw [hP_mod2]; exact h_irr_mod2)
  have hP_irr_Q : Irreducible (P.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP_monic.isPrimitive).mp hP_irr
  let pR : Polynomial ℝ := P.map (Int.castRingHom ℝ)
  have hpR_eval : ∀ x : ℝ, pR.eval x = x ^ 3 - (M : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) := by
    intro x
    simp [pR, P]
  have h_eval_lo : pR.eval ((M : ℝ) - 3) < 0 := by
    rw [hpR_eval]
    have hb_le : (b : ℝ) ≤ 2 * (M : ℝ) + 1 := (le_abs_self _).trans hb_abs
    have hc_le : (c : ℝ) ≤ (M : ℝ) + 1 := (le_abs_self _).trans hc_abs
    have hm3 : (0 : ℝ) ≤ (M : ℝ) - 3 := by linarith
    have h1 : (b : ℝ) * ((M : ℝ) - 3) ≤ (2 * (M : ℝ) + 1) * ((M : ℝ) - 3) :=
      mul_le_mul_of_nonneg_right hb_le hm3
    nlinarith
  have h_eval_hi : 0 < pR.eval ((M : ℝ) + 3) := by
    rw [hpR_eval]
    have hb_ge : -(2 * (M : ℝ) + 1) ≤ (b : ℝ) := (abs_le.mp hb_abs).1
    have hc_ge : -((M : ℝ) + 1) ≤ (c : ℝ) := (abs_le.mp hc_abs).1
    have hm3 : (0 : ℝ) ≤ (M : ℝ) + 3 := by linarith
    have h1 : -(2 * (M : ℝ) + 1) * ((M : ℝ) + 3) ≤ (b : ℝ) * ((M : ℝ) + 3) :=
      mul_le_mul_of_nonneg_right hb_ge hm3
    nlinarith
  obtain ⟨θ, ⟨hθ_lo, hθ_hi⟩, hθ_eval⟩ :=
    intermediate_value_Ioo (by linarith : (M : ℝ) - 3 ≤ (M : ℝ) + 3)
      pR.continuous.continuousOn ⟨h_eval_lo, h_eval_hi⟩
  have hθ_gt : 1 < θ := by linarith
  have hθ_int : IsIntegral ℤ θ := ⟨P, hP_monic, by
    rw [← Polynomial.eval_map]
    exact hθ_eval⟩
  have hmin_Q : minpoly ℚ θ = P.map (Int.castRingHom ℚ) := by
    refine (minpoly.eq_of_irreducible_of_monic hP_irr_Q ?_ (hP_monic.map _)).symm
    have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
      ext; simp
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
    exact hθ_eval
  have hmin_Z : minpoly ℤ θ = P := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have h := (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ_int).symm
    change Polynomial.map (Int.castRingHom ℚ) (minpoly ℤ θ) = minpoly ℚ θ at h
    rw [h, hmin_Q]
  let pC : Polynomial ℂ := P.map (Int.castRingHom ℂ)
  have hpC_monic : pC.Monic := hP_monic.map _
  have hpC_deg : pC.natDegree = 3 := by
    rw [Polynomial.Monic.natDegree_map hP_monic, hP_deg]
  have hpC_splits : pC.Splits := IsAlgClosed.splits pC
  have hpC_roots_card : pC.roots.card = 3 :=
    hpC_splits.natDegree_eq_card_roots.symm.trans hpC_deg
  have hpC_prod : pC = (pC.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
    simpa [hpC_monic.leadingCoeff] using hpC_splits.eq_prod_roots
  have hθ_root_C : pC.eval (θ : ℂ) = 0 := by
    have h1 : pC.eval (θ : ℂ) = ((pR.eval θ : ℝ) : ℂ) := by
      simp [pC, pR, P]
    dsimp only at hθ_eval
    rw [h1, hθ_eval, Complex.ofReal_zero]
  have hθ_mem : (θ : ℂ) ∈ pC.roots :=
    (Polynomial.mem_roots hpC_monic.ne_zero).mpr hθ_root_C
  let s : Multiset ℂ := pC.roots.erase (θ : ℂ)
  have hs_card : s.card = 2 := by
    rw [Multiset.card_erase_of_mem hθ_mem, hpC_roots_card]
    rfl
  obtain ⟨z₂, z₃, hs_eq⟩ := Multiset.card_eq_two.mp hs_card
  have hroots_eq : pC.roots = (θ : ℂ) ::ₘ {z₂, z₃} := by
    rw [← hs_eq, Multiset.cons_erase hθ_mem]
  have hpC_eval_prod : pC.eval w = (w - (θ : ℂ)) * (w - z₂) * (w - z₃) := by
    conv_lhs => rw [hpC_prod, hroots_eq]
    simp
    ring
  have hpC_w_bound : ‖pC.eval w‖ ≤ 3 := by
    have hw_eval : pC.eval w = w ^ 3 - (M : ℂ) * w ^ 2 + (b : ℂ) * w + (c : ℂ) := by
      simp [pC, P]
    have hdecomp : pC.eval w = w ^ 3 + (((b : ℝ) - 2 * (M : ℝ) * w.re : ℝ) : ℂ) * w +
        (((c : ℝ) + (M : ℝ) * ‖w‖ ^ 2 : ℝ) : ℂ) -
        (M : ℂ) * (w ^ 2 - (2 * w.re : ℂ) * w + (‖w‖ ^ 2 : ℂ)) := by
      rw [hw_eval]
      push_cast
      ring
    rw [hdecomp, quadratic_conjugate_vanishes w, mul_zero, sub_zero]
    calc ‖w ^ 3 + (((b : ℝ) - 2 * (M : ℝ) * w.re : ℝ) : ℂ) * w +
          (((c : ℝ) + (M : ℝ) * ‖w‖ ^ 2 : ℝ) : ℂ)‖
        ≤ ‖w ^ 3‖ + ‖(((b : ℝ) - 2 * (M : ℝ) * w.re : ℝ) : ℂ) * w‖ +
            ‖(((c : ℝ) + (M : ℝ) * ‖w‖ ^ 2 : ℝ) : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖w‖ ^ 3 + |(b : ℝ) - 2 * (M : ℝ) * w.re| * ‖w‖ + |(c : ℝ) + (M : ℝ) * ‖w‖ ^ 2| := by
          rw [norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 ^ 3 + 1 * 1 + 1 := by
          have hw1 : ‖w‖ ≤ 1 := hw_norm.le
          gcongr
      _ = 3 := by norm_num
  have hθ_dist : (M : ℝ) - 4 < ‖w - (θ : ℂ)‖ := by
    have h1 : ‖(θ : ℂ)‖ - ‖w‖ ≤ ‖w - (θ : ℂ)‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    have h2 : ‖(θ : ℂ)‖ = θ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hz_prod : ‖w - z₂‖ * ‖w - z₃‖ < δ ^ 2 := by
    have hpos : 0 < ‖w - (θ : ℂ)‖ := by linarith
    have hmul : ‖w - (θ : ℂ)‖ * (‖w - z₂‖ * ‖w - z₃‖) = ‖pC.eval w‖ := by
      rw [hpC_eval_prod, norm_mul, norm_mul, mul_assoc]
    have hle : ‖w - z₂‖ * ‖w - z₃‖ ≤ 3 / ((M : ℝ) - 4) := by
      rw [le_div_iff₀ (by linarith)]
      calc (‖w - z₂‖ * ‖w - z₃‖) * ((M : ℝ) - 4)
          ≤ (‖w - z₂‖ * ‖w - z₃‖) * ‖w - (θ : ℂ)‖ := by gcongr
        _ = ‖pC.eval w‖ := by rw [mul_comm]; exact hmul
        _ ≤ 3 := hpC_w_bound
    exact hle.trans_lt hM_bound
  have hz_or : ‖w - z₂‖ < δ ∨ ‖w - z₃‖ < δ := by
    by_contra h
    push Not at h
    have : δ ^ 2 ≤ ‖w - z₂‖ * ‖w - z₃‖ := by nlinarith
    linarith
  obtain ⟨z, hz_mem, hz_dist⟩ : ∃ z ∈ pC.roots, ‖w - z‖ < δ := by
    rcases hz_or with h2 | h3
    · exact ⟨z₂, hroots_eq ▸ Multiset.mem_cons_of_mem (by simp), h2⟩
    · exact ⟨z₃, hroots_eq ▸ Multiset.mem_cons_of_mem (by simp), h3⟩
  have hz_root : pC.eval z = 0 := (Polynomial.mem_roots hpC_monic.ne_zero).mp hz_mem
  have hz_norm : ‖z‖ < 1 := by
    calc ‖z‖ = ‖w - (w - z)‖ := by ring_nf
      _ ≤ ‖w‖ + ‖w - z‖ := norm_sub_le _ _
      _ < ‖w‖ + δ := by gcongr
      _ ≤ 1 := by linarith
  have hz_im : z.im ≠ 0 := by
    intro hzim
    have him_le : |w.im| ≤ ‖w - z‖ := by
      have : (w - z).im = w.im := by simp [hzim]
      rw [← this]
      exact Complex.abs_im_le_norm _
    linarith
  have hstar_root : pC.eval (star z) = 0 := by
    have h1 : pC.eval (star z) = star (pC.eval z) := by
      simp [pC, P]
    rw [h1, hz_root, star_zero]
  have hstar_mem : star z ∈ pC.roots :=
    (Polynomial.mem_roots hpC_monic.ne_zero).mpr hstar_root
  have hne1 : (θ : ℂ) ≠ z := fun h => hz_im (by simp [← h])
  have hne2 : (θ : ℂ) ≠ star z := fun h => hz_im (by
    have := congrArg Complex.im h
    simp at this
    exact this)
  have hne3 : z ≠ star z := fun h => hz_im (by
    have := congrArg Complex.im h
    simp at this
    linarith)
  let S : Finset ℂ := {(θ : ℂ), z, star z}
  have hS_card : S.card = 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr hne3
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne1, hne2⟩
  have hS_sub : S ⊆ pC.roots.toFinset := by
    intro a ha
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Multiset.mem_toFinset]
    rcases ha with rfl | rfl | rfl
    · exact hθ_mem
    · exact hz_mem
    · exact hstar_mem
  have hroots_finset : pC.roots.toFinset = S := by
    refine (Finset.eq_of_subset_of_card_le hS_sub ?_).symm
    rw [hS_card]
    exact (Multiset.toFinset_card_le _).trans hpC_roots_card.le
  have hθ_pisot : IsPisot θ := by
    refine ⟨hθ_int, hθ_gt, fun z' hz'_eval hz'_ne => ?_⟩
    have hz'_root : pC.eval z' = 0 := by
      rw [hmin_Z] at hz'_eval
      simpa [pC, Polynomial.aeval_def, Polynomial.eval_map] using hz'_eval
    have hz'_mem : z' ∈ pC.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpC_monic.ne_zero).mpr hz'_root)
    rw [hroots_finset] at hz'_mem
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz'_mem
    rcases hz'_mem with rfl | rfl | rfl
    · exact absurd rfl hz'_ne
    · exact hz_norm
    · simpa [Complex.norm_conj] using hz_norm
  refine ⟨z, ⟨θ, hθ_pisot, ?_, hne1.symm⟩, ?_⟩
  · rw [hmin_Z]
    simpa [pC, Polynomial.aeval_def, Polynomial.eval_map] using hz_root
  · rw [dist_eq_norm]
    exact hz_dist.trans_le hδ_ε
