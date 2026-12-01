import OMAStatements.S_mo_430216

open OMA.S_mo_430216
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_430216.main := by
  intro E _ _ _ R k r hR hk hS U V Vpp hU hV hVpp
  refine ⟨by rw [hVpp, norm_neg], ?_⟩
  rcases hR with ⟨h1, h2, h3, _⟩
  let W := R V U U
  change ‖W‖ ≤ k * r ^ 2
  have hB_symm : ∀ x y : E, ⟪R x U U, y⟫_ℝ = ⟪R y U U, x⟫_ℝ := fun x y => by
    calc ⟪R x U U, y⟫_ℝ
        = ⟪R U y x, U⟫_ℝ := h3 x U U y
      _ = -⟪R U y U, x⟫_ℝ := h2 U y x U
      _ = -⟪-R y U U, x⟫_ℝ := by rw [h1 U y U]
      _ = ⟪R y U U, x⟫_ℝ := by rw [inner_neg_left, neg_neg]
  have hB_bound : ∀ x : E, 0 ≤ ⟪R x U U, x⟫_ℝ ∧ ⟪R x U U, x⟫_ℝ ≤ k * ‖U‖ ^ 2 * ‖x‖ ^ 2 := by
    intro x
    obtain ⟨h0, h1⟩ := hS x U
    refine ⟨h0, le_trans h1 ?_⟩
    have hsq : 0 ≤ ⟪x, U⟫_ℝ ^ 2 := sq_nonneg _
    nlinarith
  have hB_quad : ∀ t : ℝ,
      0 ≤ ⟪R V U U, V⟫_ℝ + 2 * t * ⟪R V U U, W⟫_ℝ + t ^ 2 * ⟪R W U U, W⟫_ℝ := by
    intro t
    have h0 := (hB_bound (V + t • W)).1
    have h_expand : ⟪R (V + t • W) U U, V + t • W⟫_ℝ =
        ⟪R V U U, V⟫_ℝ + 2 * t * ⟪R V U U, W⟫_ℝ + t ^ 2 * ⟪R W U U, W⟫_ℝ := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial]
      rw [hB_symm W V]
      ring
    linarith
  have hCS : ⟪R V U U, W⟫_ℝ ^ 2 ≤ ⟪R V U U, V⟫_ℝ * ⟪R W U U, W⟫_ℝ := by
    set a := ⟪R V U U, V⟫_ℝ
    set b := ⟪R V U U, W⟫_ℝ
    set c := ⟪R W U U, W⟫_ℝ
    have hc0 : 0 ≤ c := (hB_bound W).1
    rcases eq_or_lt_of_le hc0 with hc_eq | hc_pos
    · have hb0 : b = 0 := by
        by_contra hb
        have hneg := hB_quad (-(a + 1) / (2 * b))
        have hcalc : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * c = -1 := by
          rw [← hc_eq]
          field_simp [hb]
          ring
        linarith
      rw [hb0, ← hc_eq]
      norm_num
    · have hquad := hB_quad (-b / c)
      have hcalc : c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) = a * c - b ^ 2 := by
        field_simp [hc_pos.ne']
        ring
      have hnonneg : 0 ≤ a * c - b ^ 2 := by
        rw [← hcalc]
        exact mul_nonneg hc0 hquad
      linarith
  have hWW : ⟪R V U U, W⟫_ℝ = ‖W‖ ^ 2 := by
    change ⟪W, W⟫_ℝ = ‖W‖ ^ 2
    exact real_inner_self_eq_norm_sq W
  rw [hWW] at hCS
  have hV_bd := hB_bound V
  have hW_bd := hB_bound W
  have hprod : ⟪R V U U, V⟫_ℝ * ⟪R W U U, W⟫_ℝ ≤ (k * ‖U‖ ^ 2 * ‖V‖ ^ 2) * (k * ‖U‖ ^ 2 * ‖W‖ ^ 2) :=
    mul_le_mul hV_bd.2 hW_bd.2 hW_bd.1 (by positivity)
  have hW4 : ‖W‖ ^ 4 ≤ (k * ‖U‖ ^ 2) ^ 2 * ‖V‖ ^ 2 * ‖W‖ ^ 2 := by
    calc ‖W‖ ^ 4 = (‖W‖ ^ 2) ^ 2 := by ring
      _ ≤ ⟪R V U U, V⟫_ℝ * ⟪R W U U, W⟫_ℝ := hCS
      _ ≤ (k * ‖U‖ ^ 2 * ‖V‖ ^ 2) * (k * ‖U‖ ^ 2 * ‖W‖ ^ 2) := hprod
      _ = (k * ‖U‖ ^ 2) ^ 2 * ‖V‖ ^ 2 * ‖W‖ ^ 2 := by ring
  rcases eq_or_lt_of_le (norm_nonneg W) with hW0 | hWpos
  · rw [← hW0]
    positivity
  · have hW2_pos : 0 < ‖W‖ ^ 2 := sq_pos_of_pos hWpos
    have hW2 : ‖W‖ ^ 2 ≤ (k * ‖U‖ ^ 2) ^ 2 * ‖V‖ ^ 2 := by
      nlinarith
    have hV2 : ‖V‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg V]
    have hU2 : ‖U‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg U]
    have hkU : 0 ≤ k * ‖U‖ ^ 2 := by positivity
    have hkr : 0 ≤ k * r ^ 2 := by positivity
    have hW2_kr : ‖W‖ ^ 2 ≤ (k * r ^ 2) ^ 2 := by
      calc ‖W‖ ^ 2 ≤ (k * ‖U‖ ^ 2) ^ 2 * ‖V‖ ^ 2 := hW2
        _ ≤ (k * ‖U‖ ^ 2) ^ 2 * 1 := mul_le_mul_of_nonneg_left hV2 (sq_nonneg _)
        _ = (k * ‖U‖ ^ 2) ^ 2 := mul_one _
        _ ≤ (k * r ^ 2) ^ 2 := by gcongr
    nlinarith
