import OMAStatements.S_mo_490048

open MeasureTheory Filter Metric Set
open scoped Classical ContDiff ENNReal NNReal Convolution Topology

namespace OMA_mo_490048_aux

open OMA.S_mo_490048

private def toS1 (x₀ x₁ : ℝ) : Space 1 := WithLp.toLp 2 ![x₀, x₁]

@[simp]
private lemma toS1_zero (x₀ x₁ : ℝ) : toS1 x₀ x₁ 0 = x₀ := rfl

@[simp]
private lemma toS1_one (x₀ x₁ : ℝ) : toS1 x₀ x₁ 1 = x₁ := rfl

private def coordCLM (i : Fin 2) : Space 1 →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun x => x i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    cont := PiLp.continuous_apply 2 _ i }

private lemma norm_sq_space1 (x : Space 1) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private def Ω : Set (Space 1) :=
  {x : Space 1 | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}

private lemma isOpen_Ω : IsOpen Ω := by
  have hc0 : Continuous fun x : Space 1 => x 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun x : Space 1 => x 1 := PiLp.continuous_apply 2 _ 1
  have h1 : IsOpen {x : Space 1 | 0 < x 0} := isOpen_lt continuous_const hc0
  have h2 : IsOpen {x : Space 1 | x 0 < 1} := isOpen_lt hc0 continuous_const
  have h3 : IsOpen {x : Space 1 | 0 < x 1} := isOpen_lt continuous_const hc1
  have h4 : IsOpen {x : Space 1 | x 1 < 1} := isOpen_lt hc1 continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private lemma isConnected_Ω : IsConnected Ω := by
  refine Convex.isConnected ?_ ⟨toS1 (1 / 2) (1 / 2), by norm_num [Ω]⟩
  intro x hx y hy a b ha hb hab
  simp only [Ω, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  have hc0 := convex_Ioo (0 : ℝ) 1 ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ ha hb hab
  have hc1 := convex_Ioo (0 : ℝ) 1 ⟨hx.2.2.1, hx.2.2.2⟩ ⟨hy.2.2.1, hy.2.2.2⟩ ha hb hab
  simp only [Set.mem_Ioo, smul_eq_mul] at hc0 hc1
  exact ⟨hc0.1, hc0.2, hc1.1, hc1.2⟩

private lemma isBounded_Ω : Bornology.IsBounded Ω := by
  refine (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : Space 1) 2)).subset fun x hx => ?_
  simp only [Ω, Set.mem_ofPred_eq] at hx
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by
    rw [norm_sq_space1]
    nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  nlinarith [norm_nonneg x]

private lemma closure_Ω_subset :
    closure Ω ⊆ {x : Space 1 | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  refine closure_minimal (fun x hx => ?_) ?_
  · simp only [Ω, Set.mem_ofPred_eq] at hx
    exact ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩
  · have hc0 : Continuous fun x : Space 1 => x 0 := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous fun x : Space 1 => x 1 := PiLp.continuous_apply 2 _ 1
    exact (isClosed_le continuous_const hc0).inter
      ((isClosed_le hc0 continuous_const).inter
        ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const)))

private noncomputable def coordSignedPerm (swap : Bool) (s0 s1 : ℝ)
    (hs0 : s0 ^ 2 = 1) (hs1 : s1 ^ 2 = 1) : Space 1 ≃ₗᵢ[ℝ] Space 1 :=
  { toLinearEquiv :=
      { toFun := fun x => if swap then toS1 (s0 * x 1) (s1 * x 0) else toS1 (s0 * x 0) (s1 * x 1)
        map_add' := fun x y => by
          cases swap <;> ext i <;> fin_cases i <;> simp [toS1] <;> ring
        map_smul' := fun c x => by
          cases swap <;> ext i <;> fin_cases i <;> simp [toS1] <;> ring
        invFun := fun z => if swap then toS1 (s1 * z 1) (s0 * z 0) else toS1 (s0 * z 0) (s1 * z 1)
        left_inv := fun x => by
          cases swap <;> ext i <;> fin_cases i
          · change s0 * (s0 * x 0) = x 0; rw [← mul_assoc, ← sq, hs0, one_mul]
          · change s1 * (s1 * x 1) = x 1; rw [← mul_assoc, ← sq, hs1, one_mul]
          · change s1 * (s1 * x 0) = x 0; rw [← mul_assoc, ← sq, hs1, one_mul]
          · change s0 * (s0 * x 1) = x 1; rw [← mul_assoc, ← sq, hs0, one_mul]
        right_inv := fun z => by
          cases swap <;> ext i <;> fin_cases i
          · change s0 * (s0 * z 0) = z 0; rw [← mul_assoc, ← sq, hs0, one_mul]
          · change s1 * (s1 * z 1) = z 1; rw [← mul_assoc, ← sq, hs1, one_mul]
          · change s0 * (s0 * z 0) = z 0; rw [← mul_assoc, ← sq, hs0, one_mul]
          · change s1 * (s1 * z 1) = z 1; rw [← mul_assoc, ← sq, hs1, one_mul] }
    norm_map' := fun x => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_space1, norm_sq_space1]
      cases swap
      · change (s0 * x 0) ^ 2 + (s1 * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
        rw [mul_pow, mul_pow, hs0, hs1]; ring
      · change (s0 * x 1) ^ 2 + (s1 * x 0) ^ 2 = x 0 ^ 2 + x 1 ^ 2
        rw [mul_pow, mul_pow, hs0, hs1]; ring }

private noncomputable def cornerLinear (s0 s1 : ℝ) (hs0 : s0 ^ 2 = 1) (hs1 : s1 ^ 2 = 1) :
    Space 1 ≃ₗᵢ[ℝ] Space 1 :=
  let L : Space 1 →ₗ[ℝ] Space 1 :=
    { toFun := fun x =>
        toS1 ((s0 * x 0 - s1 * x 1) / √2) (-(s0 * x 0 + s1 * x 1) / √2)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [toS1] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [toS1] <;> ring }
  let L_inv : Space 1 →ₗ[ℝ] Space 1 :=
    { toFun := fun z =>
        toS1 (s0 * (z 0 - z 1) / √2) (-s1 * (z 0 + z 1) / √2)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [toS1] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [toS1] <;> ring }
  { toLinearEquiv :=
      { L with
        invFun := L_inv
        left_inv := fun x => by
          have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          ext i; fin_cases i
          · change s0 * (((s0 * x 0 - s1 * x 1) / √2) - (-(s0 * x 0 + s1 * x 1) / √2)) / √2 = x 0
            calc s0 * (((s0 * x 0 - s1 * x 1) / √2) - (-(s0 * x 0 + s1 * x 1) / √2)) / √2
                = s0 ^ 2 * x 0 * (2 / (√2) ^ 2) := by ring
              _ = 1 * x 0 * (2 / 2) := by rw [hs0, h2]
              _ = x 0 := by ring
          · change -s1 * (((s0 * x 0 - s1 * x 1) / √2) + (-(s0 * x 0 + s1 * x 1) / √2)) / √2 = x 1
            calc -s1 * (((s0 * x 0 - s1 * x 1) / √2) + (-(s0 * x 0 + s1 * x 1) / √2)) / √2
                = s1 ^ 2 * x 1 * (2 / (√2) ^ 2) := by ring
              _ = 1 * x 1 * (2 / 2) := by rw [hs1, h2]
              _ = x 1 := by ring
        right_inv := fun z => by
          have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          ext i; fin_cases i
          · change (s0 * (s0 * (z 0 - z 1) / √2) - s1 * (-s1 * (z 0 + z 1) / √2)) / √2 = z 0
            calc (s0 * (s0 * (z 0 - z 1) / √2) - s1 * (-s1 * (z 0 + z 1) / √2)) / √2
                = (s0 ^ 2 * (z 0 - z 1) + s1 ^ 2 * (z 0 + z 1)) / (√2) ^ 2 := by ring
              _ = (1 * (z 0 - z 1) + 1 * (z 0 + z 1)) / 2 := by rw [hs0, hs1, h2]
              _ = z 0 := by ring
          · change -(s0 * (s0 * (z 0 - z 1) / √2) + s1 * (-s1 * (z 0 + z 1) / √2)) / √2 = z 1
            calc -(s0 * (s0 * (z 0 - z 1) / √2) + s1 * (-s1 * (z 0 + z 1) / √2)) / √2
                = (s1 ^ 2 * (z 0 + z 1) - s0 ^ 2 * (z 0 - z 1)) / (√2) ^ 2 := by ring
              _ = (1 * (z 0 + z 1) - 1 * (z 0 - z 1)) / 2 := by rw [hs0, hs1, h2]
              _ = z 1 := by ring }
    norm_map' := fun x => by
      have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_space1, norm_sq_space1]
      change ((s0 * x 0 - s1 * x 1) / √2) ^ 2 + (-(s0 * x 0 + s1 * x 1) / √2) ^ 2 = x 0 ^ 2 + x 1 ^ 2
      have hcalc : ((s0 * x 0 - s1 * x 1) / √2) ^ 2 + (-(s0 * x 0 + s1 * x 1) / √2) ^ 2 =
          (s0 ^ 2 * x 0 ^ 2 + s1 ^ 2 * x 1 ^ 2) * (2 / (√2) ^ 2) := by ring
      rw [hcalc, h2, hs0, hs1]
      ring }

private lemma coord_diff_le_dist (x y : Space 1) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  have h1 : |x i - y i| = ‖(x - y) i‖ := by simp [Real.norm_eq_abs]
  rw [h1, dist_eq_norm]
  exact PiLp.norm_apply_le (x - y) i

private lemma hasLipschitzBoundary_Ω : HasLipschitzBoundary Ω := by
  intro y hy
  have hy_cl : y ∈ closure Ω := hy.1
  have hy_nint : y ∉ interior Ω := hy.2
  rw [isOpen_Ω.interior_eq] at hy_nint
  have hy_box := closure_Ω_subset hy_cl
  simp only [Set.mem_ofPred_eq] at hy_box
  rcases hy_box with ⟨hy0_ge, hy0_le, hy1_ge, hy1_le⟩
  have hbd : y 0 = 0 ∨ y 0 = 1 ∨ y 1 = 0 ∨ y 1 = 1 := by
    by_contra hnone
    push Not at hnone
    exact hy_nint ⟨lt_of_le_of_ne hy0_ge (Ne.symm hnone.1),
      lt_of_le_of_ne hy0_le hnone.2.1,
      lt_of_le_of_ne hy1_ge (Ne.symm hnone.2.2.1),
      lt_of_le_of_ne hy1_le hnone.2.2.2⟩
  let corner_helper : ∀ (c0 c1 s0 s1 : ℝ), s0 ^ 2 = 1 → s1 ^ 2 = 1 →
      (c0 = 0 ∧ s0 = 1 ∨ c0 = 1 ∧ s0 = -1) → (c1 = 0 ∧ s1 = 1 ∨ c1 = 1 ∧ s1 = -1) →
      y = toS1 c0 c1 →
      ∃ (r : ℝ) (chart : AffineIsometryEquiv ℝ (Space 1) (Space 1))
        (L : ℝ≥0) (h : EuclideanSpace ℝ (Fin 1) → ℝ),
        0 < r ∧ LipschitzWith L h ∧
          ∀ x ∈ Metric.ball y r, x ∈ Ω ↔
            chart x (Fin.last 1) < h (WithLp.toLp 2 fun i => chart x i.castSucc) := by
    intro c0 c1 s0 s1 hs0 hs1 hc0 hc1 hy_eq
    let c := toS1 c0 c1
    let Liso := cornerLinear s0 s1 hs0 hs1
    let chart : AffineIsometryEquiv ℝ (Space 1) (Space 1) :=
      AffineIsometryEquiv.mk'
        (fun x => Liso (x - c))
        Liso
        c
        (fun x => by simp [vsub_eq_sub, vadd_eq_add])
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun t => -|t 0|
    refine ⟨1 / 2, chart, 1, h, by norm_num, ?_, ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun t u => ?_
      simp only [NNReal.coe_one, one_mul, h, Real.dist_eq, neg_sub_neg]
      calc abs (|u 0| - |t 0|) ≤ |u 0 - t 0| := abs_abs_sub_abs_le_abs_sub _ _
        _ = dist (u 0) (t 0) := (Real.dist_eq _ _).symm
        _ = dist (t 0) (u 0) := dist_comm _ _
        _ ≤ dist t u := by
            rw [dist_eq_norm, dist_eq_norm]
            exact PiLp.norm_apply_le (t - u) 0
    · intro x hx
      have hxy : dist x (toS1 c0 c1) < 1 / 2 := hy_eq ▸ mem_ball.mp hx
      have hx0_dist : |x 0 - c0| < 1 / 2 := by
        have hcd := coord_diff_le_dist x y 0
        rw [hy_eq] at hcd
        exact lt_of_le_of_lt hcd hxy
      have hx1_dist : |x 1 - c1| < 1 / 2 := by
        have hcd := coord_diff_le_dist x y 1
        rw [hy_eq] at hcd
        exact lt_of_le_of_lt hcd hxy
      have hx_box : (0 < x 0 ∧ x 0 < 1) ↔ 0 < s0 * (x 0 - c0) := by
        rcases abs_lt.mp hx0_dist with ⟨hlo, hhi⟩
        rcases hc0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> intro hxx
        · linarith
        · exact ⟨by linarith, by linarith⟩
        · linarith
        · exact ⟨by linarith, by linarith⟩
      have hy_box' : (0 < x 1 ∧ x 1 < 1) ↔ 0 < s1 * (x 1 - c1) := by
        rcases abs_lt.mp hx1_dist with ⟨hlo, hhi⟩
        rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> intro hxx
        · linarith
        · exact ⟨by linarith, by linarith⟩
        · linarith
        · exact ⟨by linarith, by linarith⟩
      have hchart_val : chart x (Fin.last 1) < h (WithLp.toLp 2 fun i => chart x i.castSucc) ↔
          0 < s0 * (x 0 - c0) ∧ 0 < s1 * (x 1 - c1) := by
        change (Liso (x - c)) 1 < -|(Liso (x - c)) 0| ↔ _
        have h0 : (Liso (x - c)) 0 = (s0 * (x 0 - c0) - s1 * (x 1 - c1)) / √2 := rfl
        have h1 : (Liso (x - c)) 1 = -(s0 * (x 0 - c0) + s1 * (x 1 - c1)) / √2 := rfl
        rw [h0, h1]
        have hs2 : (0 : ℝ) < √2 := by positivity
        rw [abs_div, abs_of_pos hs2]
        have hmul : -((s0 * (x 0 - c0) + s1 * (x 1 - c1)) / √2) <
            -(|s0 * (x 0 - c0) - s1 * (x 1 - c1)| / √2) ↔
            |s0 * (x 0 - c0) - s1 * (x 1 - c1)| < s0 * (x 0 - c0) + s1 * (x 1 - c1) := by
          constructor <;> intro hh
          · have hh' := mul_lt_mul_of_pos_right hh hs2
            field_simp at hh'
            linarith
          · rw [neg_lt_neg_iff, div_lt_div_iff_of_pos_right hs2]
            exact hh
        rw [neg_div, hmul, abs_lt]
        constructor <;> intro hh <;> constructor <;> linarith
      simp only [Ω, Set.mem_ofPred_eq]
      rw [← @and_assoc (0 < x 0), hx_box, hy_box', ← hchart_val]
  by_cases hy0_open : 0 < y 0 ∧ y 0 < 1
  · let r := min (min (y 0) (1 - y 0)) (1 / 2)
    have hr : 0 < r := lt_min (lt_min hy0_open.1 (sub_pos.mpr hy0_open.2)) (by norm_num)
    rcases hbd with h0 | h0 | h1 | h1
    · exfalso; linarith
    · exfalso; linarith
    · refine ⟨r, (coordSignedPerm false 1 (-1) (by norm_num) (by norm_num)).toAffineIsometryEquiv,
        0, fun _ => 0, hr, LipschitzWith.const 0, fun x hx => ?_⟩
      have hx0 : 0 < x 0 ∧ x 0 < 1 := by
        have hcd := coord_diff_le_dist x y 0
        have hd : dist x y < r := mem_ball.mp hx
        have hle1 : r ≤ y 0 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hle2 : r ≤ 1 - y 0 := le_trans (min_le_left _ _) (min_le_right _ _)
        rcases abs_lt.mp (lt_of_le_of_lt hcd hd) with ⟨hlo, hhi⟩
        exact ⟨by linarith, by linarith⟩
      have hx1_lt : x 1 < 1 := by
        have hcd := coord_diff_le_dist x y 1
        have hd : dist x y < r := mem_ball.mp hx
        have hle3 : r ≤ 1 / 2 := min_le_right _ _
        rw [h1] at hcd
        rcases abs_lt.mp (lt_of_le_of_lt hcd hd) with ⟨_, hhi⟩
        linarith
      simp only [Ω, Set.mem_ofPred_eq, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
        coordSignedPerm, Fin.last, Fin.isValue]
      change (0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1) ↔ -1 * x 1 < 0
      constructor <;> intro hh
      · linarith
      · exact ⟨hx0.1, hx0.2, by linarith, hx1_lt⟩
    · refine ⟨r, (coordSignedPerm false 1 1 (by norm_num) (by norm_num)).toAffineIsometryEquiv,
        0, fun _ => 1, hr, LipschitzWith.const 1, fun x hx => ?_⟩
      have hx0 : 0 < x 0 ∧ x 0 < 1 := by
        have hcd := coord_diff_le_dist x y 0
        have hd : dist x y < r := mem_ball.mp hx
        have hle1 : r ≤ y 0 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hle2 : r ≤ 1 - y 0 := le_trans (min_le_left _ _) (min_le_right _ _)
        rcases abs_lt.mp (lt_of_le_of_lt hcd hd) with ⟨hlo, hhi⟩
        exact ⟨by linarith, by linarith⟩
      have hx1_gt : 0 < x 1 := by
        have hcd := coord_diff_le_dist x y 1
        have hd : dist x y < r := mem_ball.mp hx
        have hle3 : r ≤ 1 / 2 := min_le_right _ _
        rw [h1] at hcd
        rcases abs_lt.mp (lt_of_le_of_lt hcd hd) with ⟨hlo, _⟩
        linarith
      simp only [Ω, Set.mem_ofPred_eq, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
        coordSignedPerm, Fin.last, Fin.isValue]
      change (0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1) ↔ 1 * x 1 < 1
      constructor <;> intro hh
      · linarith
      · exact ⟨hx0.1, hx0.2, hx1_gt, by linarith⟩
  · have hy0_end : y 0 = 0 ∨ y 0 = 1 := by
      push Not at hy0_open
      rcases eq_or_lt_of_le hy0_ge with h0 | h0
      · exact Or.inl h0.symm
      · exact Or.inr (le_antisymm hy0_le (hy0_open h0))
    by_cases hy1_open : 0 < y 1 ∧ y 1 < 1
    · let r := min (min (y 1) (1 - y 1)) (1 / 2)
      have hr : 0 < r := lt_min (lt_min hy1_open.1 (sub_pos.mpr hy1_open.2)) (by norm_num)
      rcases hy0_end with h0 | h0
      · refine ⟨r, (coordSignedPerm true 1 (-1) (by norm_num) (by norm_num)).toAffineIsometryEquiv,
          0, fun _ => 0, hr, LipschitzWith.const 0, fun x hx => ?_⟩
        have hx1 : 0 < x 1 ∧ x 1 < 1 := by
          have hcd := coord_diff_le_dist x y 1
          have hd : dist x y < r := mem_ball.mp hx
          have hle1 : r ≤ y 1 := le_trans (min_le_left _ _) (min_le_left _ _)
          have hle2 : r ≤ 1 - y 1 := le_trans (min_le_left _ _) (min_le_right _ _)
          rcases abs_lt.mp (lt_of_le_of_lt hcd hd) with ⟨hlo, hhi⟩
          exact ⟨by linarith, by linarith⟩
        have hx0_lt : x 0 < 1 := by
          have hcd := coord_diff_le_dist x y 0
          have hd : dist x y < r := mem_ball.mp hx
          have hle3 : r ≤ 1 / 2 := min_le_right _ _
          rw [h0] at hcd
          rcases abs_lt.mp (lt_of_le_of_lt hcd hd) with ⟨_, hhi⟩
          linarith
        simp only [Ω, Set.mem_ofPred_eq, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
          coordSignedPerm, Fin.last, Fin.isValue]
        change (0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1) ↔ -1 * x 0 < 0
        constructor <;> intro hh
        · linarith
        · exact ⟨by linarith, hx0_lt, hx1.1, hx1.2⟩
      · refine ⟨r, (coordSignedPerm true 1 1 (by norm_num) (by norm_num)).toAffineIsometryEquiv,
          0, fun _ => 1, hr, LipschitzWith.const 1, fun x hx => ?_⟩
        have hx1 : 0 < x 1 ∧ x 1 < 1 := by
          have hcd := coord_diff_le_dist x y 1
          have hd : dist x y < r := mem_ball.mp hx
          have hle1 : r ≤ y 1 := le_trans (min_le_left _ _) (min_le_left _ _)
          have hle2 : r ≤ 1 - y 1 := le_trans (min_le_left _ _) (min_le_right _ _)
          rcases abs_lt.mp (lt_of_le_of_lt hcd hd) with ⟨hlo, hhi⟩
          exact ⟨by linarith, by linarith⟩
        have hx0_gt : 0 < x 0 := by
          have hcd := coord_diff_le_dist x y 0
          have hd : dist x y < r := mem_ball.mp hx
          have hle3 : r ≤ 1 / 2 := min_le_right _ _
          rw [h0] at hcd
          rcases abs_lt.mp (lt_of_le_of_lt hcd hd) with ⟨hlo, _⟩
          linarith
        simp only [Ω, Set.mem_ofPred_eq, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
          coordSignedPerm, Fin.last, Fin.isValue]
        change (0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1) ↔ 1 * x 0 < 1
        constructor <;> intro hh
        · linarith
        · exact ⟨hx0_gt, by linarith, hx1.1, hx1.2⟩
    · have hy1_end : y 1 = 0 ∨ y 1 = 1 := by
        push Not at hy1_open
        rcases eq_or_lt_of_le hy1_ge with h1 | h1
        · exact Or.inl h1.symm
        · exact Or.inr (le_antisymm hy1_le (hy1_open h1))
      rcases hy0_end with h0 | h0 <;> rcases hy1_end with h1 | h1
      · exact corner_helper 0 0 1 1 (by norm_num) (by norm_num)
          (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by ext i; fin_cases i <;> simp [toS1, h0, h1])
      · exact corner_helper 0 1 1 (-1) (by norm_num) (by norm_num)
          (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by ext i; fin_cases i <;> simp [toS1, h0, h1])
      · exact corner_helper 1 0 (-1) 1 (by norm_num) (by norm_num)
          (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by ext i; fin_cases i <;> simp [toS1, h0, h1])
      · exact corner_helper 1 1 (-1) (-1) (by norm_num) (by norm_num)
          (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by ext i; fin_cases i <;> simp [toS1, h0, h1])

private noncomputable def denseOpenG : Set ℝ :=
  Set.Ioo (0 : ℝ) 1 ∩ ⋃ r : ℚ, Metric.ball (r : ℝ) ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (Encodable.encode r + 1))

private lemma isOpen_denseOpenG : IsOpen denseOpenG :=
  isOpen_Ioo.inter (isOpen_iUnion fun _ => isOpen_ball)

private lemma denseOpenG_subset_Ioo : denseOpenG ⊆ Set.Ioo (0 : ℝ) 1 :=
  Set.inter_subset_left

private lemma denseOpenG_exists_ball {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    ∃ (q : ℝ) (r : ℝ), 0 < r ∧ Metric.ball q r ⊆ denseOpenG ∩ Set.Ioo a b := by
  obtain ⟨q_rat, hqa, hqb⟩ := exists_rat_btwn hab
  have hqG : (q_rat : ℝ) ∈ denseOpenG := by
    refine ⟨⟨lt_of_le_of_lt ha0 hqa, lt_of_lt_of_le hqb hb1⟩, Set.mem_iUnion.mpr ⟨q_rat, ?_⟩⟩
    exact Metric.mem_ball_self (by positivity)
  have hopen : IsOpen (denseOpenG ∩ Set.Ioo a b) := isOpen_denseOpenG.inter isOpen_Ioo
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen (q_rat : ℝ) ⟨hqG, hqa, hqb⟩
  exact ⟨(q_rat : ℝ), r, hr, hsub⟩

private lemma volume_denseOpenG_le : volume denseOpenG ≤ ENNReal.ofReal (1 / 4) := by
  calc volume denseOpenG
      ≤ volume (⋃ r : ℚ, Metric.ball (r : ℝ)
          ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (Encodable.encode r + 1))) :=
        measure_mono Set.inter_subset_right
    _ ≤ ∑' r : ℚ, volume (Metric.ball (r : ℝ)
          ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (Encodable.encode r + 1))) :=
        measure_iUnion_le _
    _ = ∑' r : ℚ, ENNReal.ofReal (2 * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (Encodable.encode r + 1))) := by
        refine tsum_congr fun r => ?_
        rw [Real.volume_ball]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 1))) :=
        ENNReal.tsum_comp_le_tsum_of_injective Encodable.encode_injective _
    _ = ENNReal.ofReal (1 / 4) := by
        have hterm : ∀ k : ℕ, ENNReal.ofReal (2 * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 1))) =
            ENNReal.ofReal (1 / 8 : ℝ) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ k := fun k => by
          rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
        simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        have hgeom : (1 - ENNReal.ofReal (1 / 2 : ℝ))⁻¹ = ENNReal.ofReal 2 := by
          rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
          have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2 : ℝ) := by
            rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
            rw [ENNReal.toReal_sub_of_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)) (by simp)]
            norm_num
          rw [hsub, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num),
            ENNReal.toReal_ofReal (by norm_num)]
          norm_num
        rw [hgeom, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

private def denseCrossU : Set (Space 1) :=
  {x : Space 1 | x 0 ∈ denseOpenG ∨ x 1 ∈ denseOpenG}

private def eToLp : (Fin 2 → ℝ) ≃ᵐ Space 1 :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.toMeasurableEquiv

private def e2 : Space 1 ≃ᵐ ℝ × ℝ :=
  eToLp.symm.trans MeasurableEquiv.finTwoArrow

private lemma mp_e2 : MeasurePreserving e2 (volume : Measure (Space 1)) (volume : Measure (ℝ × ℝ)) := by
  have h1 : MeasurePreserving eToLp.symm (volume : Measure (Space 1)) (volume : Measure (Fin 2 → ℝ)) :=
    (PiLp.volume_preserving_toLp (Fin 2)).symm eToLp
  have h2 : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _)
      (volume : Measure (Fin 2 → ℝ)) (volume : Measure (ℝ × ℝ)) :=
    MeasureTheory.volume_preserving_finTwoArrow ℝ
  exact h2.comp h1

private lemma e2_apply (x : Space 1) : e2 x = (x 0, x 1) := rfl

private lemma omega_eq_e2_preimage :
    Ω = e2 ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  ext x
  simp only [Ω, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, e2_apply]
  tauto

private lemma volume_Ω_toReal : (volume Ω).toReal = 1 := by
  rw [omega_eq_e2_preimage, mp_e2.measure_preimage
    (isOpen_Ioo.measurableSet.prod isOpen_Ioo.measurableSet).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  simp

private lemma volume_Ω_sdiff_U_pos : 0 < volume (Ω \ denseCrossU) := by
  let K : Set ℝ := Set.Ioo (0 : ℝ) 1 \ denseOpenG
  have hK_meas : MeasurableSet K := isOpen_Ioo.measurableSet.diff isOpen_denseOpenG.measurableSet
  have hpre : Ω \ denseCrossU = e2 ⁻¹' (K ×ˢ K) := by
    ext x
    simp only [Ω, denseCrossU, K, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_prod, e2_apply, Set.mem_Ioo]
    tauto
  rw [hpre, mp_e2.measure_preimage (hK_meas.prod hK_meas).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  have hK_ge : ENNReal.ofReal (3 / 4) ≤ volume K := by
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ K ∪ denseOpenG := fun t ht => by
      by_cases htg : t ∈ denseOpenG
      · exact Or.inr htg
      · exact Or.inl ⟨ht, htg⟩
    have h1 : volume (Set.Ioo (0 : ℝ) 1) ≤ volume K + volume denseOpenG :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at h1
    have h2 : (1 : ℝ≥0∞) ≤ volume K + ENNReal.ofReal (1 / 4) := h1.trans (by gcongr; exact volume_denseOpenG_le)
    have h3 : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 4) ≤ volume K := tsub_le_iff_right.mpr h2
    have h4 : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 4) = ENNReal.ofReal (3 / 4) := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
      rw [ENNReal.toReal_sub_of_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)) (by simp)]
      norm_num
    rwa [h4] at h3
  exact lt_of_lt_of_le (by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num) (mul_le_mul' hK_ge hK_ge)

private noncomputable def badV (x : Space 1) : ℝ :=
  if x ∈ denseCrossU then 1 else 10

private lemma measurable_badV : Measurable badV := by
  have hU : MeasurableSet denseCrossU :=
    ((isOpen_denseOpenG.preimage (PiLp.continuous_apply 2 _ 0)).union
      (isOpen_denseOpenG.preimage (PiLp.continuous_apply 2 _ 1))).measurableSet
  exact Measurable.ite hU measurable_const measurable_const

private lemma volume_Ω_lt_top : volume Ω < ⊤ := by
  calc volume Ω ≤ volume (Metric.closedBall (0 : Space 1) 2) :=
        measure_mono fun x hx => by
          simp only [Ω, Set.mem_ofPred_eq] at hx
          rw [mem_closedBall_zero_iff]
          have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by rw [norm_sq_space1]; nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
          nlinarith [norm_nonneg x]
    _ < ⊤ := measure_closedBall_lt_top

private lemma memLp_badV : MemLp badV 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [volume_Ω_lt_top]⟩
  refine MemLp.of_bound measurable_badV.aestronglyMeasurable 10 (ae_of_all _ fun x => ?_)
  dsimp [badV]
  split_ifs <;> norm_num

private noncomputable def swapSpace : Space 1 ≃ₗᵢ[ℝ] Space 1 :=
  coordSignedPerm true 1 1 (by norm_num) (by norm_num)

private lemma swapSpace_apply_zero (x : Space 1) : swapSpace x 0 = x 1 := by
  simp [swapSpace, coordSignedPerm, toS1]

private lemma swapSpace_apply_one (x : Space 1) : swapSpace x 1 = x 0 := by
  simp [swapSpace, coordSignedPerm, toS1]

private lemma swapSpace_invol (x : Space 1) : swapSpace (swapSpace x) = x := by
  ext i; fin_cases i <;> simp [swapSpace_apply_zero, swapSpace_apply_one]

private lemma mp_swapSpace : MeasurePreserving swapSpace volume volume := by
  let swapFin2 : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap (0 : Fin 2) 1)
  have mp1 : MeasurePreserving eToLp volume volume := PiLp.volume_preserving_toLp (Fin 2)
  have mp2 : MeasurePreserving swapFin2 volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap 0 1)
  have mp3 : MeasurePreserving eToLp.symm volume volume := mp1.symm eToLp
  have hcomp : (⇑swapSpace : Space 1 → Space 1) = eToLp ∘ swapFin2 ∘ eToLp.symm := by
    ext x i
    change swapSpace x i = (swapFin2 (WithLp.ofLp x)) i
    fin_cases i
    · change swapSpace x 0 = swapFin2 (WithLp.ofLp x) 0
      rw [swapSpace_apply_zero]
      have h0 : (0 : Fin 2) = Equiv.swap (0 : Fin 2) 1 1 := rfl
      rw [h0]
      exact (Equiv.piCongrLeft_apply_apply (P := fun _ : Fin 2 => ℝ) (Equiv.swap 0 1) (WithLp.ofLp x) 1).symm
    · change swapSpace x 1 = swapFin2 (WithLp.ofLp x) 1
      rw [swapSpace_apply_one]
      have h1 : (1 : Fin 2) = Equiv.swap (0 : Fin 2) 1 0 := rfl
      rw [h1]
      exact (Equiv.piCongrLeft_apply_apply (P := fun _ : Fin 2 => ℝ) (Equiv.swap 0 1) (WithLp.ofLp x) 0).symm
  rw [hcomp]
  exact (mp1.comp mp2).comp mp3

private lemma slice_fderiv_zero (φ : Space 1 → ℝ) (hφ : ContDiff ℝ ∞ φ) (x₀ y : ℝ) :
    HasDerivAt (fun t : ℝ => φ (toS1 t y)) (fderiv ℝ φ (toS1 x₀ y) (PiLp.single 2 0 1)) x₀ := by
  have hl : HasDerivAt (fun t : ℝ => toS1 t y) (PiLp.single 2 (0 : Fin 2) (1 : ℝ)) x₀ := by
    have heq : (fun t : ℝ => toS1 t y) = fun t : ℝ => toS1 0 y + t • PiLp.single 2 (0 : Fin 2) (1 : ℝ) := by
      ext t i
      fin_cases i <;> simp [toS1]
    rw [heq]
    simpa using ((hasDerivAt_id x₀).smul_const (PiLp.single 2 (0 : Fin 2) (1 : ℝ))).const_add
      (toS1 0 y)
  have hf : HasFDerivAt φ (fderiv ℝ φ (toS1 x₀ y)) (toS1 x₀ y) :=
    (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact hf.comp_hasDerivAt x₀ hl

private lemma fderiv_prod_bump_zero (ψ₀ ψ₁ : ℝ → ℝ) (h0 : ContDiff ℝ ∞ ψ₀) (h1 : ContDiff ℝ ∞ ψ₁)
    (x : Space 1) :
    fderiv ℝ (fun z : Space 1 => ψ₀ (z 0) * ψ₁ (z 1)) x (PiLp.single 2 0 1) =
      deriv ψ₀ (x 0) * ψ₁ (x 1) := by
  let p0 : Space 1 →L[ℝ] ℝ := coordCLM 0
  let p1 : Space 1 →L[ℝ] ℝ := coordCLM 1
  have hd0 : HasFDerivAt (fun z : Space 1 => ψ₀ (z 0)) (deriv ψ₀ (x 0) • p0) x := by
    have hψ0 : HasDerivAt ψ₀ (deriv ψ₀ (x 0)) (p0 x) :=
      (h0.differentiable (by simp)).differentiableAt (x := p0 x) |>.hasDerivAt
    exact hψ0.comp_hasFDerivAt x p0.hasFDerivAt
  have hd1 : HasFDerivAt (fun z : Space 1 => ψ₁ (z 1)) (deriv ψ₁ (x 1) • p1) x := by
    have hψ1 : HasDerivAt ψ₁ (deriv ψ₁ (x 1)) (p1 x) :=
      (h1.differentiable (by simp)).differentiableAt (x := p1 x) |>.hasDerivAt
    exact hψ1.comp_hasFDerivAt x p1.hasFDerivAt
  have hmul := hd0.mul hd1
  have hfn : (fun z : Space 1 => ψ₀ (z 0) * ψ₁ (z 1)) = (fun z => ψ₀ (z 0)) * (fun z => ψ₁ (z 1)) := rfl
  rw [hfn, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hp0 : p0 (PiLp.single 2 (0 : Fin 2) (1 : ℝ)) = 1 := by
    change (PiLp.single 2 (0 : Fin 2) (1 : ℝ) : Space 1) 0 = 1
    exact PiLp.single_eq_same 2 0 1
  have hp1 : p1 (PiLp.single 2 (0 : Fin 2) (1 : ℝ)) = 0 := by
    change (PiLp.single 2 (0 : Fin 2) (1 : ℝ) : Space 1) 1 = 0
    exact PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0) 1
  rw [hp0, hp1]
  ring

private lemma fderiv_prod_bump_one (ψ₀ ψ₁ : ℝ → ℝ) (h0 : ContDiff ℝ ∞ ψ₀) (h1 : ContDiff ℝ ∞ ψ₁)
    (x : Space 1) :
    fderiv ℝ (fun z : Space 1 => ψ₀ (z 0) * ψ₁ (z 1)) x (PiLp.single 2 1 1) =
      ψ₀ (x 0) * deriv ψ₁ (x 1) := by
  let p0 : Space 1 →L[ℝ] ℝ := coordCLM 0
  let p1 : Space 1 →L[ℝ] ℝ := coordCLM 1
  have hd0 : HasFDerivAt (fun z : Space 1 => ψ₀ (z 0)) (deriv ψ₀ (x 0) • p0) x := by
    have hψ0 : HasDerivAt ψ₀ (deriv ψ₀ (x 0)) (p0 x) :=
      (h0.differentiable (by simp)).differentiableAt (x := p0 x) |>.hasDerivAt
    exact hψ0.comp_hasFDerivAt x p0.hasFDerivAt
  have hd1 : HasFDerivAt (fun z : Space 1 => ψ₁ (z 1)) (deriv ψ₁ (x 1) • p1) x := by
    have hψ1 : HasDerivAt ψ₁ (deriv ψ₁ (x 1)) (p1 x) :=
      (h1.differentiable (by simp)).differentiableAt (x := p1 x) |>.hasDerivAt
    exact hψ1.comp_hasFDerivAt x p1.hasFDerivAt
  have hmul := hd0.mul hd1
  have hfn : (fun z : Space 1 => ψ₀ (z 0) * ψ₁ (z 1)) = (fun z => ψ₀ (z 0)) * (fun z => ψ₁ (z 1)) := rfl
  rw [hfn, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hp0 : p0 (PiLp.single 2 (1 : Fin 2) (1 : ℝ)) = 0 := by
    change (PiLp.single 2 (1 : Fin 2) (1 : ℝ) : Space 1) 0 = 0
    exact PiLp.single_eq_of_ne 2 (by decide : (0 : Fin 2) ≠ 1) 1
  have hp1 : p1 (PiLp.single 2 (1 : Fin 2) (1 : ℝ)) = 1 := by
    change (PiLp.single 2 (1 : Fin 2) (1 : ℝ) : Space 1) 1 = 1
    exact PiLp.single_eq_same 2 1 1
  rw [hp0, hp1]
  ring

private lemma isSmoothTest_prod (ψ₀ ψ₁ : ℝ → ℝ) (h0 : ContDiff ℝ ∞ ψ₀) (h1 : ContDiff ℝ ∞ ψ₁)
    (hs0 : tsupport ψ₀ ⊆ Set.Ioo 0 1) (hs1 : tsupport ψ₁ ⊆ Set.Ioo 0 1) :
    IsSmoothTest Ω (fun z : Space 1 => ψ₀ (z 0) * ψ₁ (z 1)) := by
  have hc0 : ContDiff ℝ ∞ fun z : Space 1 => ψ₀ (z 0) :=
    h0.comp (coordCLM 0).contDiff
  have hc1 : ContDiff ℝ ∞ fun z : Space 1 => ψ₁ (z 1) :=
    h1.comp (coordCLM 1).contDiff
  have hsub : tsupport (fun z : Space 1 => ψ₀ (z 0) * ψ₁ (z 1)) ⊆
      {z : Space 1 | z 0 ∈ tsupport ψ₀ ∧ z 1 ∈ tsupport ψ₁} := by
    refine closure_minimal (fun z hz => ?_) ?_
    · rw [Function.mem_support] at hz
      have hmul : ψ₀ (z 0) ≠ 0 ∧ ψ₁ (z 1) ≠ 0 := mul_ne_zero_iff.mp hz
      exact ⟨subset_tsupport _ hmul.1, subset_tsupport _ hmul.2⟩
    · exact ((isClosed_tsupport ψ₀).preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).inter
        ((isClosed_tsupport ψ₁).preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))
  have hsub_Ω : tsupport (fun z : Space 1 => ψ₀ (z 0) * ψ₁ (z 1)) ⊆ Ω := by
    intro z hz
    obtain ⟨hz0, hz1⟩ := hsub hz
    have h0' := hs0 hz0
    have h1' := hs1 hz1
    exact ⟨h0'.1, h0'.2, h1'.1, h1'.2⟩
  refine ⟨hc0.mul hc1, ?_, hsub_Ω⟩
  exact isCompact_of_isClosed_isBounded (isClosed_tsupport _) (isBounded_Ω.subset hsub_Ω)

private lemma integrable_of_continuous_mul {w : Space 1 → ℝ} (hw : IntegrableOn w Ω volume)
    (f : Space 1 → ℝ) (hf_cont : Continuous f) :
    Integrable (fun x : Space 1 => w x * f x) (volume.restrict Ω) := by
  have hbox : IsCompact (closure Ω) := isBounded_Ω.isCompact_closure
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn hf_cont.continuousOn
  refine (hw.norm.const_mul C).mono' (hw.aestronglyMeasurable.mul hf_cont.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem isOpen_Ω.measurableSet] with x hx
  rw [norm_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC x (subset_closure hx)) (norm_nonneg _)

private structure Partition1D (a' b' : ℝ) (M0 : ℕ) where
  z : Fin (M0 + 3) → ℝ
  α : Fin (M0 + 3) → ℝ → ℝ
  ρ : Fin (M0 + 3) → ℝ → ℝ
  c : Fin (M0 + 3) → ℝ
  Θ : Fin (M0 + 3) → ℝ → ℝ
  z_in_Ioo : ∀ m, 0 < z m - (b' - a') / M0 ∧ z m + (b' - a') / M0 < 1
  α_smooth : ∀ m, ContDiff ℝ ∞ (α m)
  α_nn : ∀ m y, 0 ≤ α m y
  α_supp : ∀ m, tsupport (α m) ⊆ Set.Icc (z m - (b' - a') / M0) (z m + (b' - a') / M0)
  α_sum : ∀ y ∈ Set.Icc a' b', ∑ m, α m y = 1
  α_sum_le : ∀ y, ∑ m, α m y ≤ 1
  ρ_smooth : ∀ m, ContDiff ℝ ∞ (ρ m)
  ρ_nn : ∀ m y, 0 ≤ ρ m y
  ρ_int : ∀ m, ∫ y, ρ m y = 1
  ρ_tsupp : ∀ m, tsupport (ρ m) ⊆ denseOpenG ∩ Set.Ioo (z m - (b' - a') / M0) (z m + (b' - a') / M0)
  c_nn : ∀ m, 0 ≤ c m
  c_sum_le : ∑ m, c m ≤ 1
  c_eq : ∀ m, ∫ y, α m y = c m
  Θ_smooth : ∀ m, ContDiff ℝ ∞ (Θ m)
  Θ_deriv : ∀ m y, HasDerivAt (Θ m) (α m y - c m * ρ m y) y
  Θ_tsupp : ∀ m, tsupport (Θ m) ⊆ Set.Icc (z m - (b' - a') / M0) (z m + (b' - a') / M0)
  Θ_bound : ∀ m y, |Θ m y| ≤ 2 * c m

private noncomputable def buildPartition1D (a' b' : ℝ) (ha'_pos : 0 < a') (hb'_lt : b' < 1)
    (hab' : a' < b') (M0 : ℕ) (hM0_pos : 0 < M0)
    (hh_pad : (b' - a') / (M0 : ℝ) < min a' (1 - b') / 8) : Partition1D a' b' M0 := by
  let pad := min a' (1 - b') / 8
  let h := (b' - a') / (M0 : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab') (Nat.cast_pos.mpr hM0_pos)
  let z : Fin (M0 + 3) → ℝ := fun m => a' + ((m : ℝ) - 1) * h
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ : Fin (M0 + 3) → ℝ → ℝ := fun m y => β ((y - z m) / h)
  let s : ℝ → ℝ := fun y => ∑ m : Fin (M0 + 3), ψ m y
  let η : ContDiffBump ((a' + b') / 2) :=
    ⟨(b' - a') / 2, (b' - a') / 2 + h / 4, by linarith, by linarith⟩
  let denom : ℝ → ℝ := fun y => s y + (1 - η y)
  have hdenom_ge : ∀ y : ℝ, 1 ≤ denom y := fun y => by
    by_cases hy : y ∈ Set.Icc (a' - h / 2) (b' + h / 2)
    · have hmem : ∃ m : Fin (M0 + 3), |y - z m| ≤ h / 2 := by
        by_cases hlo : y ≤ a'
        · refine ⟨⟨1, by omega⟩, ?_⟩
          have hz1 : z ⟨1, by omega⟩ = a' := by
            dsimp [z]
            norm_num
          rw [hz1, abs_le]
          constructor <;> linarith [hy.1]
        · by_cases hhi : b' ≤ y
          · refine ⟨⟨M0 + 1, by omega⟩, ?_⟩
            have hz : z ⟨M0 + 1, by omega⟩ = b' := by
              dsimp [z, h]
              push_cast
              field_simp
              ring
            rw [hz, abs_le]
            constructor <;> linarith [hy.2]
          · push Not at hlo hhi
            let k : ℕ := Nat.floor ((y - a') / h)
            have hk_lt : k < M0 := by
              have : (y - a') / h < M0 := by
                rw [div_lt_iff₀ hh_pos]
                have : (M0 : ℝ) * h = b' - a' := by dsimp [h]; field_simp
                linarith
              exact Nat.floor_lt (div_nonneg (by linarith) hh_pos.le) |>.mpr this
            have hk_le : (k : ℝ) * h ≤ y - a' := by
              have hfl : (k : ℝ) ≤ (y - a') / h := Nat.floor_le (div_nonneg (by linarith) hh_pos.le)
              exact (le_div_iff₀ hh_pos).mp hfl
            have hk_lt1 : y - a' < ((k : ℝ) + 1) * h := by
              have hfl : (y - a') / h < (k : ℝ) + 1 := Nat.lt_floor_add_one ((y - a') / h)
              exact (div_lt_iff₀ hh_pos).mp hfl
            by_cases hmid : y - a' ≤ ((k : ℝ) + 1 / 2) * h
            · refine ⟨⟨k + 1, by omega⟩, ?_⟩
              have hz : z ⟨k + 1, by omega⟩ = a' + (k : ℝ) * h := by
                dsimp [z]
                push_cast
                ring
              rw [hz, abs_le]
              constructor <;> linarith
            · refine ⟨⟨k + 2, by omega⟩, ?_⟩
              have hz : z ⟨k + 2, by omega⟩ = a' + ((k : ℝ) + 1) * h := by
                dsimp [z]
                push_cast
                ring
              rw [hz, abs_le]
              constructor <;> linarith
      obtain ⟨m₀, hm₀⟩ := hmem
      have hψ1 : ψ m₀ y = 1 := by
        apply β.one_of_mem_closedBall
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hh_pos]
        dsimp [β]
        exact (div_le_iff₀ hh_pos).mpr (by linarith)
      have hs1 : 1 ≤ s y := by
        have hle : ψ m₀ y ≤ ∑ m : Fin (M0 + 3), ψ m y :=
          Finset.single_le_sum (f := fun m => ψ m y) (fun m _ => β.nonneg) (Finset.mem_univ m₀)
        calc (1 : ℝ) = ψ m₀ y := hψ1.symm
          _ ≤ s y := hle
      have hη1' : 0 ≤ 1 - η y := sub_nonneg.mpr η.le_one
      dsimp [denom]
      linarith
    · have hy_out : η.rOut ≤ dist y ((a' + b') / 2) := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
        rw [Real.dist_eq, le_abs]
        dsimp [η]
        rcases hy with hy1 | hy2
        · right; linarith
        · left; linarith
      have hη0 : η y = 0 := η.zero_of_le_dist hy_out
      have hs_nn : 0 ≤ s y := Finset.sum_nonneg fun m _ => β.nonneg
      dsimp [denom]
      linarith
  let α : Fin (M0 + 3) → ℝ → ℝ := fun m y => ψ m y / denom y
  have hψ_smooth : ∀ m, ContDiff ℝ ∞ (ψ m) := fun m =>
    β.contDiff.comp ((contDiff_id.sub contDiff_const).div_const h)
  have hdenom_smooth : ContDiff ℝ ∞ denom := by
    refine (ContDiff.sum fun m _ => hψ_smooth m).add (contDiff_const.sub η.contDiff)
  have hα_smooth : ∀ m, ContDiff ℝ ∞ (α m) := fun m =>
    (hψ_smooth m).div hdenom_smooth fun y => (by linarith [hdenom_ge y])
  have hα_nn : ∀ m y, 0 ≤ α m y := fun m y =>
    div_nonneg β.nonneg (by linarith [hdenom_ge y])
  have hα_supp : ∀ m, tsupport (α m) ⊆ Set.Icc (z m - h) (z m + h) := fun m => by
    refine closure_minimal (fun y hy => ?_) isClosed_Icc
    rw [Function.mem_support] at hy
    have hψ_ne : ψ m y ≠ 0 := left_ne_zero_of_mul (by simpa [α, div_eq_mul_inv] using hy)
    have hball : (y - z m) / h ∈ Metric.ball (0 : ℝ) 1 := by
      rw [← β.support_eq]
      exact hψ_ne
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hh_pos,
      div_lt_one hh_pos, abs_lt] at hball
    exact ⟨by linarith, by linarith⟩
  have hα_sum : ∀ y ∈ Set.Icc a' b', ∑ m : Fin (M0 + 3), α m y = 1 := by
    intro y hy
    have hη1 : η y = 1 := by
      apply η.one_of_mem_closedBall
      rw [mem_closedBall, Real.dist_eq, abs_le]
      dsimp [η]
      constructor <;> linarith [hy.1, hy.2]
    have hden_eq : denom y = s y := by simp [denom, hη1]
    have hs_pos : 0 < s y := by
      have := hdenom_ge y
      linarith
    simp only [α, ← Finset.sum_div, hden_eq]
    exact div_self hs_pos.ne'
  have hz_in_Ioo : ∀ m : Fin (M0 + 3), 0 < z m - h ∧ z m + h < 1 := by
    intro m
    have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hm_le : (m : ℝ) ≤ M0 + 2 := by exact_mod_cast Nat.le_of_lt_succ m.isLt
    have hlo : a' - 2 * h ≤ z m - h := by dsimp [z]; nlinarith
    have hhi : z m + h ≤ b' + 2 * h := by
      dsimp [z]
      have : (M0 : ℝ) * h = b' - a' := by dsimp [h]; field_simp
      nlinarith
    have h2p1 : 2 * h < a' := by
      have hpad1 : pad ≤ a' / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hlt : h < pad := hh_pad
      linarith
    have h2p2 : 2 * h < 1 - b' := by
      have hpad2 : pad ≤ (1 - b') / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      have hlt : h < pad := hh_pad
      linarith
    exact ⟨by linarith, by linarith⟩
  have hI_ex : ∀ m : Fin (M0 + 3), ∃ (q : ℝ) (r : ℝ),
      0 < r ∧ Metric.ball q r ⊆ denseOpenG ∩ Set.Ioo (z m - h) (z m + h) := fun m =>
    denseOpenG_exists_ball (hz_in_Ioo m).1.le (by linarith) (hz_in_Ioo m).2.le
  choose q r hr_pos hr_sub using hI_ex
  let ρBump : ∀ m : Fin (M0 + 3), ContDiffBump (q m) := fun m =>
    ⟨r m / 4, r m / 2, by linarith [hr_pos m], by linarith [hr_pos m]⟩
  let ρ : Fin (M0 + 3) → ℝ → ℝ := fun m => (ρBump m).normed volume
  have hρ_smooth : ∀ m, ContDiff ℝ ∞ (ρ m) := fun m => (ρBump m).contDiff_normed
  have hρ_nn : ∀ m y, 0 ≤ ρ m y := fun m y => (ρBump m).nonneg_normed y
  have hρ_int : ∀ m, ∫ y, ρ m y = 1 := fun m => (ρBump m).integral_normed
  have hρ_tsupp : ∀ m, tsupport (ρ m) ⊆ denseOpenG ∩ Set.Ioo (z m - h) (z m + h) := fun m => by
    rw [ContDiffBump.tsupport_normed_eq]
    refine (Metric.closedBall_subset_ball ?_).trans (hr_sub m)
    dsimp [ρBump]
    linarith [hr_pos m]
  let c : Fin (M0 + 3) → ℝ := fun m => ∫ y, α m y
  have hα_comp : ∀ m, HasCompactSupport (α m) := fun m =>
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hα_supp m)
  have hα_int : ∀ m, Integrable (α m) := fun m =>
    (hα_smooth m).continuous.integrable_of_hasCompactSupport (hα_comp m)
  have hc_nn : ∀ m, 0 ≤ c m := fun m => integral_nonneg (hα_nn m)
  have hα_sum_le : ∀ y : ℝ, ∑ m : Fin (M0 + 3), α m y ≤ 1 := fun y => by
    simp only [α, ← Finset.sum_div]
    rw [div_le_one (by linarith [hdenom_ge y])]
    change ∑ m : Fin (M0 + 3), ψ m y ≤ (∑ m : Fin (M0 + 3), ψ m y) + (1 - η y)
    exact le_add_of_nonneg_right (sub_nonneg.mpr η.le_one)
  have hc_sum_le : ∑ m : Fin (M0 + 3), c m ≤ 1 := by
    have hc_eq : ∑ m : Fin (M0 + 3), c m = ∫ y, ∑ m : Fin (M0 + 3), α m y :=
      (integral_finsetSum _ fun m _ => hα_int m).symm
    rw [hc_eq]
    have hsupp_sum : tsupport (fun y => ∑ m : Fin (M0 + 3), α m y) ⊆ Set.Icc 0 1 := by
      refine closure_minimal (fun y hy => ?_) isClosed_Icc
      rw [Function.mem_support] at hy
      by_contra hnot
      have : ∀ m, α m y = 0 := fun m => by
        by_contra hm
        have hy_m : y ∈ Set.Icc (z m - h) (z m + h) := hα_supp m (subset_tsupport _ hm)
        exact hnot ⟨by linarith [(hz_in_Ioo m).1, hy_m.1], by linarith [(hz_in_Ioo m).2, hy_m.2]⟩
      apply hy
      simp [this]
    calc ∫ y, ∑ m : Fin (M0 + 3), α m y
        = ∫ y in Set.Icc (0 : ℝ) 1, ∑ m : Fin (M0 + 3), α m y :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
            by_contra fun hne => hy (hsupp_sum (subset_tsupport _ hne))).symm
      _ ≤ ∫ _y in Set.Icc (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_mono_on (Integrable.integrableOn (integrable_finsetSum _ fun m _ => hα_int m))
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun y _ => hα_sum_le y
      _ = 1 := by simp [Real.volume_real_Icc]
  let Θ : Fin (M0 + 3) → ℝ → ℝ := fun m y => ∫ t in (0 : ℝ)..y, (α m t - c m * ρ m t)
  have hΘ_deriv : ∀ m y, HasDerivAt (Θ m) (α m y - c m * ρ m y) y := fun m y => by
    have hc_int : Continuous (fun t => α m t - c m * ρ m t) :=
      (hα_smooth m).continuous.sub (continuous_const.mul (hρ_smooth m).continuous)
    exact intervalIntegral.integral_hasDerivAt_right (hc_int.intervalIntegrable 0 y)
      hc_int.stronglyMeasurable.stronglyMeasurableAtFilter hc_int.continuousAt
  have hΘ_smooth : ∀ m, ContDiff ℝ ∞ (Θ m) := fun m => by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun y => (hΘ_deriv m y).differentiableAt, ?_⟩
    have heq : deriv (Θ m) = fun y => α m y - c m * ρ m y :=
      funext fun y => (hΘ_deriv m y).deriv
    rw [heq]
    exact (hα_smooth m).sub (contDiff_const.mul (hρ_smooth m))
  have hΘ_tsupp : ∀ m, tsupport (Θ m) ⊆ Set.Icc (z m - h) (z m + h) := fun m => by
    refine closure_minimal (fun y hy => ?_) isClosed_Icc
    rw [Function.mem_support] at hy
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    apply hy
    rcases hnot with hy_lo | hy_hi
    · have hzero : ∀ t ∈ Set.uIcc (0 : ℝ) y, α m t - c m * ρ m t = 0 := fun t ht => by
        have ht_lt : t < z m - h := by
          rcases le_total 0 y with h0y | hy0
          · exact lt_of_le_of_lt (Set.uIcc_of_le h0y ▸ ht).2 hy_lo
          · rw [Set.uIcc_comm] at ht
            exact lt_of_le_of_lt (Set.uIcc_of_le hy0 ▸ ht).2 (hz_in_Ioo m).1
        have hα0 : α m t = 0 := notMem_tsupport_iff_eventuallyEq.mp
          (fun hmem => absurd (hα_supp m hmem).1 (not_le.mpr ht_lt)) |>.eq_of_nhds
        have hρ0 : ρ m t = 0 := notMem_tsupport_iff_eventuallyEq.mp
          (fun hmem => absurd (hρ_tsupp m hmem).2.1 (not_lt.mpr ht_lt.le)) |>.eq_of_nhds
        simp [hα0, hρ0]
      dsimp [Θ]
      rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
        setIntegral_congr_fun measurableSet_uIoc (fun t ht => hzero t (Set.uIoc_subset_uIcc ht))]
      simp
    · have hy0 : 0 ≤ y := le_trans (hz_in_Ioo m).1.le (by linarith)
      have hcomp_integrand : ∀ t ∉ Set.Icc (0 : ℝ) y, α m t - c m * ρ m t = 0 := fun t ht => by
        have ht_out : t < z m - h ∨ z m + h < t := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with ht1 | ht2
          · exact Or.inl (lt_trans ht1 (hz_in_Ioo m).1)
          · exact Or.inr (lt_trans hy_hi ht2)
        have hα0 : α m t = 0 := by
          rcases ht_out with ht1 | ht2
          · exact notMem_tsupport_iff_eventuallyEq.mp
              (fun hmem => absurd (hα_supp m hmem).1 (not_le.mpr ht1)) |>.eq_of_nhds
          · exact notMem_tsupport_iff_eventuallyEq.mp
              (fun hmem => absurd (hα_supp m hmem).2 (not_le.mpr ht2)) |>.eq_of_nhds
        have hρ0 : ρ m t = 0 := by
          rcases ht_out with ht1 | ht2
          · exact notMem_tsupport_iff_eventuallyEq.mp
              (fun hmem => absurd (hρ_tsupp m hmem).2.1 (not_lt.mpr ht1.le)) |>.eq_of_nhds
          · exact notMem_tsupport_iff_eventuallyEq.mp
              (fun hmem => absurd (hρ_tsupp m hmem).2.2 (not_lt.mpr ht2.le)) |>.eq_of_nhds
        simp [hα0, hρ0]
      have hint_full : Integrable (fun t => α m t - c m * ρ m t) :=
        (hα_int m).sub ((ρBump m).integrable_normed.const_mul (c m))
      calc Θ m y = ∫ t in Set.Ioc (0 : ℝ) y, (α m t - c m * ρ m t) :=
            intervalIntegral.integral_of_le hy0
        _ = ∫ t in Set.Icc (0 : ℝ) y, (α m t - c m * ρ m t) :=
            setIntegral_congr_set Ioc_ae_eq_Icc
        _ = ∫ t, (α m t - c m * ρ m t) :=
            setIntegral_eq_integral_of_forall_compl_eq_zero hcomp_integrand
        _ = c m - c m * 1 := by
            rw [integral_sub (hα_int m) ((ρBump m).integrable_normed.const_mul (c m)),
              integral_const_mul, hρ_int m]
        _ = 0 := by ring
  have hΘ_bound : ∀ m y, |Θ m y| ≤ 2 * c m := fun m y => by
    by_cases hy0 : 0 ≤ y
    · calc |Θ m y| ≤ ∫ t in (0 : ℝ)..y, |α m t - c m * ρ m t| :=
            intervalIntegral.abs_integral_le_integral_abs hy0
        _ ≤ ∫ t in (0 : ℝ)..y, (α m t + c m * ρ m t) := by
            refine intervalIntegral.integral_mono_on hy0 ?_ ?_ fun t _ => ?_
            · exact ((hα_smooth m).continuous.sub (continuous_const.mul (hρ_smooth m).continuous)).abs.intervalIntegrable 0 y
            · exact ((hα_smooth m).continuous.add (continuous_const.mul (hρ_smooth m).continuous)).intervalIntegrable 0 y
            · exact (abs_sub _ _).trans (by
                rw [abs_of_nonneg (hα_nn m t), abs_of_nonneg (mul_nonneg (hc_nn m) (hρ_nn m t))])
        _ = ∫ t in Set.Ioc (0 : ℝ) y, (α m t + c m * ρ m t) :=
            intervalIntegral.integral_of_le hy0
        _ ≤ ∫ t, (α m t + c m * ρ m t) :=
            setIntegral_le_integral ((hα_int m).add ((ρBump m).integrable_normed.const_mul (c m)))
              (ae_of_all _ fun t => add_nonneg (hα_nn m t) (mul_nonneg (hc_nn m) (hρ_nn m t)))
        _ = 2 * c m := by
            rw [integral_add (hα_int m) ((ρBump m).integrable_normed.const_mul (c m)),
              integral_const_mul, hρ_int m]
            ring
    · have hy_neg : y < 0 := not_le.mp hy0
      have : Θ m y = 0 := by
        by_contra hne
        have hy_m := hΘ_tsupp m (subset_tsupport _ hne)
        linarith [(hz_in_Ioo m).1, hy_m.1]
      rw [this, abs_zero]
      linarith [hc_nn m]
  exact ⟨z, α, ρ, c, Θ, hz_in_Ioo, hα_smooth, hα_nn, hα_supp, hα_sum, hα_sum_le,
    hρ_smooth, hρ_nn, hρ_int, hρ_tsupp, hc_nn, hc_sum_le, fun _ => rfl, hΘ_smooth, hΘ_deriv,
    hΘ_tsupp, hΘ_bound⟩

private lemma weakGrad_zero_bound {w : Space 1 → ℝ} {g : Space 1 → Space 1}
    (hw : IntegrableOn w Ω volume) (hg : IntegrableOn g Ω volume)
    (hwg : HasWeakGradient Ω w g)
    (hg_bound : ∀ᵐ x ∂(volume.restrict Ω), ‖g x‖ ≤ 10)
    (hg_U : ∀ᵐ x ∂(volume.restrict (Ω ∩ denseCrossU)), ‖g x‖ ≤ 1)
    (φ : Space 1 → ℝ) (hφ : IsSmoothTest Ω φ) (hφ_nn : ∀ x, 0 ≤ φ x) :
    |∫ x in Ω, g x 0 * φ x| ≤ ∫ x in Ω, φ x := by
  by_cases hne : (tsupport φ).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hφ0 : φ = 0 := by
      ext x
      by_contra hx
      have : x ∈ tsupport φ := subset_tsupport _ hx
      rw [hne] at this
      exact this
    simp [hφ0]
  have hcomp : IsCompact (tsupport φ) := hφ.2.1
  have htsub : tsupport φ ⊆ Ω := hφ.2.2
  have h0_lt : ∀ x ∈ tsupport φ, 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 :=
    fun x hx => htsub hx
  obtain ⟨x_min1, hx_min1, hmin1⟩ := hcomp.exists_isMinOn hne (PiLp.continuous_apply 2 _ 1).continuousOn
  obtain ⟨x_max1, hx_max1, hmax1⟩ := hcomp.exists_isMaxOn hne (PiLp.continuous_apply 2 _ 1).continuousOn
  obtain ⟨x_min0, hx_min0, hmin0⟩ := hcomp.exists_isMinOn hne (PiLp.continuous_apply 2 _ 0).continuousOn
  obtain ⟨x_max0, hx_max0, hmax0⟩ := hcomp.exists_isMaxOn hne (PiLp.continuous_apply 2 _ 0).continuousOn
  let a0 := x_min0 0
  let b0 := x_max0 0
  let a := x_min1 1
  let b := x_max1 1
  have ha_pos : 0 < a := (h0_lt x_min1 hx_min1).2.2.1
  have hb_lt : b < 1 := (h0_lt x_max1 hx_max1).2.2.2
  have hab : a ≤ b := hmin1 hx_max1
  have ha0_pos : 0 < a0 := (h0_lt x_min0 hx_min0).1
  have hb0_lt : b0 < 1 := (h0_lt x_max0 hx_max0).2.1
  have hab0 : a0 ≤ b0 := hmin0 hx_max0
  let a' := min a (1 / 2)
  let b' := max b (a' + 1 / 4)
  have ha'_pos : 0 < a' := lt_min ha_pos (by norm_num)
  have hb'_lt : b' < 1 := max_lt hb_lt (by linarith [min_le_right a (1 / 2)])
  have hab' : a' < b' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let pad : ℝ := min a' (1 - b') / 8
  have hpad : 0 < pad := by
    dsimp [pad]
    exact div_pos (lt_min ha'_pos (sub_pos.mpr hb'_lt)) (by norm_num)
  have h_all_eps : ∀ ε > 0, |∫ x in Ω, g x 0 * φ x| ≤ (∫ x in Ω, φ x) + ε := by
    intro ε hε
    let Dφ : Space 1 → ℝ := fun x => fderiv ℝ φ x (PiLp.single 2 0 1)
    have hDφ_cont : Continuous Dφ := by
      have hf : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
      exact (hf.clm_apply continuous_const)
    have hDφ_tsub : tsupport Dφ ⊆ tsupport φ := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
      rw [Function.mem_support] at hx
      by_contra hnot
      have hnb := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd : fderiv ℝ φ x = 0 := by simpa using hnb.fderiv_eq
      apply hx
      simp [Dφ, hfd]
    have hDφ_comp : HasCompactSupport Dφ := hcomp.of_isClosed_subset (isClosed_tsupport _) hDφ_tsub
    have hφ_unif : UniformContinuous φ := hφ.2.1.uniformContinuous_of_continuous hφ.1.continuous
    have hDφ_unif : UniformContinuous Dφ := hDφ_comp.uniformContinuous_of_continuous hDφ_cont
    let W_int : ℝ := ∫ x in Ω, ‖w x‖
    have hW_nn : 0 ≤ W_int := integral_nonneg fun _ => norm_nonneg _
    obtain ⟨M_Dφ, hM_Dφ⟩ : ∃ C : ℝ, ∀ x : Space 1, ‖Dφ x‖ ≤ C := by
      obtain ⟨C, hC⟩ := hDφ_comp.exists_bound_of_continuousOn hDφ_cont.continuousOn
      refine ⟨max C 0, fun x => ?_⟩
      by_cases hx : x ∈ tsupport Dφ
      · exact (hC x hx).trans (le_max_left _ _)
      · have h0 : Dφ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
        simp [h0]
    have hM_Dφ_nn : 0 ≤ M_Dφ := le_trans (norm_nonneg _) (hM_Dφ 0)
    obtain ⟨M0, hM0_pos, hM0⟩ : ∃ M : ℕ, 0 < M ∧
        (b' - a') / (M : ℝ) < pad ∧
        (∀ y₁ y₂ : ℝ, |y₁ - y₂| ≤ 2 * ((b' - a') / (M : ℝ)) →
          ∀ t : ℝ, |Dφ (toS1 t y₁) - Dφ (toS1 t y₂)| ≤ ε / (4 * (W_int + 1))) ∧
        (∀ y₁ y₂ : ℝ, |y₁ - y₂| ≤ 2 * ((b' - a') / (M : ℝ)) →
          ∀ t : ℝ, |φ (toS1 t y₁) - φ (toS1 t y₂)| ≤ ε / 4) ∧
        80 * ((b' - a') / (M : ℝ)) * (M_Dφ + 1) ≤ ε / 4 := by
      obtain ⟨δ₁, hδ₁, hunif₁⟩ := Metric.uniformContinuous_iff.mp hDφ_unif (ε / (4 * (W_int + 1)))
        (by positivity)
      obtain ⟨δ₂, hδ₂, hunif₂⟩ := Metric.uniformContinuous_iff.mp hφ_unif (ε / 4) (by positivity)
      let δ_goal : ℝ := min (min pad (min (δ₁ / 3) (δ₂ / 3))) (ε / (4 * 80 * (M_Dφ + 1)))
      have hδ_goal : 0 < δ_goal := by
        dsimp [δ_goal]
        positivity
      obtain ⟨M, hM⟩ := exists_nat_gt ((b' - a') / δ_goal)
      have hM_pos : 0 < M := by
        have : 0 < (b' - a') / δ_goal := div_pos (sub_pos.mpr hab') hδ_goal
        exact Nat.cast_pos.mp (lt_trans this hM)
      have hstep : (b' - a') / (M : ℝ) < δ_goal := (div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr
        (by rw [mul_comm]; exact (div_lt_iff₀ hδ_goal).mp hM)
      refine ⟨M, hM_pos, lt_of_lt_of_le hstep (le_trans (min_le_left _ _) (min_le_left _ _)),
        fun y₁ y₂ hy t => ?_, fun y₁ y₂ hy t => ?_, ?_⟩
      · have hdist : dist (toS1 t y₁) (toS1 t y₂) < δ₁ := by
          have hnd : dist (toS1 t y₁) (toS1 t y₂) = |y₁ - y₂| := by
            rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)]
            rw [norm_sq_space1]
            simp [toS1, sq_abs]
          rw [hnd]
          have h1 : (b' - a') / (M : ℝ) < δ₁ / 3 :=
            lt_of_lt_of_le hstep (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
          linarith
        exact (hunif₁ hdist).le
      · have hdist : dist (toS1 t y₁) (toS1 t y₂) < δ₂ := by
          have hnd : dist (toS1 t y₁) (toS1 t y₂) = |y₁ - y₂| := by
            rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)]
            rw [norm_sq_space1]
            simp [toS1, sq_abs]
          rw [hnd]
          have h2 : (b' - a') / (M : ℝ) < δ₂ / 3 :=
            lt_of_lt_of_le hstep (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
          linarith
        exact (hunif₂ hdist).le
      · have h3 : (b' - a') / (M : ℝ) ≤ ε / (4 * 80 * (M_Dφ + 1)) :=
          le_of_lt (lt_of_lt_of_le hstep (min_le_right _ _))
        have hcalc : 80 * ((b' - a') / (M : ℝ)) * (M_Dφ + 1) ≤
            80 * (ε / (4 * 80 * (M_Dφ + 1))) * (M_Dφ + 1) := by
          gcongr
        have heq : 80 * (ε / (4 * 80 * (M_Dφ + 1))) * (M_Dφ + 1) = ε / 4 := by
          field_simp
        linarith
    let h := (b' - a') / (M0 : ℝ)
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hab') (Nat.cast_pos.mpr hM0_pos)
    let P := buildPartition1D a' b' ha'_pos hb'_lt hab' M0 hM0_pos hM0.1
    let z := P.z
    let α := P.α
    let ρ := P.ρ
    let c := P.c
    let Θ := P.Θ
    have hz_in_Ioo := P.z_in_Ioo
    have hα_smooth := P.α_smooth
    have hα_nn := P.α_nn
    have hα_supp := P.α_supp
    have hα_sum := P.α_sum
    have hα_sum_le := P.α_sum_le
    have hρ_smooth := P.ρ_smooth
    have hρ_nn := P.ρ_nn
    have hρ_int := P.ρ_int
    have hρ_tsupp := P.ρ_tsupp
    have hc_nn := P.c_nn
    have hc_sum_le := P.c_sum_le
    have hc_eq := P.c_eq
    have hΘ_smooth := P.Θ_smooth
    have hΘ_deriv := P.Θ_deriv
    have hΘ_tsupp := P.Θ_tsupp
    have hΘ_bound := P.Θ_bound
    let ψ₀ : Fin (M0 + 3) → ℝ → ℝ := fun m t => φ (toS1 t (z m))
    let dψ₀ : Fin (M0 + 3) → ℝ → ℝ := fun m t => Dφ (toS1 t (z m))
    have htoS1_contDiff : ∀ y₀ : ℝ, ContDiff ℝ ∞ (fun t : ℝ => toS1 t y₀) := fun y₀ => by
      have heq : (fun t : ℝ => toS1 t y₀) = fun t : ℝ => toS1 0 y₀ + t • PiLp.single 2 (0 : Fin 2) (1 : ℝ) := by
        ext t i; fin_cases i <;> simp [toS1]
      rw [heq]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have hψ₀_smooth : ∀ m, ContDiff ℝ ∞ (ψ₀ m) := fun m => hφ.1.comp (htoS1_contDiff (z m))
    have hdψ₀_smooth : ∀ m, ContDiff ℝ ∞ (dψ₀ m) := fun m => by
      have hf : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.1.fderiv_right (by simp)
      have hcomp_fd : ContDiff ℝ ∞ (fun t => fderiv ℝ φ (toS1 t (z m))) := hf.comp (htoS1_contDiff (z m))
      exact hcomp_fd.clm_apply contDiff_const
    have hψ₀_deriv : ∀ m t, deriv (ψ₀ m) t = dψ₀ m t := fun m t =>
      (slice_fderiv_zero φ hφ.1 t (z m)).deriv
    have hψ₀_tsupp : ∀ m, tsupport (ψ₀ m) ⊆ Set.Ioo 0 1 := by
      intro m
      have hsub_icc : tsupport (ψ₀ m) ⊆ Set.Icc a0 b0 := by
        refine closure_minimal (fun t ht => ?_) isClosed_Icc
        rw [Function.mem_support] at ht
        have hmem : toS1 t (z m) ∈ tsupport φ := subset_tsupport _ ht
        exact ⟨hmin0 hmem, hmax0 hmem⟩
      exact hsub_icc.trans fun t ht => ⟨lt_of_lt_of_le ha0_pos ht.1, lt_of_le_of_lt ht.2 hb0_lt⟩
    have hdψ₀_tsupp : ∀ m, tsupport (dψ₀ m) ⊆ Set.Ioo 0 1 := by
      intro m
      have hsub_icc : tsupport (dψ₀ m) ⊆ Set.Icc a0 b0 := by
        refine closure_minimal (fun t ht => ?_) isClosed_Icc
        rw [Function.mem_support] at ht
        have hmem : toS1 t (z m) ∈ tsupport φ := hDφ_tsub (subset_tsupport _ ht)
        exact ⟨hmin0 hmem, hmax0 hmem⟩
      exact hsub_icc.trans fun t ht => ⟨lt_of_lt_of_le ha0_pos ht.1, lt_of_le_of_lt ht.2 hb0_lt⟩
    have hΘ_tsupp_Ioo : ∀ m, tsupport (Θ m) ⊆ Set.Ioo 0 1 := fun m =>
      (hΘ_tsupp m).trans fun y hy => ⟨lt_of_lt_of_le (hz_in_Ioo m).1 hy.1, lt_of_le_of_lt hy.2 (hz_in_Ioo m).2⟩
    have hρ_tsupp_Ioo : ∀ m, tsupport (ρ m) ⊆ Set.Ioo 0 1 := fun m =>
      (hρ_tsupp m).trans fun y hy => ⟨lt_of_lt_of_le (hz_in_Ioo m).1 hy.2.1.le, lt_of_le_of_lt hy.2.2.le (hz_in_Ioo m).2⟩
    -- 1. Main decomposition of Dφ x:
    have hDφ_eq_sum : ∀ x : Space 1, Dφ x = ∑ m : Fin (M0 + 3), α m (x 1) * Dφ x := fun x => by
      by_cases hx : x ∈ tsupport φ
      · have hx1 : x 1 ∈ Set.Icc a' b' := by
          have ha1 : a' ≤ a := min_le_left _ _
          have hb1 : b ≤ b' := le_max_left _ _
          exact ⟨le_trans ha1 (hmin1 hx), le_trans (hmax1 hx) hb1⟩
        rw [← Finset.sum_mul, hα_sum (x 1) hx1, one_mul]
      · have h0 : Dφ x = 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hDφ_tsub h)) |>.eq_of_nhds
        simp [h0]
    have hφ_eq_sum : ∀ x : Space 1, φ x = ∑ m : Fin (M0 + 3), α m (x 1) * φ x := fun x => by
      by_cases hx : x ∈ tsupport φ
      · have hx1 : x 1 ∈ Set.Icc a' b' := by
          have ha1 : a' ≤ a := min_le_left _ _
          have hb1 : b ≤ b' := le_max_left _ _
          exact ⟨le_trans ha1 (hmin1 hx), le_trans (hmax1 hx) hb1⟩
        rw [← Finset.sum_mul, hα_sum (x 1) hx1, one_mul]
      · have h0 : φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
        simp [h0]
    -- Integrability helpers:
    have hDφ_int_w : Integrable (fun x : Space 1 => w x * Dφ x) (volume.restrict Ω) :=
      integrable_of_continuous_mul hw Dφ hDφ_cont
    have hαD_int_w : ∀ m, Integrable (fun x : Space 1 => w x * (α m (x 1) * Dφ x)) (volume.restrict Ω) :=
      fun m => integrable_of_continuous_mul hw _
        (((hα_smooth m).continuous.comp (PiLp.continuous_apply 2 _ 1)).mul hDφ_cont)
    have hαdψ_int_w : ∀ m, Integrable (fun x : Space 1 => w x * (dψ₀ m (x 0) * α m (x 1))) (volume.restrict Ω) :=
      fun m => integrable_of_continuous_mul hw _
        (((hdψ₀_smooth m).continuous.comp (PiLp.continuous_apply 2 _ 0)).mul
          ((hα_smooth m).continuous.comp (PiLp.continuous_apply 2 _ 1)))
    have hρdψ_int_w : ∀ m, Integrable (fun x : Space 1 => w x * (c m * (dψ₀ m (x 0) * ρ m (x 1)))) (volume.restrict Ω) :=
      fun m => integrable_of_continuous_mul hw _
        (continuous_const.mul (((hdψ₀_smooth m).continuous.comp (PiLp.continuous_apply 2 _ 0)).mul
          ((hρ_smooth m).continuous.comp (PiLp.continuous_apply 2 _ 1))))
    -- Step A: |∫ g0 * φ - (- ∑ m, ∫ w * (dψ₀ m * α m))| ≤ ε / 4
    have hstepA :
        |(∫ x in Ω, g x 0 * φ x) - (- ∑ m : Fin (M0 + 3), ∫ x in Ω, w x * (dψ₀ m (x 0) * α m (x 1)))| ≤
          ε / 4 := by
      have hwg0 := hwg 0 φ hφ
      have heq1 : -(∫ x in Ω, g x 0 * φ x) = ∫ x in Ω, w x * Dφ x := hwg0.symm
      have hsub_eq : (∫ x in Ω, g x 0 * φ x) -
          (- ∑ m : Fin (M0 + 3), ∫ x in Ω, w x * (dψ₀ m (x 0) * α m (x 1))) =
          - ((∫ x in Ω, w x * Dφ x) -
            ∑ m : Fin (M0 + 3), ∫ x in Ω, w x * (dψ₀ m (x 0) * α m (x 1))) := by
        rw [← heq1]; ring
      rw [hsub_eq, abs_neg]
      have hD_sum : (∫ x in Ω, w x * Dφ x) =
          ∑ m : Fin (M0 + 3), ∫ x in Ω, w x * (α m (x 1) * Dφ x) := by
        have hfn : (fun x : Space 1 => w x * Dφ x) =
            fun x => ∑ m : Fin (M0 + 3), w x * (α m (x 1) * Dφ x) := by
          ext x
          rw [← Finset.mul_sum, ← hDφ_eq_sum x]
        rw [hfn, integral_finsetSum _ fun m _ => hαD_int_w m]
      rw [hD_sum, ← Finset.sum_sub_distrib]
      simp_rw [← integral_sub (hαD_int_w _) (hαdψ_int_w _)]
      have h_sum_int :
          (∑ m : Fin (M0 + 3), ∫ x in Ω, (w x * (α m (x 1) * Dφ x) - w x * (dψ₀ m (x 0) * α m (x 1)))) =
            ∫ x in Ω, ∑ m : Fin (M0 + 3), (w x * (α m (x 1) * Dφ x) - w x * (dψ₀ m (x 0) * α m (x 1))) :=
        (integral_finsetSum _ fun m _ => (hαD_int_w m).sub (hαdψ_int_w m)).symm
      rw [h_sum_int]
      have hpt : ∀ x : Space 1,
          |∑ m : Fin (M0 + 3), (w x * (α m (x 1) * Dφ x) - w x * (dψ₀ m (x 0) * α m (x 1)))| ≤
            ‖w x‖ * (ε / (4 * (W_int + 1))) := fun x => by
        have hsum_eq : ∑ m : Fin (M0 + 3), (w x * (α m (x 1) * Dφ x) - w x * (dψ₀ m (x 0) * α m (x 1))) =
            w x * ∑ m : Fin (M0 + 3), α m (x 1) * (Dφ x - dψ₀ m (x 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
        rw [hsum_eq, abs_mul]
        have h_term : ∀ m, |α m (x 1) * (Dφ x - dψ₀ m (x 0))| ≤ α m (x 1) * (ε / (4 * (W_int + 1))) := by
          intro m
          rw [abs_mul, abs_of_nonneg (hα_nn m (x 1))]
          by_cases hm : α m (x 1) = 0
          · simp [α, hm]
          · have hmem : x 1 ∈ Set.Icc (z m - h) (z m + h) := hα_supp m (subset_tsupport _ hm)
            have hdist : |x 1 - z m| ≤ 2 * h := by
              rw [abs_le]
              constructor <;> linarith [hmem.1, hmem.2]
            have hdiff := hM0.2.1 (x 1) (z m) hdist (x 0)
            have hto : toS1 (x 0) (x 1) = x := by
              ext i; fin_cases i <;> rfl
            rw [hto] at hdiff
            exact mul_le_mul_of_nonneg_left hdiff (hα_nn m (x 1))
        calc |w x| * |∑ m : Fin (M0 + 3), α m (x 1) * (Dφ x - dψ₀ m (x 0))|
            ≤ |w x| * ∑ m : Fin (M0 + 3), |α m (x 1) * (Dφ x - dψ₀ m (x 0))| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
          _ ≤ |w x| * ∑ m : Fin (M0 + 3), α m (x 1) * (ε / (4 * (W_int + 1))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => h_term m) (abs_nonneg _)
          _ = |w x| * ((∑ m : Fin (M0 + 3), α m (x 1)) * (ε / (4 * (W_int + 1)))) := by
              rw [Finset.sum_mul]
          _ ≤ ‖w x‖ * (1 * (ε / (4 * (W_int + 1)))) := by
              rw [Real.norm_eq_abs]
              gcongr
              exact hα_sum_le (x 1)
          _ = ‖w x‖ * (ε / (4 * (W_int + 1))) := by ring
      calc |∫ x in Ω, ∑ m : Fin (M0 + 3), (w x * (α m (x 1) * Dφ x) - w x * (dψ₀ m (x 0) * α m (x 1)))|
          ≤ ∫ x in Ω, |∑ m : Fin (M0 + 3), (w x * (α m (x 1) * Dφ x) - w x * (dψ₀ m (x 0) * α m (x 1)))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in Ω, ‖w x‖ * (ε / (4 * (W_int + 1))) := by
            refine setIntegral_mono_on ?_ (hw.norm.mul_const _) isOpen_Ω.measurableSet fun x _ => hpt x
            exact (integrable_finsetSum _ fun m _ => (hαD_int_w m).sub (hαdψ_int_w m)).abs
        _ = W_int * (ε / (4 * (W_int + 1))) := by
            rw [integral_mul_const]
        _ ≤ ε / 4 := by
            have hle : W_int / (W_int + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            calc W_int * (ε / (4 * (W_int + 1))) = (ε / 4) * (W_int / (W_int + 1)) := by
                  have hW1 : W_int + 1 ≠ 0 := by linarith
                  field_simp
              _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
              _ = ε / 4 := mul_one _
    -- Step B: replace α m (x 1) with c m * ρ m (x 1)
    have hstepB :
        |(∑ m : Fin (M0 + 3), ∫ x in Ω, w x * (dψ₀ m (x 0) * α m (x 1))) -
          (∑ m : Fin (M0 + 3), ∫ x in Ω, w x * (c m * (dψ₀ m (x 0) * ρ m (x 1))))| ≤
          ε / 4 := by
      have hterm_B : ∀ m : Fin (M0 + 3),
          |(∫ x in Ω, w x * (dψ₀ m (x 0) * α m (x 1))) -
            (∫ x in Ω, w x * (c m * (dψ₀ m (x 0) * ρ m (x 1))))| ≤
            c m * (80 * h * (M_Dφ + 1)) := by
        intro m
        let Φm : Space 1 → ℝ := fun x => dψ₀ m (x 0) * Θ m (x 1)
        have hΦm_test : IsSmoothTest Ω Φm :=
          isSmoothTest_prod (dψ₀ m) (Θ m) (hdψ₀_smooth m) (hΘ_smooth m) (hdψ₀_tsupp m) (hΘ_tsupp_Ioo m)
        have hwg1 := hwg 1 Φm hΦm_test
        have hfd1 : ∀ x : Space 1, fderiv ℝ Φm x (PiLp.single 2 1 1) =
            dψ₀ m (x 0) * (α m (x 1) - c m * ρ m (x 1)) := fun x => by
          rw [fderiv_prod_bump_one (dψ₀ m) (Θ m) (hdψ₀_smooth m) (hΘ_smooth m) x,
            (hΘ_deriv m (x 1)).deriv]
        have hdiff_eq : (∫ x in Ω, w x * (dψ₀ m (x 0) * α m (x 1))) -
            (∫ x in Ω, w x * (c m * (dψ₀ m (x 0) * ρ m (x 1)))) =
            -(∫ x in Ω, g x 1 * Φm x) := by
          rw [← integral_sub (hαdψ_int_w m) (hρdψ_int_w m)]
          have hfn : (fun x : Space 1 => w x * (dψ₀ m (x 0) * α m (x 1)) -
              w x * (c m * (dψ₀ m (x 0) * ρ m (x 1)))) =
              fun x => w x * fderiv ℝ Φm x (PiLp.single 2 1 1) := by
            ext x; rw [hfd1 x]; ring
          rw [hfn, hwg1]
        rw [hdiff_eq, abs_neg]
        let box_m : Set (Space 1) := e2 ⁻¹' (Set.Ioo 0 1 ×ˢ Set.Icc (z m - h) (z m + h))
        have hbox_meas : MeasurableSet box_m :=
          (isOpen_Ioo.measurableSet.prod measurableSet_Icc).preimage mp_e2.measurable
        have hbox_sub : box_m ⊆ Ω := fun x hx => by
          rw [Set.mem_preimage, e2_apply, Set.mem_prod] at hx
          exact ⟨hx.1.1, hx.1.2, lt_of_lt_of_le (hz_in_Ioo m).1 hx.2.1,
            lt_of_le_of_lt hx.2.2 (hz_in_Ioo m).2⟩
        have hmv : volume box_m = ENNReal.ofReal (2 * h) := by
          rw [mp_e2.measure_preimage (isOpen_Ioo.measurableSet.prod measurableSet_Icc).nullMeasurableSet,
            Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Icc, sub_zero,
            ENNReal.ofReal_one, one_mul]
          congr 1
          ring
        have hvol_box : volume.real box_m ≤ 2 * h := by
          rw [measureReal_def, hmv, ENNReal.toReal_ofReal (by linarith)]
        have h_outside : ∀ x ∈ Ω, x ∉ box_m → g x 1 * Φm x = 0 := fun x hx hnb => by
          by_cases hx0 : dψ₀ m (x 0) = 0
          · simp [Φm, hx0]
          · have hx0_mem : x 0 ∈ Set.Ioo 0 1 := ⟨hx.1, hx.2.1⟩
            by_cases hx1 : Θ m (x 1) = 0
            · simp [Φm, hx1]
            · have hx1_mem : x 1 ∈ Set.Icc (z m - h) (z m + h) :=
                hΘ_tsupp m (subset_tsupport _ hx1)
              exfalso
              exact hnb (by
                rw [Set.mem_preimage, e2_apply, Set.mem_prod]
                exact ⟨hx0_mem, hx1_mem⟩)
        have hint_g1 : Integrable (fun x : Space 1 => g x 1 * Φm x) (volume.restrict Ω) := by
          have hg1 : IntegrableOn (fun x => g x 1) Ω volume :=
            (coordCLM 1).integrable_comp hg
          exact integrable_of_continuous_mul hg1 Φm hΦm_test.1.continuous
        have hbox_ind_int : Integrable (box_m.indicator fun _ : Space 1 => 20 * c m * M_Dφ)
            (volume.restrict Ω) := by
          refine (integrableOn_const (hs := volume_Ω_lt_top.ne) (C := 20 * c m * M_Dφ)).indicator
            hbox_meas
        have hae_le : ∀ᵐ x ∂(volume.restrict Ω),
            |g x 1 * Φm x| ≤ box_m.indicator (fun _ => 20 * c m * M_Dφ) x := by
          filter_upwards [ae_restrict_mem isOpen_Ω.measurableSet, hg_bound] with x hx hgx
          by_cases hxb : x ∈ box_m
          · rw [Set.indicator_of_mem hxb, abs_mul]
            have hg1_le : |g x 1| ≤ 10 := by
              have h1 : |g x 1| = ‖g x 1‖ := (Real.norm_eq_abs _).symm
              rw [h1]
              exact (PiLp.norm_apply_le (g x) 1).trans hgx
            have hΦ_le : |Φm x| ≤ M_Dφ * (2 * c m) := by
              dsimp [Φm]
              rw [abs_mul]
              exact mul_le_mul (hM_Dφ (toS1 (x 0) (z m))) (hΘ_bound m (x 1))
                (abs_nonneg _) hM_Dφ_nn
            calc |g x 1| * |Φm x| ≤ 10 * (M_Dφ * (2 * c m)) :=
                  mul_le_mul hg1_le hΦ_le (abs_nonneg _) (by norm_num)
              _ = 20 * c m * M_Dφ := by ring
          · rw [Set.indicator_of_notMem hxb, h_outside x hx hxb, abs_zero]
        have hint_ind_val : ∫ x in Ω, box_m.indicator (fun _ => 20 * c m * M_Dφ) x ≤
            c m * (80 * h * (M_Dφ + 1)) := by
          have h_fac : (fun x : Space 1 => box_m.indicator (fun _ => 20 * c m * M_Dφ) x) =
              fun x => (20 * c m * M_Dφ) * box_m.indicator (fun _ => (1 : ℝ)) x := by
            ext x
            by_cases hx : x ∈ box_m <;> simp [hx]
          have hbox_lt_top : volume box_m < ⊤ := by rw [hmv]; exact ENNReal.ofReal_lt_top
          have h_one_int : Integrable (box_m.indicator fun _ : Space 1 => (1 : ℝ)) volume :=
            (integrableOn_const (hs := hbox_lt_top.ne) (C := (1 : ℝ))).integrable_indicator hbox_meas
          have h_ind_le : ∫ x in Ω, box_m.indicator (fun _ : Space 1 => (1 : ℝ)) x ≤ 2 * h := by
            calc ∫ x in Ω, box_m.indicator (fun _ : Space 1 => (1 : ℝ)) x
                ≤ ∫ x, box_m.indicator (fun _ : Space 1 => (1 : ℝ)) x :=
                  setIntegral_le_integral h_one_int
                    (ae_of_all _ fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
              _ = ∫ x in box_m, (1 : ℝ) := integral_indicator hbox_meas
              _ = volume.real box_m := setIntegral_one_eq_measureReal
              _ ≤ 2 * h := hvol_box
          calc ∫ x in Ω, box_m.indicator (fun _ => 20 * c m * M_Dφ) x
              = (20 * c m * M_Dφ) * ∫ x in Ω, box_m.indicator (fun _ : Space 1 => (1 : ℝ)) x := by
                rw [h_fac, integral_const_mul]
            _ ≤ (20 * c m * M_Dφ) * (2 * h) :=
                mul_le_mul_of_nonneg_left h_ind_le
                  (mul_nonneg (mul_nonneg (by norm_num) (hc_nn m)) hM_Dφ_nn)
            _ = c m * (40 * h * M_Dφ) := by ring
            _ ≤ c m * (80 * h * (M_Dφ + 1)) := by
                refine mul_le_mul_of_nonneg_left ?_ (hc_nn m)
                nlinarith [hh_pos, hM_Dφ_nn]
        calc |∫ x in Ω, g x 1 * Φm x| ≤ ∫ x in Ω, |g x 1 * Φm x| := abs_integral_le_integral_abs
          _ ≤ ∫ x in Ω, box_m.indicator (fun _ => 20 * c m * M_Dφ) x :=
              integral_mono_ae hint_g1.abs hbox_ind_int hae_le
          _ ≤ c m * (80 * h * (M_Dφ + 1)) := hint_ind_val
      rw [← Finset.sum_sub_distrib]
      calc |∑ m : Fin (M0 + 3), ((∫ x in Ω, w x * (dψ₀ m (x 0) * α m (x 1))) -
              (∫ x in Ω, w x * (c m * (dψ₀ m (x 0) * ρ m (x 1)))))|
          ≤ ∑ m : Fin (M0 + 3), |(∫ x in Ω, w x * (dψ₀ m (x 0) * α m (x 1))) -
              (∫ x in Ω, w x * (c m * (dψ₀ m (x 0) * ρ m (x 1))))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m : Fin (M0 + 3), c m * (80 * h * (M_Dφ + 1)) :=
            Finset.sum_le_sum fun m _ => hterm_B m
        _ = (∑ m : Fin (M0 + 3), c m) * (80 * h * (M_Dφ + 1)) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (80 * h * (M_Dφ + 1)) :=
            mul_le_mul_of_nonneg_right hc_sum_le (by positivity)
        _ ≤ ε / 4 := by
            rw [one_mul]
            exact hM0.2.2.2
    -- Step C: bound |- ∑ m, ∫ w * (c m * (dψ₀ m * ρ m))| ≤ (∫ φ) + ε / 4
    have hstepC :
        |- ∑ m : Fin (M0 + 3), ∫ x in Ω, w x * (c m * (dψ₀ m (x 0) * ρ m (x 1)))| ≤
          (∫ x in Ω, φ x) + ε / 4 := by
      rw [abs_neg]
      have hterm_C : ∀ m : Fin (M0 + 3),
          |∫ x in Ω, w x * (c m * (dψ₀ m (x 0) * ρ m (x 1)))| ≤
            ∫ x in Ω, ψ₀ m (x 0) * (c m * ρ m (x 1)) := by
        intro m
        let Ψm : Space 1 → ℝ := fun x => ψ₀ m (x 0) * ρ m (x 1)
        have hΨm_test : IsSmoothTest Ω Ψm :=
          isSmoothTest_prod (ψ₀ m) (ρ m) (hψ₀_smooth m) (hρ_smooth m) (hψ₀_tsupp m) (hρ_tsupp_Ioo m)
        have hwg0 := hwg 0 Ψm hΨm_test
        have hfd0 : ∀ x : Space 1, fderiv ℝ Ψm x (PiLp.single 2 0 1) = dψ₀ m (x 0) * ρ m (x 1) :=
          fun x => by
            rw [fderiv_prod_bump_zero (ψ₀ m) (ρ m) (hψ₀_smooth m) (hρ_smooth m) x, hψ₀_deriv m (x 0)]
        have hpull : (fun x : Space 1 => w x * (c m * (dψ₀ m (x 0) * ρ m (x 1)))) =
            fun x => c m * (w x * fderiv ℝ Ψm x (PiLp.single 2 0 1)) := by
          ext x; rw [hfd0 x]; ring
        rw [hpull, integral_const_mul, hwg0, abs_mul, abs_of_nonneg (hc_nn m), abs_neg]
        have hg0_int : Integrable (fun x : Space 1 => g x 0 * Ψm x) (volume.restrict Ω) := by
          have hg0 : IntegrableOn (fun x => g x 0) Ω volume :=
            (coordCLM 0).integrable_comp hg
          exact integrable_of_continuous_mul hg0 Ψm hΨm_test.1.continuous
        have hΨm_int : Integrable Ψm (volume.restrict Ω) :=
          (hΨm_test.1.continuous.integrable_of_hasCompactSupport hΨm_test.2.1).integrableOn
        have hae_g0 : ∀ᵐ x ∂(volume.restrict Ω), |g x 0 * Ψm x| ≤ Ψm x := by
          have h_ae_U : ∀ᵐ x ∂(volume.restrict Ω), x ∈ Ω ∩ denseCrossU → ‖g x‖ ≤ 1 := by
            have h1 := ae_restrict_iff' (μ := volume) (s := Ω ∩ denseCrossU)
              (isOpen_Ω.inter ((isOpen_denseOpenG.preimage (PiLp.continuous_apply 2 _ 0)).union
                (isOpen_denseOpenG.preimage (PiLp.continuous_apply 2 _ 1)))).measurableSet |>.mp hg_U
            exact ae_restrict_of_ae (by filter_upwards [h1] with x hx ⟨hxΩ, hxU⟩; exact hx ⟨hxΩ, hxU⟩)
          filter_upwards [ae_restrict_mem isOpen_Ω.measurableSet, h_ae_U] with x hxΩ hxU
          by_cases hρ0 : ρ m (x 1) = 0
          · simp [Ψm, hρ0]
          · have hx1_G : x 1 ∈ denseOpenG := (hρ_tsupp m (subset_tsupport _ hρ0)).1
            have hgx : ‖g x‖ ≤ 1 := hxU ⟨hxΩ, Or.inr hx1_G⟩
            have hg0_le : |g x 0| ≤ 1 := by
              have h1 : |g x 0| = ‖g x 0‖ := (Real.norm_eq_abs _).symm
              rw [h1]
              exact (PiLp.norm_apply_le (g x) 0).trans hgx
            have hΨ_nn : 0 ≤ Ψm x := mul_nonneg (hφ_nn _) (hρ_nn m (x 1))
            rw [abs_mul, abs_of_nonneg hΨ_nn]
            exact mul_le_of_le_one_left hΨ_nn hg0_le
        have h_abs_le : |∫ x in Ω, g x 0 * Ψm x| ≤ ∫ x in Ω, Ψm x :=
          (abs_integral_le_integral_abs).trans (integral_mono_ae hg0_int.abs hΨm_int hae_g0)
        calc c m * |∫ x in Ω, g x 0 * Ψm x| ≤ c m * ∫ x in Ω, Ψm x :=
              mul_le_mul_of_nonneg_left h_abs_le (hc_nn m)
          _ = ∫ x in Ω, c m * Ψm x := (integral_const_mul _ _).symm
          _ = ∫ x in Ω, ψ₀ m (x 0) * (c m * ρ m (x 1)) := by
              congr 1; ext x; dsimp [Ψm]; ring
      have h_fub : ∀ m : Fin (M0 + 3),
          (∫ x in Ω, ψ₀ m (x 0) * (c m * ρ m (x 1))) =
            ∫ x in Ω, ψ₀ m (x 0) * α m (x 1) := by
        intro m
        let f1 : ℝ → ℝ := ψ₀ m
        let f2a : ℝ → ℝ := fun y => c m * ρ m y
        let f2b : ℝ → ℝ := α m
        have hf_eq : ∀ (g2 : ℝ → ℝ),
            (∫ x in Ω, f1 (x 0) * g2 (x 1)) =
              (∫ t in Set.Ioo (0 : ℝ) 1, f1 t) * (∫ y in Set.Ioo (0 : ℝ) 1, g2 y) := by
          intro g2
          have heq : (fun x : Space 1 => f1 (x 0) * g2 (x 1)) =
              fun x => (fun p : ℝ × ℝ => f1 p.1 * g2 p.2) (e2 x) := by
            ext x
            simp [e2_apply]
          rw [omega_eq_e2_preimage, heq, mp_e2.setIntegral_preimage_emb e2.measurableEmbedding
            (fun p : ℝ × ℝ => f1 p.1 * g2 p.2) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)]
          rw [Measure.volume_eq_prod, setIntegral_prod_mul]
        rw [hf_eq f2a, hf_eq f2b]
        congr 1
        have hρ_set : ∫ y in Set.Ioo (0 : ℝ) 1, c m * ρ m y = c m := by
          rw [integral_const_mul]
          have hset : ∫ y in Set.Ioo (0 : ℝ) 1, ρ m y = ∫ y, ρ m y :=
            setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
              notMem_tsupport_iff_eventuallyEq.mp (fun hm => hy (hρ_tsupp_Ioo m hm)) |>.eq_of_nhds
          rw [hset, hρ_int m, mul_one]
        have hα_set : ∫ y in Set.Ioo (0 : ℝ) 1, α m y = c m :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
            notMem_tsupport_iff_eventuallyEq.mp (fun hm => hy
              (⟨lt_of_lt_of_le (hz_in_Ioo m).1 (hα_supp m hm).1,
                lt_of_le_of_lt (hα_supp m hm).2 (hz_in_Ioo m).2⟩ : y ∈ Set.Ioo (0 : ℝ) 1)) |>.eq_of_nhds).trans
              (hc_eq m)
        rw [hρ_set, hα_set]
      have h_main_sum : ∑ m : Fin (M0 + 3), ∫ x in Ω, ψ₀ m (x 0) * α m (x 1) ≤
          (∫ x in Ω, φ x) + ε / 4 := by
        have hψα_int : ∀ m, Integrable (fun x : Space 1 => ψ₀ m (x 0) * α m (x 1)) (volume.restrict Ω) := by
          intro m
          have hc : Continuous fun x : Space 1 => ψ₀ m (x 0) * α m (x 1) :=
            ((hψ₀_smooth m).continuous.comp (PiLp.continuous_apply 2 _ 0)).mul
              ((hα_smooth m).continuous.comp (PiLp.continuous_apply 2 _ 1))
          exact hc.continuousOn.integrableOn_compact isBounded_Ω.isCompact_closure |>.mono_set subset_closure
        have hφα_int : ∀ m, Integrable (fun x : Space 1 => φ x * α m (x 1)) (volume.restrict Ω) := by
          intro m
          have hc : Continuous fun x : Space 1 => φ x * α m (x 1) :=
            hφ.1.continuous.mul ((hα_smooth m).continuous.comp (PiLp.continuous_apply 2 _ 1))
          exact hc.continuousOn.integrableOn_compact isBounded_Ω.isCompact_closure |>.mono_set subset_closure
        have hφ_eq_int : ∫ x in Ω, φ x = ∑ m : Fin (M0 + 3), ∫ x in Ω, φ x * α m (x 1) := by
          have hfn : φ = fun x : Space 1 => ∑ m : Fin (M0 + 3), φ x * α m (x 1) := by
            ext x
            rw [← Finset.mul_sum]
            by_cases hx : x ∈ tsupport φ
            · have hx1 : x 1 ∈ Set.Icc a' b' := ⟨le_trans (min_le_left _ _) (hmin1 hx),
                le_trans (hmax1 hx) (le_max_left _ _)⟩
              rw [hα_sum (x 1) hx1, mul_one]
            · have h0 : φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
              simp [h0]
          conv_lhs => rw [hfn]
          exact integral_finsetSum _ fun m _ => hφα_int m
        have hdiff_le : |(∑ m : Fin (M0 + 3), ∫ x in Ω, ψ₀ m (x 0) * α m (x 1)) - ∫ x in Ω, φ x| ≤
            ε / 4 := by
          rw [hφ_eq_int, ← Finset.sum_sub_distrib]
          simp_rw [← integral_sub (hψα_int _) (hφα_int _)]
          have h_sum_int :
              (∑ m : Fin (M0 + 3), ∫ x in Ω, (ψ₀ m (x 0) * α m (x 1) - φ x * α m (x 1))) =
                ∫ x in Ω, ∑ m : Fin (M0 + 3), (ψ₀ m (x 0) * α m (x 1) - φ x * α m (x 1)) :=
            (integral_finsetSum _ fun m _ => (hψα_int m).sub (hφα_int m)).symm
          rw [h_sum_int]
          have hpt : ∀ x : Space 1,
              |∑ m : Fin (M0 + 3), (ψ₀ m (x 0) * α m (x 1) - φ x * α m (x 1))| ≤ ε / 4 := fun x => by
            have h_eq : ∑ m : Fin (M0 + 3), (ψ₀ m (x 0) * α m (x 1) - φ x * α m (x 1)) =
                ∑ m : Fin (M0 + 3), α m (x 1) * (ψ₀ m (x 0) - φ x) := by
              refine Finset.sum_congr rfl fun m _ => ?_; ring
            rw [h_eq]
            have hterm : ∀ m, |α m (x 1) * (ψ₀ m (x 0) - φ x)| ≤ α m (x 1) * (ε / 4) := fun m => by
              rw [abs_mul, abs_of_nonneg (hα_nn m (x 1))]
              by_cases hm : α m (x 1) = 0
              · simp [α, hm]
              · have hmem : x 1 ∈ Set.Icc (z m - h) (z m + h) := hα_supp m (subset_tsupport _ hm)
                have hdist : |z m - x 1| ≤ 2 * h := by
                  rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
                have hdiff := hM0.2.2.1 (z m) (x 1) hdist (x 0)
                have hto : toS1 (x 0) (x 1) = x := by ext i; fin_cases i <;> rfl
                rw [hto] at hdiff
                exact mul_le_mul_of_nonneg_left hdiff (hα_nn m (x 1))
            calc |∑ m : Fin (M0 + 3), α m (x 1) * (ψ₀ m (x 0) - φ x)|
                ≤ ∑ m : Fin (M0 + 3), |α m (x 1) * (ψ₀ m (x 0) - φ x)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ m : Fin (M0 + 3), α m (x 1) * (ε / 4) :=
                  Finset.sum_le_sum fun m _ => hterm m
              _ = (∑ m : Fin (M0 + 3), α m (x 1)) * (ε / 4) := (Finset.sum_mul _ _ _).symm
              _ ≤ 1 * (ε / 4) := by gcongr; exact hα_sum_le (x 1)
              _ = ε / 4 := one_mul _
          calc |∫ x in Ω, ∑ m : Fin (M0 + 3), (ψ₀ m (x 0) * α m (x 1) - φ x * α m (x 1))|
              ≤ ∫ x in Ω, |∑ m : Fin (M0 + 3), (ψ₀ m (x 0) * α m (x 1) - φ x * α m (x 1))| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _x in Ω, (ε / 4) := by
                refine setIntegral_mono_on ?_ (integrableOn_const (hs := volume_Ω_lt_top.ne))
                  isOpen_Ω.measurableSet fun x _ => hpt x
                exact (integrable_finsetSum _ fun m _ => (hψα_int m).sub (hφα_int m)).abs
            _ = (volume Ω).toReal * (ε / 4) := by simp [measureReal_def]
            _ = ε / 4 := by rw [volume_Ω_toReal, one_mul]
        linarith [(abs_le.mp hdiff_le).2]
      calc |∑ m : Fin (M0 + 3), ∫ x in Ω, w x * (c m * (dψ₀ m (x 0) * ρ m (x 1)))|
          ≤ ∑ m : Fin (M0 + 3), |∫ x in Ω, w x * (c m * (dψ₀ m (x 0) * ρ m (x 1)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m : Fin (M0 + 3), ∫ x in Ω, ψ₀ m (x 0) * (c m * ρ m (x 1)) :=
            Finset.sum_le_sum fun m _ => hterm_C m
        _ = ∑ m : Fin (M0 + 3), ∫ x in Ω, ψ₀ m (x 0) * α m (x 1) :=
            Finset.sum_congr rfl fun m _ => h_fub m
        _ ≤ (∫ x in Ω, φ x) + ε / 4 := h_main_sum
    have tri : ∀ (I0 Sα Sρ B : ℝ),
        |I0 - (-Sα)| ≤ ε / 4 → |Sα - Sρ| ≤ ε / 4 → |-Sρ| ≤ B + ε / 4 → |I0| ≤ B + ε := by
      intro I0 Sα Sρ B hA' hB' hC'
      calc |I0|
          = |(-Sρ) + ((I0 - (-Sα)) + -(Sα - Sρ))| := by congr 1; ring
        _ ≤ |-Sρ| + |(I0 - (-Sα)) + -(Sα - Sρ)| := abs_add_le _ _
        _ ≤ |-Sρ| + (|I0 - (-Sα)| + |-(Sα - Sρ)|) := by gcongr; exact abs_add_le _ _
        _ = |-Sρ| + |I0 - (-Sα)| + |Sα - Sρ| := by rw [abs_neg (Sα - Sρ), add_assoc]
        _ ≤ (B + ε / 4) + ε / 4 + ε / 4 := by gcongr
        _ ≤ B + ε := by linarith
    exact tri _ _ _ _ hstepA hstepB hstepC
  by_contra hlt
  push Not at hlt
  have h1 := h_all_eps ((|∫ x in Ω, g x 0 * φ x| - ∫ x in Ω, φ x) / 2) (by linarith)
  linarith

private lemma weakGrad_one_bound {w : Space 1 → ℝ} {g : Space 1 → Space 1}
    (hw : IntegrableOn w Ω volume) (hg : IntegrableOn g Ω volume)
    (hwg : HasWeakGradient Ω w g)
    (hg_bound : ∀ᵐ x ∂(volume.restrict Ω), ‖g x‖ ≤ 10)
    (hg_U : ∀ᵐ x ∂(volume.restrict (Ω ∩ denseCrossU)), ‖g x‖ ≤ 1)
    (φ : Space 1 → ℝ) (hφ : IsSmoothTest Ω φ) (hφ_nn : ∀ x, 0 ≤ φ x) :
    |∫ x in Ω, g x 1 * φ x| ≤ ∫ x in Ω, φ x := by
  let w' : Space 1 → ℝ := fun x => w (swapSpace x)
  let g' : Space 1 → Space 1 := fun x => swapSpace (g (swapSpace x))
  let φ' : Space 1 → ℝ := fun x => φ (swapSpace x)
  have hΩ_pre : swapSpace ⁻¹' Ω = Ω := by
    ext x
    simp only [Set.mem_preimage, Ω, Set.mem_ofPred_eq, swapSpace_apply_zero, swapSpace_apply_one]
    tauto
  have hU_pre : swapSpace ⁻¹' denseCrossU = denseCrossU := by
    ext x
    simp only [Set.mem_preimage, denseCrossU, Set.mem_ofPred_eq, swapSpace_apply_zero,
      swapSpace_apply_one]
    tauto
  have hΩU_pre : swapSpace ⁻¹' (Ω ∩ denseCrossU) = Ω ∩ denseCrossU := by
    ext x
    have h1 := Set.ext_iff.mp hΩ_pre x
    have h2 := Set.ext_iff.mp hU_pre x
    simp only [Set.mem_preimage, Set.mem_inter_iff] at h1 h2 ⊢
    tauto
  have hw' : IntegrableOn w' Ω volume := by
    have h := (mp_swapSpace.integrableOn_comp_preimage swapSpace.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hw
    simpa [w', hΩ_pre, Function.comp_def] using h
  have hg' : IntegrableOn g' Ω volume := by
    have h1 : IntegrableOn (fun x => g (swapSpace x)) Ω volume := by
      have h := (mp_swapSpace.integrableOn_comp_preimage swapSpace.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hg
      simpa [hΩ_pre, Function.comp_def] using h
    exact swapSpace.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp h1
  have hwg' : HasWeakGradient Ω w' g' := by
    intro i ψ hψ
    let ψ_s : Space 1 → ℝ := fun x => ψ (swapSpace x)
    have hψ_s : IsSmoothTest Ω ψ_s := by
      refine ⟨hψ.1.comp swapSpace.toContinuousLinearEquiv.contDiff, ?_, ?_⟩
      · have hts : tsupport ψ_s ⊆ swapSpace ⁻¹' tsupport ψ :=
          closure_minimal (fun x hx => subset_tsupport ψ hx)
            ((isClosed_tsupport ψ).preimage swapSpace.continuous)
        exact (swapSpace.toHomeomorph.isCompact_preimage.mpr hψ.2.1).of_isClosed_subset
          (isClosed_tsupport ψ_s) hts
      · have hts : tsupport ψ_s ⊆ swapSpace ⁻¹' tsupport ψ :=
          closure_minimal (fun x hx => subset_tsupport ψ hx)
            ((isClosed_tsupport ψ).preimage swapSpace.continuous)
        refine hts.trans ?_
        rw [← hΩ_pre]
        exact Set.preimage_mono hψ.2.2
    let j : Fin 2 := if i = 0 then 1 else 0
    have hj_swap : swapSpace.toContinuousLinearMap (PiLp.single 2 j 1) = PiLp.single 2 i 1 := by
      fin_cases i <;> ext k <;> fin_cases k <;>
        simp [j, swapSpace_apply_zero, swapSpace_apply_one]
    have hfd_eq : ∀ x : Space 1,
        fderiv ℝ ψ x (PiLp.single 2 i 1) =
          fderiv ℝ ψ_s (swapSpace x) (PiLp.single 2 j 1) := fun x => by
      have h_diff : HasFDerivAt ψ_s ((fderiv ℝ ψ (swapSpace (swapSpace x))).comp swapSpace.toContinuousLinearMap)
          (swapSpace x) := by
        have hd := (hψ.1.differentiable (by simp)).differentiableAt (x := swapSpace (swapSpace x)) |>.hasFDerivAt
        exact hd.comp (swapSpace x) swapSpace.toContinuousLinearMap.hasFDerivAt
      rw [h_diff.fderiv, ContinuousLinearMap.comp_apply, swapSpace_invol, hj_swap]
    have hL : ∫ x in Ω, w' x * fderiv ℝ ψ x (PiLp.single 2 i 1) =
        ∫ y in Ω, w y * fderiv ℝ ψ_s y (PiLp.single 2 j 1) := by
      have heq : (fun x : Space 1 => w' x * fderiv ℝ ψ x (PiLp.single 2 i 1)) =
          fun x => (fun y : Space 1 => w y * fderiv ℝ ψ_s y (PiLp.single 2 j 1)) (swapSpace x) := by
        ext x; simp [w', hfd_eq x]
      conv_lhs => rw [heq, ← hΩ_pre]
      exact mp_swapSpace.setIntegral_preimage_emb
        swapSpace.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun y : Space 1 => w y * fderiv ℝ ψ_s y (PiLp.single 2 j 1)) Ω
    have hR : ∫ x in Ω, g' x i * ψ x = ∫ y in Ω, g y j * ψ_s y := by
      have hgi : ∀ x : Space 1, g' x i = g (swapSpace x) j := fun x => by
        fin_cases i <;> simp [g', j, swapSpace_apply_zero, swapSpace_apply_one]
      have heq : (fun x : Space 1 => g' x i * ψ x) =
          fun x => (fun y : Space 1 => g y j * ψ_s y) (swapSpace x) := by
        ext x; simp [hgi x, ψ_s, swapSpace_invol]
      conv_lhs => rw [heq, ← hΩ_pre]
      exact mp_swapSpace.setIntegral_preimage_emb
        swapSpace.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun y : Space 1 => g y j * ψ_s y) Ω
    rw [hL, hR]
    exact hwg j ψ_s hψ_s
  have hΩ_meas : MeasurableSet Ω := isOpen_Ω.measurableSet
  have hΩU_meas : MeasurableSet (Ω ∩ denseCrossU) :=
    (isOpen_Ω.inter ((isOpen_denseOpenG.preimage (PiLp.continuous_apply 2 _ 0)).union
      (isOpen_denseOpenG.preimage (PiLp.continuous_apply 2 _ 1)))).measurableSet
  have mp_Ω : MeasurePreserving swapSpace (volume.restrict Ω) (volume.restrict Ω) := by
    have h := mp_swapSpace.restrict_preimage_emb
      swapSpace.toHomeomorph.toMeasurableEquiv.measurableEmbedding Ω
    simpa [hΩ_pre] using h
  have mp_ΩU : MeasurePreserving swapSpace (volume.restrict (Ω ∩ denseCrossU))
      (volume.restrict (Ω ∩ denseCrossU)) := by
    have h := mp_swapSpace.restrict_preimage_emb
      swapSpace.toHomeomorph.toMeasurableEquiv.measurableEmbedding (Ω ∩ denseCrossU)
    simpa [hΩU_pre] using h
  have hg'_bound : ∀ᵐ x ∂(volume.restrict Ω), ‖g' x‖ ≤ 10 := by
    filter_upwards [mp_Ω.quasiMeasurePreserving.ae hg_bound] with x hx
    simpa [g', swapSpace.norm_map] using hx
  have hg'_U : ∀ᵐ x ∂(volume.restrict (Ω ∩ denseCrossU)), ‖g' x‖ ≤ 1 := by
    filter_upwards [mp_ΩU.quasiMeasurePreserving.ae hg_U] with x hx
    simpa [g', swapSpace.norm_map] using hx
  have hφ' : IsSmoothTest Ω φ' := by
    refine ⟨hφ.1.comp swapSpace.toContinuousLinearEquiv.contDiff, ?_, ?_⟩
    · have hts : tsupport φ' ⊆ swapSpace ⁻¹' tsupport φ :=
        closure_minimal (fun x hx => subset_tsupport φ hx)
          ((isClosed_tsupport φ).preimage swapSpace.continuous)
      exact (swapSpace.toHomeomorph.isCompact_preimage.mpr hφ.2.1).of_isClosed_subset
        (isClosed_tsupport φ') hts
    · have hts : tsupport φ' ⊆ swapSpace ⁻¹' tsupport φ :=
        closure_minimal (fun x hx => subset_tsupport φ hx)
          ((isClosed_tsupport φ).preimage swapSpace.continuous)
      refine hts.trans ?_
      rw [← hΩ_pre]
      exact Set.preimage_mono hφ.2.2
  have hbound := weakGrad_zero_bound hw' hg' hwg' hg'_bound hg'_U φ' hφ' fun x => hφ_nn (swapSpace x)
  have hL : ∫ x in Ω, g' x 0 * φ' x = ∫ y in Ω, g y 1 * φ y := by
    have heq : (fun x : Space 1 => g' x 0 * φ' x) =
        fun x => (fun y : Space 1 => g y 1 * φ y) (swapSpace x) := by
      ext x; simp [g', φ', swapSpace_apply_zero]
    conv_lhs => rw [heq, ← hΩ_pre]
    exact mp_swapSpace.setIntegral_preimage_emb
      swapSpace.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun y : Space 1 => g y 1 * φ y) Ω
  have hR : ∫ x in Ω, φ' x = ∫ y in Ω, φ y := by
    conv_lhs => rw [← hΩ_pre]
    exact mp_swapSpace.setIntegral_preimage_emb
      swapSpace.toHomeomorph.toMeasurableEquiv.measurableEmbedding φ Ω
  rw [hL, hR] at hbound
  exact hbound

private lemma coord_ae_le_one {g : Space 1 → Space 1}
    (hg : IntegrableOn g Ω volume)
    (h_test : ∀ φ : Space 1 → ℝ, IsSmoothTest Ω φ → (∀ x, 0 ≤ φ x) →
      |∫ x in Ω, g x 0 * φ x| ≤ ∫ x in Ω, φ x) :
    ∀ᵐ x₀ ∂(volume.restrict Ω), |g x₀ 0| ≤ 1 := by
  let g_ext : Space 1 → ℝ := Ω.indicator fun x => g x 0
  have hg0 : IntegrableOn (fun x => g x 0) Ω volume :=
    (coordCLM 0).integrable_comp hg
  have hg_ext_loc : LocallyIntegrable g_ext volume :=
    (hg0.integrable_indicator isOpen_Ω.measurableSet).locallyIntegrable
  let bSeq : ℕ → ContDiffBump (0 : Space 1) := fun k =>
    ⟨1 / ((k : ℝ) + 2), 2 / ((k : ℝ) + 2), by positivity, by
      rw [div_lt_div_iff_of_pos_right (by positivity)]; norm_num⟩
  have hb_tendsto : Tendsto (fun k => (bSeq k).rOut) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => (2 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [bSeq] using h0
  have hb_ratio : ∀ᶠ k in atTop, (bSeq k).rOut ≤ 2 * (bSeq k).rIn :=
    Eventually.of_forall fun k => by dsimp [bSeq]; ring_nf; rfl
  have hae_conv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := volume) hb_tendsto hb_ratio hg_ext_loc
  filter_upwards [ae_restrict_mem isOpen_Ω.measurableSet, ae_restrict_of_ae hae_conv] with x₀ hx₀ hconv
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp isOpen_Ω x₀ hx₀
  have h_ev : ∀ᶠ k in atTop, |(bSeq k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g_ext <| x₀| ≤ 1 := by
    obtain ⟨K, hK⟩ := exists_nat_gt (4 / r₀)
    refine eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
    have hrOut_lt : (bSeq k).rOut < r₀ := by
      have hk1 : 4 / r₀ < (k : ℝ) + 2 := lt_of_lt_of_le hK (by exact_mod_cast (by omega : K ≤ k + 2))
      dsimp [bSeq]
      rw [div_lt_iff₀ (by positivity)]
      have hmul : 4 < ((k : ℝ) + 2) * r₀ := (div_lt_iff₀ hr₀).mp hk1
      linarith
    let φk : Space 1 → ℝ := fun x => (bSeq k).normed volume (x₀ - x)
    have hφk_test : IsSmoothTest Ω φk := by
      have hc : ContDiff ℝ ∞ φk :=
        ((bSeq k).contDiff_normed).comp (contDiff_const.sub contDiff_id)
      have hts : tsupport φk ⊆ Ω := by
        have h1 : tsupport φk ⊆ Metric.closedBall x₀ (bSeq k).rOut := by
          refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
          rw [Function.mem_support] at hx
          have hmem : x₀ - x ∈ Function.support ((bSeq k).normed volume) := hx
          rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff] at hmem
          simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hmem.le
        exact h1.trans ((Metric.closedBall_subset_ball hrOut_lt).trans hball)
      exact ⟨hc, isCompact_of_isClosed_isBounded (isClosed_tsupport _) (isBounded_Ω.subset hts), hts⟩
    have hφk_nn : ∀ x, 0 ≤ φk x := fun x => (bSeq k).nonneg_normed _
    have hconv_eq : ((bSeq k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g_ext) x₀ =
        ∫ x in Ω, g x 0 * φk x := by
      rw [convolution_def]
      have h_sub : (fun t : Space 1 =>
          (ContinuousLinearMap.lsmul ℝ ℝ ((bSeq k).normed volume t)) (g_ext (x₀ - t))) =
          fun t => (fun x => g_ext x * φk x) (x₀ - t) := by
        ext t
        simp [φk, mul_comm]
      rw [h_sub, integral_sub_left_eq_self (fun x => g_ext x * φk x) volume x₀]
      have h_ind : (fun x : Space 1 => g_ext x * φk x) =
          Ω.indicator fun x => g x 0 * φk x := by
        ext x
        by_cases hx : x ∈ Ω
        · simp [g_ext, hx]
        · simp [g_ext, hx]
      rw [h_ind, integral_indicator isOpen_Ω.measurableSet]
    have hφk_int_eq : ∫ x in Ω, φk x = 1 := by
      have h_zero : ∀ x ∉ Ω, φk x = 0 := fun x hx =>
        notMem_tsupport_iff_eventuallyEq.mp (fun hm => hx (hφk_test.2.2 hm)) |>.eq_of_nhds
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero h_zero]
      have h_neg : (∫ x : Space 1, φk x) = ∫ x : Space 1, (bSeq k).normed volume (x - x₀) := by
        have : φk = fun x => (bSeq k).normed volume (-(x - x₀)) := by ext x; simp [φk, neg_sub]
        rw [this]
        simp_rw [(bSeq k).normed_neg (μ := volume)]
      rw [h_neg, integral_sub_right_eq_self ((bSeq k).normed volume) x₀, (bSeq k).integral_normed]
    rw [hconv_eq]
    exact (h_test φk hφk_test hφk_nn).trans_eq hφk_int_eq
  have hconv_Ω : Tendsto (fun k => ((bSeq k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g_ext) x₀)
      atTop (𝓝 (g x₀ 0)) := by
    simpa [g_ext, hx₀] using hconv
  exact le_of_tendsto (hconv_Ω.abs) h_ev

end OMA_mo_490048_aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490048.main) := by
  intro hmain
  have h_pos_v : ∀ᵐ x ∂(volume.restrict OMA_mo_490048_aux.Ω), 0 < OMA_mo_490048_aux.badV x :=
    ae_of_all _ fun x => by dsimp [OMA_mo_490048_aux.badV]; split_ifs <;> norm_num
  obtain ⟨w, g, hw_lp, hg_lp, hwg, hg_norm⟩ :=
    hmain 1 OMA_mo_490048_aux.Ω OMA_mo_490048_aux.isOpen_Ω OMA_mo_490048_aux.isConnected_Ω
      OMA_mo_490048_aux.isBounded_Ω OMA_mo_490048_aux.hasLipschitzBoundary_Ω
      2 OMA_mo_490048_aux.badV (by norm_num) (by norm_num) OMA_mo_490048_aux.memLp_badV h_pos_v
  have : IsFiniteMeasure (volume.restrict OMA_mo_490048_aux.Ω) :=
    ⟨by simp [OMA_mo_490048_aux.volume_Ω_lt_top]⟩
  have hw_int : IntegrableOn w OMA_mo_490048_aux.Ω volume := hw_lp.integrable one_le_two
  have hg_int : IntegrableOn g OMA_mo_490048_aux.Ω volume := hg_lp.integrable one_le_two
  have hg_bound : ∀ᵐ x ∂(volume.restrict OMA_mo_490048_aux.Ω), ‖g x‖ ≤ 10 := by
    filter_upwards [hg_norm] with x hx
    rw [hx]
    dsimp [OMA_mo_490048_aux.badV]
    split_ifs <;> norm_num
  have hg_U : ∀ᵐ x ∂(volume.restrict (OMA_mo_490048_aux.Ω ∩ OMA_mo_490048_aux.denseCrossU)), ‖g x‖ ≤ 1 := by
    have h_ae : ∀ᵐ x ∂(volume.restrict (OMA_mo_490048_aux.Ω ∩ OMA_mo_490048_aux.denseCrossU)),
        ‖g x‖ = OMA_mo_490048_aux.badV x :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hg_norm
    filter_upwards [h_ae, ae_restrict_mem (OMA_mo_490048_aux.isOpen_Ω.inter ((OMA_mo_490048_aux.isOpen_denseOpenG.preimage (PiLp.continuous_apply 2 _ 0)).union (OMA_mo_490048_aux.isOpen_denseOpenG.preimage (PiLp.continuous_apply 2 _ 1)))).measurableSet] with x hx hmem
    rw [hx]
    simp [OMA_mo_490048_aux.badV, hmem.2]
  have hae0 : ∀ᵐ x ∂(volume.restrict OMA_mo_490048_aux.Ω), |g x 0| ≤ 1 :=
    OMA_mo_490048_aux.coord_ae_le_one hg_int
      (OMA_mo_490048_aux.weakGrad_zero_bound hw_int hg_int hwg hg_bound hg_U)
  have hae1 : ∀ᵐ x ∂(volume.restrict OMA_mo_490048_aux.Ω), |g x 1| ≤ 1 := by
    let g_swap : OMA.S_mo_490048.Space 1 → OMA.S_mo_490048.Space 1 :=
      fun x => OMA_mo_490048_aux.swapSpace (g x)
    have hg_swap_int : IntegrableOn g_swap OMA_mo_490048_aux.Ω volume :=
      OMA_mo_490048_aux.swapSpace.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hg_int
    have h_test : ∀ φ : OMA.S_mo_490048.Space 1 → ℝ,
        OMA.S_mo_490048.IsSmoothTest OMA_mo_490048_aux.Ω φ → (∀ x, 0 ≤ φ x) →
        |∫ x in OMA_mo_490048_aux.Ω, g_swap x 0 * φ x| ≤ ∫ x in OMA_mo_490048_aux.Ω, φ x := by
      intro φ hφ hφ_nn
      have heq : ∀ x, g_swap x 0 = g x 1 := fun x => OMA_mo_490048_aux.swapSpace_apply_zero (g x)
      simp_rw [heq]
      exact OMA_mo_490048_aux.weakGrad_one_bound hw_int hg_int hwg hg_bound hg_U φ hφ hφ_nn
    have h := OMA_mo_490048_aux.coord_ae_le_one hg_swap_int h_test
    filter_upwards [h] with x hx
    simpa [g_swap, OMA_mo_490048_aux.swapSpace_apply_zero] using hx
  have hbad : ∀ᵐ x ∂(volume.restrict (OMA_mo_490048_aux.Ω \ OMA_mo_490048_aux.denseCrossU)), False := by
    have h0 : ∀ᵐ x ∂(volume.restrict (OMA_mo_490048_aux.Ω \ OMA_mo_490048_aux.denseCrossU)),
        |g x 0| ≤ 1 := ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hae0
    have h1 : ∀ᵐ x ∂(volume.restrict (OMA_mo_490048_aux.Ω \ OMA_mo_490048_aux.denseCrossU)),
        |g x 1| ≤ 1 := ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hae1
    have hn : ∀ᵐ x ∂(volume.restrict (OMA_mo_490048_aux.Ω \ OMA_mo_490048_aux.denseCrossU)),
        ‖g x‖ = OMA_mo_490048_aux.badV x := ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hg_norm
    have hU_meas : MeasurableSet OMA_mo_490048_aux.denseCrossU :=
      ((OMA_mo_490048_aux.isOpen_denseOpenG.preimage (PiLp.continuous_apply 2 _ 0)).union
        (OMA_mo_490048_aux.isOpen_denseOpenG.preimage (PiLp.continuous_apply 2 _ 1))).measurableSet
    have hdiff_meas : MeasurableSet (OMA_mo_490048_aux.Ω \ OMA_mo_490048_aux.denseCrossU) :=
      OMA_mo_490048_aux.isOpen_Ω.measurableSet.diff hU_meas
    filter_upwards [h0, h1, hn, ae_restrict_mem hdiff_meas] with x hx0 hx1 hxn hmem
    have hnorm_sq : ‖g x‖ ^ 2 ≤ 2 := by
      rw [OMA_mo_490048_aux.norm_sq_space1]
      have h0sq : g x 0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx0]
      have h1sq : g x 1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx1]
      linarith
    have h10 : ‖g x‖ = 10 := by
      rw [hxn]
      simp [OMA_mo_490048_aux.badV, hmem.2]
    rw [h10] at hnorm_sq
    norm_num at hnorm_sq
  have hzero : volume (OMA_mo_490048_aux.Ω \ OMA_mo_490048_aux.denseCrossU) = 0 := by
    rw [← Measure.restrict_apply_univ]
    simpa using ae_iff.mp hbad
  exact OMA_mo_490048_aux.volume_Ω_sdiff_U_pos.ne' hzero

