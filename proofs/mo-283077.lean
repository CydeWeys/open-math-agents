import OMAStatements.S_mo_283077

open OMA.S_mo_283077

namespace OMA.S_mo_283077.Proof

private lemma V_symm {V : ℝ → ℝ} (hV_per : Function.Periodic V 1)
    (hV_sym : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), V (x + 1 / 2) = V (1 / 2 - x))
    (x : ℝ) : V (1 - x) = V x := by
  have hIcc : ∀ y ∈ Set.Icc (0 : ℝ) 1, V (1 - y) = V y := by
    intro y ⟨hy0, hy1⟩
    rcases eq_or_lt_of_le hy0 with rfl | hy0'
    · simpa using hV_per 0
    rcases eq_or_lt_of_le hy1 with rfl | hy1'
    · simpa using (hV_per 0).symm
    rcases lt_trichotomy y (1 / 2) with hy | rfl | hy
    · have ht := hV_sym (1 / 2 - y) ⟨by linarith, by linarith⟩
      have h1 : (1 / 2 - y) + 1 / 2 = 1 - y := by ring
      have h2 : 1 / 2 - (1 / 2 - y) = y := by ring
      rw [h1, h2] at ht
      exact ht
    · norm_num
    · have ht := hV_sym (y - 1 / 2) ⟨by linarith, by linarith⟩
      have h1 : (y - 1 / 2) + 1 / 2 = y := by ring
      have h2 : 1 / 2 - (y - 1 / 2) = 1 - y := by ring
      rw [h1, h2] at ht
      exact ht.symm
  let r := Int.fract x
  have hr0 : 0 ≤ r := Int.fract_nonneg x
  have hr1 : r < 1 := Int.fract_lt_one x
  have hx : x = r + (⌊x⌋ : ℤ) := by
    have := Int.floor_add_fract x
    linarith
  have h1 : V x = V r := by
    rw [hx]
    simpa [Int.cast_id] using hV_per.int_mul ⌊x⌋ r
  have h2 : V (1 - x) = V (1 - r) := by
    have h1x : 1 - x = (1 - r) + ((-⌊x⌋ : ℤ) : ℝ) := by push_cast; linarith
    rw [h1x]
    simpa [Int.cast_id] using hV_per.int_mul (-⌊x⌋) (1 - r)
  rw [h1, h2]
  exact hIcc r ⟨hr0, hr1.le⟩

private lemma wronskian_const {V : ℝ → ℝ} {E : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h₁ : ∀ x, SolvesAt V E u₁ v₁ x) (h₂ : ∀ x, SolvesAt V E u₂ v₂ x) (x : ℝ) :
    u₁ x * v₂ x - u₂ x * v₁ x = u₁ 0 * v₂ 0 - u₂ 0 * v₁ 0 := by
  let W : ℝ → ℝ := fun t => u₁ t * v₂ t - u₂ t * v₁ t
  have hW : ∀ t, HasDerivAt W 0 t := fun t =>
    (((h₁ t).1.mul (h₂ t).2).sub ((h₂ t).1.mul (h₁ t).2)).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun t => (hW t).differentiableAt) (fun t => (hW t).deriv) x 0

private lemma solves_linear_comb {V : ℝ → ℝ} {E : ℝ} {u v y₁ z₁ y₂ z₂ : ℝ → ℝ}
    (h : ∀ x, SolvesAt V E u v x)
    (h₁ : ∀ x, SolvesAt V E y₁ z₁ x) (h₂ : ∀ x, SolvesAt V E y₂ z₂ x)
    (hic : y₁ 0 = 1 ∧ z₁ 0 = 0 ∧ y₂ 0 = 0 ∧ z₂ 0 = 1) (x : ℝ) :
    u x = u 0 * y₁ x + v 0 * y₂ x := by
  have hw := wronskian_const h₁ h₂ x
  rw [hic.1, hic.2.1, hic.2.2.1, hic.2.2.2] at hw
  have hw1 : y₁ x * z₂ x - y₂ x * z₁ x = 1 := by linarith
  have ha := wronskian_const h h₂ x
  rw [hic.2.2.1, hic.2.2.2] at ha
  have hb := wronskian_const h₁ h x
  rw [hic.1, hic.2.1] at hb
  linear_combination -(u x) * hw1 + y₁ x * ha + y₂ x * hb

private lemma energy_bound {p g u v : ℝ → ℝ} {K G : ℝ}
    (hK : 2 ≤ K) (hG : 0 ≤ G)
    (hu : ∀ x, HasDerivAt u (v x) x)
    (hv : ∀ x, HasDerivAt v (p x * u x + g x) x)
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p x| ≤ K - 2)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ^ 2 ≤ G)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    u x ^ 2 + v x ^ 2 ≤ Real.exp K * (u 0 ^ 2 + v 0 ^ 2 + G) := by
  let φ : ℝ → ℝ := fun t => Real.exp (-K * t) * (u t ^ 2 + v t ^ 2) - G * t
  have hφ_deriv : ∀ t, HasDerivAt φ
      (Real.exp (-K * t) * (-K * (u t ^ 2 + v t ^ 2) +
        (2 * u t * v t + 2 * v t * (p t * u t + g t))) - G) t := by
    intro t
    have he : HasDerivAt (fun s => Real.exp (-K * s)) (Real.exp (-K * t) * (-K)) t := by
      have := ((hasDerivAt_id t).const_mul (-K)).exp
      simpa using this
    have huv : HasDerivAt (fun s => u s ^ 2 + v s ^ 2)
        (2 * u t * v t + 2 * v t * (p t * u t + g t)) t :=
      (((hu t).pow 2).add ((hv t).pow 2)).congr_deriv (by ring)
    have hmul := he.mul huv
    have hlin : HasDerivAt (fun s => G * s) G t := by
      simpa using (hasDerivAt_id t).const_mul G
    exact (hmul.sub hlin).congr_deriv (by ring)
  have hφ_anti : AntitoneOn φ (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
      rw [(hφ_deriv t).deriv]
      have hpt := hp t htIcc
      have hgt := hg t htIcc
      have h1 : 2 * u t * v t ≤ u t ^ 2 + v t ^ 2 := by nlinarith [sq_nonneg (u t - v t)]
      have h2 : 2 * v t * (p t * u t) ≤ |p t| * (u t ^ 2 + v t ^ 2) := by
        have hsq : |2 * v t * u t| ≤ u t ^ 2 + v t ^ 2 := by
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (u t + v t), sq_nonneg (u t - v t)]
        calc 2 * v t * (p t * u t) = p t * (2 * v t * u t) := by ring
          _ ≤ |p t * (2 * v t * u t)| := le_abs_self _
          _ = |p t| * |2 * v t * u t| := abs_mul _ _
          _ ≤ |p t| * (u t ^ 2 + v t ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      have h3 : 2 * v t * g t ≤ v t ^ 2 + g t ^ 2 := by nlinarith [sq_nonneg (v t - g t)]
      have h4 : |p t| * (u t ^ 2 + v t ^ 2) ≤ (K - 2) * (u t ^ 2 + v t ^ 2) :=
        mul_le_mul_of_nonneg_right hpt (by positivity)
      have hinner : -K * (u t ^ 2 + v t ^ 2) +
          (2 * u t * v t + 2 * v t * (p t * u t + g t)) ≤ G := by
        calc -K * (u t ^ 2 + v t ^ 2) + (2 * u t * v t + 2 * v t * (p t * u t + g t))
            = -K * (u t ^ 2 + v t ^ 2) + 2 * u t * v t +
                2 * v t * (p t * u t) + 2 * v t * g t := by ring
          _ ≤ -K * (u t ^ 2 + v t ^ 2) + (u t ^ 2 + v t ^ 2) +
                (K - 2) * (u t ^ 2 + v t ^ 2) + (v t ^ 2 + g t ^ 2) := by linarith
          _ = -(u t ^ 2) + g t ^ 2 := by ring
          _ ≤ G := by linarith [sq_nonneg (u t)]
      have hexp_pos : 0 < Real.exp (-K * t) := Real.exp_pos _
      have hexp_le : Real.exp (-K * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [ht.1]
      nlinarith
  have hle : φ x ≤ φ 0 := hφ_anti (by constructor <;> norm_num) hx hx.1
  dsimp [φ] at hle
  simp only [mul_zero, Real.exp_zero, one_mul, sub_zero] at hle
  have hexp_inv : Real.exp (K * x) * Real.exp (-K * x) = 1 := by
    rw [← Real.exp_add]
    simp
  have hGx : G * x ≤ G := by nlinarith [hx.2]
  have hle2 : Real.exp (-K * x) * (u x ^ 2 + v x ^ 2) ≤ u 0 ^ 2 + v 0 ^ 2 + G := by linarith
  have hexp_Kx : Real.exp (K * x) ≤ Real.exp K := by
    rw [Real.exp_le_exp]
    nlinarith [hx.2]
  calc u x ^ 2 + v x ^ 2
      = Real.exp (K * x) * (Real.exp (-K * x) * (u x ^ 2 + v x ^ 2)) := by
        rw [← mul_assoc, hexp_inv, one_mul]
    _ ≤ Real.exp (K * x) * (u 0 ^ 2 + v 0 ^ 2 + G) :=
        mul_le_mul_of_nonneg_left hle2 (Real.exp_pos _).le
    _ ≤ Real.exp K * (u 0 ^ 2 + v 0 ^ 2 + G) :=
        mul_le_mul_of_nonneg_right hexp_Kx (by positivity)

private lemma hasDerivAt_endpoint {V : ℝ → ℝ} (hV : Continuous V)
    {y z y₁ z₁ y₂ z₂ : ℝ → ℝ → ℝ}
    (hy : ∀ E x, SolvesAt V E (y E) (z E) x)
    (h₁ : ∀ E x, SolvesAt V E (y₁ E) (z₁ E) x)
    (h₂ : ∀ E x, SolvesAt V E (y₂ E) (z₂ E) x)
    (hic₁₂ : ∀ E, y₁ E 0 = 1 ∧ z₁ E 0 = 0 ∧ y₂ E 0 = 0 ∧ z₂ E 0 = 1)
    {c₁ c₂ : ℝ} (hic : ∀ E, y E 0 = c₁ ∧ z E 0 = c₂) (E : ℝ) :
    HasDerivAt (fun e => y e 1)
      (y₁ E 1 * (∫ t in (0 : ℝ)..1, y E t * y₂ E t) -
        y₂ E 1 * (∫ t in (0 : ℝ)..1, y E t * y₁ E t)) E := by
  have hV_cont : ContinuousOn (fun x => |V x - E|) (Set.Icc 0 1) :=
    ((hV.sub continuous_const).abs).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_cont
  let K : ℝ := max M 0 + 3
  have hK : 2 ≤ K := by dsimp [K]; linarith [le_max_right M 0]
  have hM_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |V x - E| ≤ K - 3 := fun x hx => by
    have := hM x hx
    rw [Real.norm_eq_abs, abs_abs] at this
    dsimp [K]
    linarith [le_max_left M 0]
  -- Uniform bound on y (E + h) t for |h| ≤ 1, t ∈ [0, 1]
  let C₀ := Real.exp K * (c₁ ^ 2 + c₂ ^ 2)
  have hy_bound : ∀ h : ℝ, |h| ≤ 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      y (E + h) t ^ 2 ≤ C₀ := fun h hh t ht => by
    have heb := energy_bound (u := y (E + h)) (v := z (E + h))
      (p := fun x => V x - (E + h)) (g := fun _ => 0) (K := K) (G := 0)
      hK le_rfl (fun x => (hy (E + h) x).1) (fun x => by
        simpa using (hy (E + h) x).2)
      (fun x hx => by
        have := hM_bound x hx
        have htri : |V x - (E + h)| ≤ |V x - E| + |h| := by
          have : V x - (E + h) = (V x - E) + (-h) := by ring
          rw [this]
          simpa [abs_neg] using abs_add_le (V x - E) (-h)
        linarith)
      (fun _ _ => by norm_num) ht
    have h0 : y (E + h) 0 ^ 2 + z (E + h) 0 ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
      rw [(hic (E + h)).1, (hic (E + h)).2]
    rw [h0, add_zero] at heb
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) heb
  -- Uniform Lipschitz bound on |y (E + h) t - y E t| for |h| ≤ 1, t ∈ [0, 1]
  let C₁ := Real.exp K * C₀
  have hdiff_bound : ∀ h : ℝ, |h| ≤ 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (y (E + h) t - y E t) ^ 2 ≤ C₁ * h ^ 2 := fun h hh t ht => by
    have heb := energy_bound (u := fun x => y (E + h) x - y E x)
      (v := fun x => z (E + h) x - z E x)
      (p := fun x => V x - E) (g := fun x => -h * y (E + h) x)
      (K := K) (G := h ^ 2 * C₀)
      hK (by positivity)
      (fun x => (hy (E + h) x).1.sub (hy E x).1)
      (fun x => ((hy (E + h) x).2.sub (hy E x).2).congr_deriv (by ring))
      (fun x hx => le_trans (hM_bound x hx) (by linarith))
      (fun x hx => by
        have := hy_bound h hh x hx
        have hsq : (-h * y (E + h) x) ^ 2 = h ^ 2 * y (E + h) x ^ 2 := by ring
        rw [hsq]
        exact mul_le_mul_of_nonneg_left this (sq_nonneg h))
      ht
    have h0 : (y (E + h) 0 - y E 0) ^ 2 + (z (E + h) 0 - z E 0) ^ 2 = 0 := by
      rw [(hic (E + h)).1, (hic E).1, (hic (E + h)).2, (hic E).2]
      ring
    rw [h0, zero_add] at heb
    have hle : (y (E + h) t - y E t) ^ 2 ≤ Real.exp K * (h ^ 2 * C₀) :=
      le_trans (le_add_of_nonneg_right (sq_nonneg _)) heb
    linarith [show Real.exp K * (h ^ 2 * C₀) = C₁ * h ^ 2 by dsimp [C₁]; ring]
  -- Exact integral representation of y (E + h) 1 - y E 1
  have h_rep : ∀ h : ℝ, y (E + h) 1 - y E 1 =
      h * (y₁ E 1 * (∫ t in (0 : ℝ)..1, y (E + h) t * y₂ E t) -
        y₂ E 1 * (∫ t in (0 : ℝ)..1, y (E + h) t * y₁ E t)) := by
    intro h
    let a : ℝ → ℝ := fun t =>
      (y (E + h) t - y E t) * z₂ E t - (z (E + h) t - z E t) * y₂ E t
    let b : ℝ → ℝ := fun t =>
      y₁ E t * (z (E + h) t - z E t) - z₁ E t * (y (E + h) t - y E t)
    have ha_deriv : ∀ t, HasDerivAt a (h * y (E + h) t * y₂ E t) t := fun t =>
      (((hy (E + h) t).1.sub (hy E t).1).mul (h₂ E t).2 |>.sub
        (((hy (E + h) t).2.sub (hy E t).2).mul (h₂ E t).1)).congr_deriv
        (by dsimp only [Pi.sub_apply]; ring)
    have hb_deriv : ∀ t, HasDerivAt b (-h * y (E + h) t * y₁ E t) t := fun t =>
      ((h₁ E t).1.mul ((hy (E + h) t).2.sub (hy E t).2) |>.sub
        ((h₁ E t).2.mul ((hy (E + h) t).1.sub (hy E t).1))).congr_deriv
        (by dsimp only [Pi.sub_apply]; ring)
    have hy_cont : ∀ e, Continuous (y e) := fun e =>
      continuous_iff_continuousAt.mpr fun t => (hy e t).1.continuousAt
    have hy₁_cont : Continuous (y₁ E) :=
      continuous_iff_continuousAt.mpr fun t => (h₁ E t).1.continuousAt
    have hy₂_cont : Continuous (y₂ E) :=
      continuous_iff_continuousAt.mpr fun t => (h₂ E t).1.continuousAt
    have ha_int : a 1 - a 0 = ∫ t in (0 : ℝ)..1, h * y (E + h) t * y₂ E t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ha_deriv t)
        (((continuous_const.mul (hy_cont (E + h))).mul hy₂_cont).intervalIntegrable 0 1)).symm
    have hb_int : b 1 - b 0 = ∫ t in (0 : ℝ)..1, -h * y (E + h) t * y₁ E t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hb_deriv t)
        (((continuous_const.mul (hy_cont (E + h))).mul hy₁_cont).intervalIntegrable 0 1)).symm
    have ha0 : a 0 = 0 := by
      dsimp [a]
      rw [(hic (E + h)).1, (hic E).1, (hic (E + h)).2, (hic E).2]
      ring
    have hb0 : b 0 = 0 := by
      dsimp [b]
      rw [(hic (E + h)).1, (hic E).1, (hic (E + h)).2, (hic E).2]
      ring
    rw [ha0, sub_zero] at ha_int
    rw [hb0, sub_zero] at hb_int
    have ha_eq : a 1 = h * ∫ t in (0 : ℝ)..1, y (E + h) t * y₂ E t := by
      rw [ha_int, ← intervalIntegral.integral_const_mul]
      congr 1; ext t; ring
    have hb_eq : b 1 = -h * ∫ t in (0 : ℝ)..1, y (E + h) t * y₁ E t := by
      rw [hb_int, ← intervalIntegral.integral_const_mul]
      congr 1; ext t; ring
    have hw := wronskian_const (h₁ E) (h₂ E) 1
    rw [(hic₁₂ E).1, (hic₁₂ E).2.1, (hic₁₂ E).2.2.1, (hic₁₂ E).2.2.2] at hw
    have hw1 : y₁ E 1 * z₂ E 1 - y₂ E 1 * z₁ E 1 = 1 := by linarith
    have hcomb : y (E + h) 1 - y E 1 = a 1 * y₁ E 1 + b 1 * y₂ E 1 := by
      calc y (E + h) 1 - y E 1 = (y (E + h) 1 - y E 1) * 1 := (mul_one _).symm
        _ = (y (E + h) 1 - y E 1) * (y₁ E 1 * z₂ E 1 - y₂ E 1 * z₁ E 1) := by rw [hw1]
        _ = a 1 * y₁ E 1 + b 1 * y₂ E 1 := by dsimp [a, b]; ring
    rw [hcomb, ha_eq, hb_eq]
    ring
  -- Bound the remainder for |h| ≤ 1 and conclude HasDerivAt
  have hy₁_cont : Continuous (y₁ E) :=
    continuous_iff_continuousAt.mpr fun t => (h₁ E t).1.continuousAt
  have hy₂_cont : Continuous (y₂ E) :=
    continuous_iff_continuousAt.mpr fun t => (h₂ E t).1.continuousAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₁_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₂_cont.continuousOn
  let K₁ := max M₁ 0
  let K₂ := max M₂ 0
  let L := Real.sqrt C₁ * (|y₁ E 1| * K₂ + |y₂ E 1| * K₁)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hbound : ∀ h : ℝ, |h| ≤ 1 →
      ‖y (E + h) 1 - y E 1 -
        h * (y₁ E 1 * (∫ t in (0 : ℝ)..1, y E t * y₂ E t) -
          y₂ E 1 * (∫ t in (0 : ℝ)..1, y E t * y₁ E t))‖ ≤ L * ‖h‖ ^ 2 := by
    intro h hh
    rw [h_rep h, Real.norm_eq_abs, Real.norm_eq_abs]
    have h_eq : h * (y₁ E 1 * (∫ t in (0 : ℝ)..1, y (E + h) t * y₂ E t) -
          y₂ E 1 * (∫ t in (0 : ℝ)..1, y (E + h) t * y₁ E t)) -
        h * (y₁ E 1 * (∫ t in (0 : ℝ)..1, y E t * y₂ E t) -
          y₂ E 1 * (∫ t in (0 : ℝ)..1, y E t * y₁ E t)) =
        h * (y₁ E 1 * ((∫ t in (0 : ℝ)..1, y (E + h) t * y₂ E t) -
            (∫ t in (0 : ℝ)..1, y E t * y₂ E t)) -
          y₂ E 1 * ((∫ t in (0 : ℝ)..1, y (E + h) t * y₁ E t) -
            (∫ t in (0 : ℝ)..1, y E t * y₁ E t))) := by ring
    rw [h_eq, abs_mul]
    have hy_cont : ∀ e, Continuous (y e) := fun e =>
      continuous_iff_continuousAt.mpr fun t => (hy e t).1.continuousAt
    have hdiff_abs : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |y (E + h) t - y E t| ≤ Real.sqrt C₁ * |h| := fun t ht => by
      have hsq := hdiff_bound h hh t ht
      have hsq2 : (y (E + h) t - y E t) ^ 2 ≤ (Real.sqrt C₁ * |h|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
        exact hsq
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq2 (by positivity))
    have hint2 : |(∫ t in (0 : ℝ)..1, y (E + h) t * y₂ E t) -
        (∫ t in (0 : ℝ)..1, y E t * y₂ E t)| ≤ Real.sqrt C₁ * |h| * K₂ := by
      have ih1 : IntervalIntegrable (fun t => y (E + h) t * y₂ E t) MeasureTheory.volume 0 1 :=
        ((hy_cont (E + h)).mul hy₂_cont).intervalIntegrable 0 1
      have ih2 : IntervalIntegrable (fun t => y E t * y₂ E t) MeasureTheory.volume 0 1 :=
        ((hy_cont E).mul hy₂_cont).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_sub ih1 ih2]
      have hsub_eq : (fun t => y (E + h) t * y₂ E t - y E t * y₂ E t) =
          fun t => (y (E + h) t - y E t) * y₂ E t := by ext t; ring
      rw [hsub_eq]
      calc |∫ t in (0 : ℝ)..1, (y (E + h) t - y E t) * y₂ E t|
          ≤ ∫ t in (0 : ℝ)..1, |(y (E + h) t - y E t) * y₂ E t| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ t in (0 : ℝ)..1, Real.sqrt C₁ * |h| * K₂ := by
            apply intervalIntegral.integral_mono_on (by norm_num)
            · exact (((hy_cont (E + h)).sub (hy_cont E)).mul hy₂_cont).abs.intervalIntegrable 0 1
            · exact intervalIntegrable_const
            · intro t ht
              rw [abs_mul]
              have ht2 : |y₂ E t| ≤ K₂ :=
                le_trans (by simpa [Real.norm_eq_abs] using hM₂ t ht) (le_max_left _ _)
              exact mul_le_mul (hdiff_abs t ht) ht2 (abs_nonneg _) (by positivity)
        _ = Real.sqrt C₁ * |h| * K₂ := by simp
    have hint1 : |(∫ t in (0 : ℝ)..1, y (E + h) t * y₁ E t) -
        (∫ t in (0 : ℝ)..1, y E t * y₁ E t)| ≤ Real.sqrt C₁ * |h| * K₁ := by
      have ih1 : IntervalIntegrable (fun t => y (E + h) t * y₁ E t) MeasureTheory.volume 0 1 :=
        ((hy_cont (E + h)).mul hy₁_cont).intervalIntegrable 0 1
      have ih2 : IntervalIntegrable (fun t => y E t * y₁ E t) MeasureTheory.volume 0 1 :=
        ((hy_cont E).mul hy₁_cont).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_sub ih1 ih2]
      have hsub_eq : (fun t => y (E + h) t * y₁ E t - y E t * y₁ E t) =
          fun t => (y (E + h) t - y E t) * y₁ E t := by ext t; ring
      rw [hsub_eq]
      calc |∫ t in (0 : ℝ)..1, (y (E + h) t - y E t) * y₁ E t|
          ≤ ∫ t in (0 : ℝ)..1, |(y (E + h) t - y E t) * y₁ E t| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ t in (0 : ℝ)..1, Real.sqrt C₁ * |h| * K₁ := by
            apply intervalIntegral.integral_mono_on (by norm_num)
            · exact (((hy_cont (E + h)).sub (hy_cont E)).mul hy₁_cont).abs.intervalIntegrable 0 1
            · exact intervalIntegrable_const
            · intro t ht
              rw [abs_mul]
              have ht1 : |y₁ E t| ≤ K₁ :=
                le_trans (by simpa [Real.norm_eq_abs] using hM₁ t ht) (le_max_left _ _)
              exact mul_le_mul (hdiff_abs t ht) ht1 (abs_nonneg _) (by positivity)
        _ = Real.sqrt C₁ * |h| * K₁ := by simp
    have htri := abs_sub (y₁ E 1 * ((∫ t in (0 : ℝ)..1, y (E + h) t * y₂ E t) -
        (∫ t in (0 : ℝ)..1, y E t * y₂ E t)))
      (y₂ E 1 * ((∫ t in (0 : ℝ)..1, y (E + h) t * y₁ E t) -
        (∫ t in (0 : ℝ)..1, y E t * y₁ E t)))
    rw [abs_mul, abs_mul] at htri
    have hmul_le : |y₁ E 1| * |(∫ t in (0 : ℝ)..1, y (E + h) t * y₂ E t) -
          (∫ t in (0 : ℝ)..1, y E t * y₂ E t)| +
        |y₂ E 1| * |(∫ t in (0 : ℝ)..1, y (E + h) t * y₁ E t) -
          (∫ t in (0 : ℝ)..1, y E t * y₁ E t)| ≤
        |y₁ E 1| * (Real.sqrt C₁ * |h| * K₂) + |y₂ E 1| * (Real.sqrt C₁ * |h| * K₁) :=
      add_le_add (mul_le_mul_of_nonneg_left hint2 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hint1 (abs_nonneg _))
    calc |h| * |y₁ E 1 * ((∫ t in (0 : ℝ)..1, y (E + h) t * y₂ E t) -
            (∫ t in (0 : ℝ)..1, y E t * y₂ E t)) -
          y₂ E 1 * ((∫ t in (0 : ℝ)..1, y (E + h) t * y₁ E t) -
            (∫ t in (0 : ℝ)..1, y E t * y₁ E t))|
        ≤ |h| * (|y₁ E 1| * (Real.sqrt C₁ * |h| * K₂) +
            |y₂ E 1| * (Real.sqrt C₁ * |h| * K₁)) :=
          mul_le_mul_of_nonneg_left (le_trans htri hmul_le) (abs_nonneg _)
      _ = L * |h| ^ 2 := by dsimp [L]; ring
  have hO : (fun h => y (E + h) 1 - y E 1 -
      h * (y₁ E 1 * (∫ t in (0 : ℝ)..1, y E t * y₂ E t) -
        y₂ E 1 * (∫ t in (0 : ℝ)..1, y E t * y₁ E t))) =O[nhds 0] fun h => h ^ 2 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨L, ?_⟩
    filter_upwards [Metric.ball_mem_nhds 0 zero_lt_one] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simpa [norm_pow, Real.norm_eq_abs] using hbound h hh.le
  have ho : (fun h : ℝ => h ^ 2) =o[nhds 0] fun h => h := by
    simpa using (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2))
  simpa [smul_eq_mul] using hO.trans_isLittleO ho

end OMA.S_mo_283077.Proof

theorem OMA.solution : type_of% @OMA.S_mo_283077.main := by
  intro V hV hV_per hV_sym y₁ z₁ y₂ z₂ h₁ h₂ hic α E hlt hzero
  let A := ∫ t in (0 : ℝ)..1, y₁ E t ^ 2
  let B := ∫ t in (0 : ℝ)..1, y₁ E t * y₂ E t
  let C := ∫ t in (0 : ℝ)..1, y₂ E t ^ 2
  have hd₁ := Proof.hasDerivAt_endpoint hV h₁ h₁ h₂ hic (fun e => ⟨(hic e).1, (hic e).2.1⟩) E
  have hd₂ := Proof.hasDerivAt_endpoint hV h₂ h₁ h₂ hic (fun e => ⟨(hic e).2.2.1, (hic e).2.2.2⟩) E
  have hd₁' : HasDerivAt (fun e => y₁ e 1) (y₁ E 1 * B - y₂ E 1 * A) E := by
    convert hd₁ using 1
    dsimp [A, B]
    simp only [sq]
  have hd₂' : HasDerivAt (fun e => y₂ e 1) (y₁ E 1 * C - y₂ E 1 * B) E := by
    convert hd₂ using 1
    dsimp [B, C]
    simp only [sq, mul_comm (y₂ E _) (y₁ E _)]
  have hd_sum : HasDerivAt (fun e => y₁ e 1 + α * y₂ e 1)
      ((y₁ E 1 * B - y₂ E 1 * A) + α * (y₁ E 1 * C - y₂ E 1 * B)) E :=
    hd₁'.add (hd₂'.const_mul α)
  have hD : (y₁ E 1 * B - y₂ E 1 * A) + α * (y₁ E 1 * C - y₂ E 1 * B) = 0 := by
    rw [← hd_sum.deriv]
    exact hzero
  -- Symmetry at endpoint: z₂ E 1 = y₁ E 1
  let u₁ : ℝ → ℝ := fun x => y₁ E (1 - x)
  let v₁ : ℝ → ℝ := fun x => -z₁ E (1 - x)
  have hu₁ : ∀ x, SolvesAt V E u₁ v₁ x := fun x => by
    have hs1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
    constructor
    · exact ((h₁ E (1 - x)).1.comp x hs1).congr_deriv (by dsimp [v₁]; ring)
    · exact (((h₁ E (1 - x)).2.comp x hs1).neg).congr_deriv
        (by dsimp [u₁]; rw [Proof.V_symm hV_per hV_sym x]; ring)
  have hz₂_eq : z₂ E 1 = y₁ E 1 := by
    have hw := Proof.wronskian_const hu₁ (h₂ E) 1
    dsimp [u₁, v₁] at hw
    norm_num at hw
    rw [(hic E).1, (hic E).2.1, (hic E).2.2.1, (hic E).2.2.2] at hw
    linarith
  -- Reflection identity for y₂
  let u₂ : ℝ → ℝ := fun x => y₂ E (1 - x)
  let v₂ : ℝ → ℝ := fun x => -z₂ E (1 - x)
  have hu₂ : ∀ x, SolvesAt V E u₂ v₂ x := fun x => by
    have hs1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
    constructor
    · exact ((h₂ E (1 - x)).1.comp x hs1).congr_deriv (by dsimp [v₂]; ring)
    · exact (((h₂ E (1 - x)).2.comp x hs1).neg).congr_deriv
        (by dsimp [u₂]; rw [Proof.V_symm hV_per hV_sym x]; ring)
  have hy₂_refl : ∀ t, y₂ E (1 - t) = y₂ E 1 * y₁ E t - y₁ E 1 * y₂ E t := fun t => by
    have hc := Proof.solves_linear_comb hu₂ (h₁ E) (h₂ E) (hic E) t
    dsimp [u₂, v₂] at hc
    norm_num at hc
    rw [hz₂_eq] at hc
    linarith
  -- Continuity of y₁ E, y₂ E
  have hy₁_cont : Continuous (y₁ E) :=
    continuous_iff_continuousAt.mpr fun t => (h₁ E t).1.continuousAt
  have hy₂_cont : Continuous (y₂ E) :=
    continuous_iff_continuousAt.mpr fun t => (h₂ E t).1.continuousAt
  -- Integral identity C = y₂^2 * A - 2 * y₁ * y₂ * B + y₁^2 * C
  have hC_refl : C = y₂ E 1 ^ 2 * A - 2 * y₁ E 1 * y₂ E 1 * B + y₁ E 1 ^ 2 * C := by
    have h1 : C = ∫ t in (0 : ℝ)..1, y₂ E (1 - t) ^ 2 := by
      have hc := intervalIntegral.integral_comp_sub_left (fun t => y₂ E t ^ 2) (a := (0 : ℝ)) (b := 1) 1
      norm_num at hc
      exact hc.symm
    have h2 : (fun t => y₂ E (1 - t) ^ 2) =
        fun t => y₂ E 1 ^ 2 * y₁ E t ^ 2 - 2 * y₁ E 1 * y₂ E 1 * (y₁ E t * y₂ E t) +
          y₁ E 1 ^ 2 * y₂ E t ^ 2 := by
      ext t; rw [hy₂_refl t]; ring
    have iA : IntervalIntegrable (fun t => y₂ E 1 ^ 2 * y₁ E t ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hy₁_cont.pow 2)).intervalIntegrable 0 1
    have iB : IntervalIntegrable (fun t => 2 * y₁ E 1 * y₂ E 1 * (y₁ E t * y₂ E t))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hy₁_cont.mul hy₂_cont)).intervalIntegrable 0 1
    have iC : IntervalIntegrable (fun t => y₁ E 1 ^ 2 * y₂ E t ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hy₂_cont.pow 2)).intervalIntegrable 0 1
    calc C = ∫ t in (0 : ℝ)..1, y₂ E (1 - t) ^ 2 := h1
      _ = ∫ t in (0 : ℝ)..1, (y₂ E 1 ^ 2 * y₁ E t ^ 2 - 2 * y₁ E 1 * y₂ E 1 * (y₁ E t * y₂ E t) +
            y₁ E 1 ^ 2 * y₂ E t ^ 2) := by rw [h2]
      _ = (∫ t in (0 : ℝ)..1, y₂ E 1 ^ 2 * y₁ E t ^ 2) -
            (∫ t in (0 : ℝ)..1, 2 * y₁ E 1 * y₂ E 1 * (y₁ E t * y₂ E t)) +
            (∫ t in (0 : ℝ)..1, y₁ E 1 ^ 2 * y₂ E t ^ 2) := by
          rw [intervalIntegral.integral_add (iA.sub iB) iC, intervalIntegral.integral_sub iA iB]
      _ = y₂ E 1 ^ 2 * A - 2 * y₁ E 1 * y₂ E 1 * B + y₁ E 1 ^ 2 * C := by
          simp only [intervalIntegral.integral_const_mul]; rfl
  -- Strict positivity of C
  have hC_pos : 0 < C := by
    have hnn : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ y₂ E t ^ 2 := fun t _ => sq_nonneg _
    have hne : ∃ t ∈ Set.Ioc (0 : ℝ) 1, y₂ E t ^ 2 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, y₂ E t = 0 := by
        intro t ⟨ht0, ht1⟩
        rcases eq_or_lt_of_le ht0 with rfl | ht0'
        · exact (hic E).2.2.1
        · exact sq_eq_zero_iff.mp (hcon t ⟨ht0', ht1⟩)
      have hd0 : HasDerivWithinAt (y₂ E) 1 (Set.Icc 0 1) 0 := by
        simpa [(hic E).2.2.2] using (h₂ E 0).1.hasDerivWithinAt
      have hd0' : HasDerivWithinAt (y₂ E) 0 (Set.Icc 0 1) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 1) (0 : ℝ)).congr h0 (h0 0 (by norm_num))
      have hud : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 :=
        uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 0 (by norm_num)
      have heq : (1 : ℝ) = 0 := by
        rw [← hd0.derivWithin hud, hd0'.derivWithin hud]
      norm_num at heq
    obtain ⟨t₀, ht₀, hne₀⟩ := hne
    exact intervalIntegral.integral_pos (by norm_num) (hy₂_cont.pow 2).continuousOn hnn
      ⟨t₀, Set.Ioc_subset_Icc_self ht₀, lt_of_le_of_ne (hnn t₀ ht₀) (Ne.symm hne₀)⟩
  -- Strict Cauchy-Schwarz: A * C - B^2 > 0
  have hCS_pos : 0 < A * C - B ^ 2 := by
    let g : ℝ → ℝ := fun t => (C * y₁ E t - B * y₂ E t) ^ 2
    have hg_cont : Continuous g := ((continuous_const.mul hy₁_cont).sub
      (continuous_const.mul hy₂_cont)).pow 2
    have hg_nn : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g t := fun t _ => sq_nonneg _
    have hg_0 : 0 < g 0 := by
      have : g 0 = C ^ 2 := by
        dsimp [g]; rw [(hic E).1, (hic E).2.2.1]; ring
      rw [this]
      exact sq_pos_of_pos hC_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g 0 / 2)
      (half_pos hg_0)
    let t₀ := min (1 / 2) (δ / 2)
    have ht₀_mem : t₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by positivity, by linarith [min_le_left (1 / 2 : ℝ) (δ / 2)]⟩
    have ht₀_dist : dist t₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_mem.1]
      linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]
    have hgt₀ : 0 < g t₀ := by
      have := hδ ht₀_dist
      rw [Real.dist_eq, abs_lt] at this
      linarith
    have hint_pos : 0 < ∫ t in (0 : ℝ)..1, g t :=
      intervalIntegral.integral_pos (by norm_num) hg_cont.continuousOn hg_nn
        ⟨t₀, Set.Ioc_subset_Icc_self ht₀_mem, hgt₀⟩
    have hg_eq : g = fun t => C ^ 2 * y₁ E t ^ 2 - 2 * C * B * (y₁ E t * y₂ E t) +
        B ^ 2 * y₂ E t ^ 2 := by
      ext t; dsimp [g]; ring
    have iA : IntervalIntegrable (fun t => C ^ 2 * y₁ E t ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hy₁_cont.pow 2)).intervalIntegrable 0 1
    have iB : IntervalIntegrable (fun t => 2 * C * B * (y₁ E t * y₂ E t))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hy₁_cont.mul hy₂_cont)).intervalIntegrable 0 1
    have iC : IntervalIntegrable (fun t => B ^ 2 * y₂ E t ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hy₂_cont.pow 2)).intervalIntegrable 0 1
    have hint_val : ∫ t in (0 : ℝ)..1, g t = C * (A * C - B ^ 2) := by
      rw [hg_eq, intervalIntegral.integral_add (iA.sub iB) iC, intervalIntegral.integral_sub iA iB]
      simp only [intervalIntegral.integral_const_mul]
      change C ^ 2 * A - 2 * C * B * B + B ^ 2 * C = C * (A * C - B ^ 2)
      ring
    rw [hint_val] at hint_pos
    exact (mul_pos_iff_of_pos_left hC_pos).mp hint_pos
  -- Case split on y₂ E 1 = 0 vs ≠ 0
  by_cases hy₂0 : y₂ E 1 = 0
  · have hw := Proof.wronskian_const (h₁ E) (h₂ E) 1
    rw [(hic E).1, (hic E).2.1, (hic E).2.2.1, (hic E).2.2.2, hz₂_eq, hy₂0] at hw
    have hsq1 : y₁ E 1 ^ 2 = 1 := by linarith
    have habs1 : |y₁ E 1| = 1 := by
      rcases sq_eq_one_iff.mp hsq1 with h | h <;> simp [h]
    rw [hy₂0, mul_zero, add_zero, habs1] at hlt
    linarith
  · have h_prod : (y₁ E 1 + α * y₂ E 1) * (y₁ E 1 * C - y₂ E 1 * B) = C := by
      linear_combination y₂ E 1 * hD - hC_refl
    have h_diff : C ^ 2 - (y₁ E 1 * C - y₂ E 1 * B) ^ 2 = y₂ E 1 ^ 2 * (A * C - B ^ 2) := by
      linear_combination C * hC_refl
    have h_sq_lt : (y₁ E 1 * C - y₂ E 1 * B) ^ 2 < C ^ 2 := by
      have : 0 < y₂ E 1 ^ 2 * (A * C - B ^ 2) := mul_pos (sq_pos_iff.mpr hy₂0) hCS_pos
      linarith
    have h_abs_lt : |y₁ E 1 * C - y₂ E 1 * B| < C := by
      conv_rhs => rw [← abs_of_pos hC_pos]
      exact sq_lt_sq.mp h_sq_lt
    have h_abs_prod : |y₁ E 1 + α * y₂ E 1| * |y₁ E 1 * C - y₂ E 1 * B| = C := by
      rw [← abs_mul, h_prod, abs_of_pos hC_pos]
    nlinarith [abs_nonneg (y₁ E 1 * C - y₂ E 1 * B)]
