import OMAStatements.S_mo_429519

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open OMA.S_mo_429519

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429519.main) := by
  intro hmain
  let μ : ℕ → Measure ℝ := fun n =>
    ENNReal.ofReal (1 - Real.exp (-(n : ℝ))) • gaussianReal 0 (n : ℝ≥0) +
      ENNReal.ofReal (Real.exp (-(n : ℝ))) • gaussianReal (n : ℝ) (n : ℝ≥0)
  have hprob : ∀ n, 0 < n → IsProbabilityMeasure (μ n) := by
    intro n hn
    constructor
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hexp_lt : Real.exp (-(n : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hnpos)
    have h1_nonneg : 0 ≤ 1 - Real.exp (-(n : ℝ)) := sub_nonneg.mpr hexp_lt.le
    have h2_nonneg : 0 ≤ Real.exp (-(n : ℝ)) := (Real.exp_pos _).le
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h1_nonneg h2_nonneg, sub_add_cancel, ENNReal.ofReal_one]
  have hint : ∀ (n : ℕ) (t : ℝ), 0 < n → Integrable (fun x => Real.exp (t * x)) (μ n) := by
    intro n t _
    exact ((integrable_exp_mul_gaussianReal t).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_exp_mul_gaussianReal t).smul_measure ENNReal.ofReal_ne_top)
  let K : ℝ → ℝ := fun t => t ^ 2 / 2 + max 0 (t - 1)
  have hcgf : ∀ t, Tendsto (fun n => cgf id (μ n) t / (n : ℝ)) atTop (𝓝 (K t)) := by
    intro t
    have hcgf_eq : ∀ n : ℕ, 1 ≤ n →
        cgf id (μ n) t / (n : ℝ) =
          t ^ 2 / 2 + Real.log ((1 - Real.exp (-(n : ℝ))) + Real.exp ((n : ℝ) * (t - 1))) / (n : ℝ) := by
      intro n hn
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hexp_lt : Real.exp (-(n : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hnpos)
      have h1_nonneg : 0 ≤ 1 - Real.exp (-(n : ℝ)) := sub_nonneg.mpr hexp_lt.le
      have h2_nonneg : 0 ≤ Real.exp (-(n : ℝ)) := (Real.exp_pos _).le
      have hmgf : mgf id (μ n) t =
          Real.exp ((n : ℝ) * t ^ 2 / 2) *
            ((1 - Real.exp (-(n : ℝ))) + Real.exp ((n : ℝ) * (t - 1))) := by
        have hi1 : Integrable (fun x => Real.exp (t * x))
            (ENNReal.ofReal (1 - Real.exp (-(n : ℝ))) • gaussianReal 0 (n : ℝ≥0)) :=
          (integrable_exp_mul_gaussianReal t).smul_measure ENNReal.ofReal_ne_top
        have hi2 : Integrable (fun x => Real.exp (t * x))
            (ENNReal.ofReal (Real.exp (-(n : ℝ))) • gaussianReal (n : ℝ) (n : ℝ≥0)) :=
          (integrable_exp_mul_gaussianReal t).smul_measure ENNReal.ofReal_ne_top
        dsimp only [μ]
        rw [mgf_add_measure (X := id) hi1 hi2, mgf_smul_measure, mgf_smul_measure,
          ENNReal.toReal_ofReal h1_nonneg, ENNReal.toReal_ofReal h2_nonneg,
          mgf_id_gaussianReal, mgf_id_gaussianReal]
        simp only [zero_mul, zero_add, NNReal.coe_natCast]
        have hexp2 : Real.exp (-(n : ℝ)) * Real.exp ((n : ℝ) * t + (n : ℝ) * t ^ 2 / 2) =
            Real.exp ((n : ℝ) * t ^ 2 / 2) * Real.exp ((n : ℝ) * (t - 1)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [hexp2, mul_comm (1 - Real.exp (-(n : ℝ))), ← mul_add]
      rw [cgf, hmgf, Real.log_mul (Real.exp_pos _).ne']
      · rw [Real.log_exp, add_div, mul_div_assoc, mul_div_cancel_left₀ _ hnpos.ne']
      · have h1p : 0 < 1 - Real.exp (-(n : ℝ)) := sub_pos.mpr hexp_lt
        linarith [Real.exp_pos ((n : ℝ) * (t - 1))]
    have hlim_log : Tendsto
        (fun n : ℕ => Real.log ((1 - Real.exp (-(n : ℝ))) + Real.exp ((n : ℝ) * (t - 1))) / (n : ℝ))
        atTop (𝓝 (max 0 (t - 1))) := by
      have hdiv_tendsto : ∀ c : ℝ, Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
        fun c => tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      by_cases ht : t ≤ 1
      · rw [max_eq_left (sub_nonpos.mpr ht)]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hdiv_tendsto (Real.log (1 - Real.exp (-1))))
          (hdiv_tendsto (Real.log 2)) ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
          have hpos1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
          have hle1 : 1 - Real.exp (-1) ≤ (1 - Real.exp (-(n : ℝ))) + Real.exp ((n : ℝ) * (t - 1)) := by
            have : Real.exp (-(n : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
            linarith [Real.exp_pos ((n : ℝ) * (t - 1))]
          exact div_le_div_of_nonneg_right (Real.log_le_log hpos1 hle1) (by positivity)
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hle2 : (1 - Real.exp (-(n : ℝ))) + Real.exp ((n : ℝ) * (t - 1)) ≤ 2 := by
            have h1 : Real.exp ((n : ℝ) * (t - 1)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr ht))
            linarith [Real.exp_pos (-(n : ℝ))]
          have hpos_sum : 0 < (1 - Real.exp (-(n : ℝ))) + Real.exp ((n : ℝ) * (t - 1)) := by
            have : Real.exp (-(n : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith)
            linarith [Real.exp_pos ((n : ℝ) * (t - 1))]
          exact div_le_div_of_nonneg_right (Real.log_le_log hpos_sum hle2) (Nat.cast_nonneg n)
      · push Not at ht
        rw [max_eq_right (sub_nonneg.mpr ht.le)]
        have ht1 : (fun n : ℕ => t - 1) = fun _ => t - 1 := rfl
        have ht2 : Tendsto (fun n : ℕ => (t - 1) + Real.log 2 / (n : ℝ)) atTop (𝓝 (t - 1)) := by
          simpa using tendsto_const_nhds.add (hdiv_tendsto (Real.log 2))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht2 ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hexp_lt : Real.exp (-(n : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hnpos)
          have hle : Real.exp ((n : ℝ) * (t - 1)) ≤
              (1 - Real.exp (-(n : ℝ))) + Real.exp ((n : ℝ) * (t - 1)) := by
            linarith [sub_pos.mpr hexp_lt]
          have hlog : (n : ℝ) * (t - 1) ≤
              Real.log ((1 - Real.exp (-(n : ℝ))) + Real.exp ((n : ℝ) * (t - 1))) := by
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle
          calc t - 1 = ((n : ℝ) * (t - 1)) / (n : ℝ) := by field_simp [hnpos.ne']
            _ ≤ Real.log ((1 - Real.exp (-(n : ℝ))) + Real.exp ((n : ℝ) * (t - 1))) / (n : ℝ) :=
              div_le_div_of_nonneg_right hlog hnpos.le
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hge1 : 1 ≤ Real.exp ((n : ℝ) * (t - 1)) :=
            Real.one_le_exp (mul_nonneg hnpos.le (sub_nonneg.mpr ht.le))
          have hle2 : (1 - Real.exp (-(n : ℝ))) + Real.exp ((n : ℝ) * (t - 1)) ≤
              2 * Real.exp ((n : ℝ) * (t - 1)) := by
            linarith [Real.exp_pos (-(n : ℝ))]
          have hpos_sum : 0 < (1 - Real.exp (-(n : ℝ))) + Real.exp ((n : ℝ) * (t - 1)) := by
            linarith [Real.exp_pos ((n : ℝ) * (t - 1)), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hnpos)]
          have hlog : Real.log ((1 - Real.exp (-(n : ℝ))) + Real.exp ((n : ℝ) * (t - 1))) ≤
              Real.log 2 + (n : ℝ) * (t - 1) := by
            have := Real.log_le_log hpos_sum hle2
            rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
          calc Real.log ((1 - Real.exp (-(n : ℝ))) + Real.exp ((n : ℝ) * (t - 1))) / (n : ℝ)
              ≤ (Real.log 2 + (n : ℝ) * (t - 1)) / (n : ℝ) :=
                div_le_div_of_nonneg_right hlog hnpos.le
            _ = (t - 1) + Real.log 2 / (n : ℝ) := by field_simp [hnpos.ne']; ring
    have hK : Tendsto (fun n : ℕ => t ^ 2 / 2 +
        Real.log ((1 - Real.exp (-(n : ℝ))) + Real.exp ((n : ℝ) * (t - 1))) / (n : ℝ))
        atTop (𝓝 (K t)) := tendsto_const_nhds.add hlim_log
    refine hK.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hcgf_eq n hn).symm
  have hconv : StrictConvexOn ℝ Set.univ K := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, K]
    have hsq : (a * x + b * y) ^ 2 / 2 < a * (x ^ 2 / 2) + b * (y ^ 2 / 2) := by
      have hdiff : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
          a * b * (x - y) ^ 2 / 2 := by
        calc a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2
            = (a + b) * (a * (x ^ 2 / 2) + b * (y ^ 2 / 2)) - (a * x + b * y) ^ 2 / 2 := by
              rw [hab, one_mul]
          _ = a * b * (x - y) ^ 2 / 2 := by ring
      have hpos : 0 < a * b * (x - y) ^ 2 / 2 := by
        have hxy2 : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
        positivity
      linarith
    have hmax : max 0 ((a * x + b * y) - 1) ≤ a * max 0 (x - 1) + b * max 0 (y - 1) := by
      refine max_le (by positivity) ?_
      have hx1 : x - 1 ≤ max 0 (x - 1) := le_max_right _ _
      have hy1 : y - 1 ≤ max 0 (y - 1) := le_max_right _ _
      calc a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by
            conv_lhs => rw [show (1 : ℝ) = a + b from hab.symm]
            ring
        _ ≤ a * max 0 (x - 1) + b * max 0 (y - 1) := by gcongr
    linarith
  obtain ⟨⟨_, hLDP_open⟩, _⟩ := hmain μ hprob hint K hcgf hconv
  let G : Set ℝ := Set.Ioi (3 / 2 : ℝ)
  have hlower := hLDP_open G isOpen_Ioi
  have hleg : legendre K (151 / 100 : ℝ) ≤ ((101 / 100 : ℝ) : EReal) := by
    refine iSup_le fun t => ?_
    rw [EReal.coe_le_coe_iff]
    by_cases ht : t ≤ 1
    · simp only [K, max_eq_left (sub_nonpos.mpr ht), add_zero]
      nlinarith [sq_nonneg (1 - t)]
    · push Not at ht
      simp only [K, max_eq_right (sub_nonneg.mpr ht.le)]
      nlinarith [sq_nonneg (t - 1)]
  have ha_mem : (151 / 100 : ℝ) ∈ G := by norm_num [G]
  have hinf_le : (⨅ a : G, legendre K a) ≤ ((101 / 100 : ℝ) : EReal) :=
    (iInf_le (fun a : G => legendre K a) ⟨151 / 100, ha_mem⟩).trans hleg
  have hlhs_ge : ((- (101 / 100 : ℝ) : ℝ) : EReal) ≤ -(⨅ a : G, legendre K a) := by
    rw [EReal.coe_neg, EReal.neg_le_neg_iff]
    exact hinf_le
  have hupper_tail : ∀ n : ℕ, 1 ≤ n →
      μ n ((fun x : ℝ => x / (n : ℝ)) ⁻¹' G) ≤
        ENNReal.ofReal (2 * Real.exp (-(9 / 8 : ℝ) * (n : ℝ))) := by
    intro n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsub : (fun x : ℝ => x / (n : ℝ)) ⁻¹' G ⊆ Ici ((3 / 2 : ℝ) * (n : ℝ)) := by
      intro x hx
      simp only [Set.mem_preimage, G, Set.mem_Ioi] at hx
      rw [Set.mem_Ici]
      exact ((lt_div_iff₀ hnpos).mp hx).le
    refine (measure_mono hsub).trans ?_
    have hexp_lt : Real.exp (-(n : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hnpos)
    have h1_nonneg : 0 ≤ 1 - Real.exp (-(n : ℝ)) := sub_nonneg.mpr hexp_lt.le
    have h2_nonneg : 0 ≤ Real.exp (-(n : ℝ)) := (Real.exp_pos _).le
    have hG1 : gaussianReal 0 (n : ℝ≥0) (Ici ((3 / 2 : ℝ) * (n : ℝ))) ≤
        ENNReal.ofReal (Real.exp (-(9 / 8 : ℝ) * (n : ℝ))) := by
      have hreal := measure_ge_le_exp_cgf (X := id) (μ := gaussianReal 0 (n : ℝ≥0))
        ((3 / 2 : ℝ) * (n : ℝ)) (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (integrable_exp_mul_gaussianReal (3 / 2))
      rw [cgf_gaussianReal (μ := 0) (v := (n : ℝ≥0)) (by simp)] at hreal
      have h1 : -(3 / 2 : ℝ) * (3 / 2 * (n : ℝ)) + (0 * (3 / 2) + ↑(n : ℝ≥0) * (3 / 2 : ℝ) ^ 2 / 2) =
          -(9 / 8 : ℝ) * (n : ℝ) := by
        simp only [NNReal.coe_natCast]; ring
      rw [h1] at hreal
      rw [← MeasureTheory.ofReal_measureReal (μ := gaussianReal 0 (n : ℝ≥0)) (s := Ici _)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hG2 : gaussianReal (n : ℝ) (n : ℝ≥0) (Ici ((3 / 2 : ℝ) * (n : ℝ))) ≤
        ENNReal.ofReal (Real.exp (-(1 / 8 : ℝ) * (n : ℝ))) := by
      have hreal := measure_ge_le_exp_cgf (X := id) (μ := gaussianReal (n : ℝ) (n : ℝ≥0))
        ((3 / 2 : ℝ) * (n : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (integrable_exp_mul_gaussianReal (1 / 2))
      rw [cgf_gaussianReal (μ := (n : ℝ)) (v := (n : ℝ≥0)) (by simp)] at hreal
      have h1 : -(1 / 2 : ℝ) * (3 / 2 * (n : ℝ)) + ((n : ℝ) * (1 / 2) + ↑(n : ℝ≥0) * (1 / 2 : ℝ) ^ 2 / 2) =
          -(1 / 8 : ℝ) * (n : ℝ) := by
        simp only [NNReal.coe_natCast]; ring
      rw [h1] at hreal
      rw [← MeasureTheory.ofReal_measureReal (μ := gaussianReal (n : ℝ) (n : ℝ≥0)) (s := Ici _)]
      exact ENNReal.ofReal_le_ofReal hreal
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hterm1 : ENNReal.ofReal (1 - Real.exp (-(n : ℝ))) *
        gaussianReal 0 (n : ℝ≥0) (Ici ((3 / 2 : ℝ) * (n : ℝ))) ≤
        ENNReal.ofReal (Real.exp (-(9 / 8 : ℝ) * (n : ℝ))) := by
      calc ENNReal.ofReal (1 - Real.exp (-(n : ℝ))) *
            gaussianReal 0 (n : ℝ≥0) (Ici ((3 / 2 : ℝ) * (n : ℝ)))
          ≤ 1 * ENNReal.ofReal (Real.exp (-(9 / 8 : ℝ) * (n : ℝ))) := by
            gcongr
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-(n : ℝ))])
        _ = ENNReal.ofReal (Real.exp (-(9 / 8 : ℝ) * (n : ℝ))) := one_mul _
    have hterm2 : ENNReal.ofReal (Real.exp (-(n : ℝ))) *
        gaussianReal (n : ℝ) (n : ℝ≥0) (Ici ((3 / 2 : ℝ) * (n : ℝ))) ≤
        ENNReal.ofReal (Real.exp (-(9 / 8 : ℝ) * (n : ℝ))) := by
      calc ENNReal.ofReal (Real.exp (-(n : ℝ))) *
            gaussianReal (n : ℝ) (n : ℝ≥0) (Ici ((3 / 2 : ℝ) * (n : ℝ)))
          ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) *
            ENNReal.ofReal (Real.exp (-(1 / 8 : ℝ) * (n : ℝ))) := by gcongr
        _ = ENNReal.ofReal (Real.exp (-(n : ℝ)) * Real.exp (-(1 / 8 : ℝ) * (n : ℝ))) :=
            (ENNReal.ofReal_mul h2_nonneg).symm
        _ = ENNReal.ofReal (Real.exp (-(9 / 8 : ℝ) * (n : ℝ))) := by
            rw [← Real.exp_add]; congr 2; ring
    calc ENNReal.ofReal (1 - Real.exp (-(n : ℝ))) *
          gaussianReal 0 (n : ℝ≥0) (Ici ((3 / 2 : ℝ) * (n : ℝ))) +
        ENNReal.ofReal (Real.exp (-(n : ℝ))) *
          gaussianReal (n : ℝ) (n : ℝ≥0) (Ici ((3 / 2 : ℝ) * (n : ℝ)))
        ≤ ENNReal.ofReal (Real.exp (-(9 / 8 : ℝ) * (n : ℝ))) +
          ENNReal.ofReal (Real.exp (-(9 / 8 : ℝ) * (n : ℝ))) := add_le_add hterm1 hterm2
      _ = ENNReal.ofReal (2 * Real.exp (-(9 / 8 : ℝ) * (n : ℝ))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
  have hliminf_le : liminf (fun n => scaledLog n (μ n ((fun x : ℝ => x / (n : ℝ)) ⁻¹' G))) atTop ≤
      ((-(9 / 8 : ℝ) : ℝ) : EReal) := by
    have ht_ub : Tendsto (fun n : ℕ => ((Real.log 2 / (n : ℝ) - (9 / 8 : ℝ) : ℝ) : EReal))
        atTop (𝓝 ((-(9 / 8 : ℝ) : ℝ) : EReal)) := by
      have h0 : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ) - (9 / 8 : ℝ))
          atTop (𝓝 (-(9 / 8 : ℝ))) := by
        simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop
          tendsto_natCast_atTop_atTop).sub (tendsto_const_nhds (x := (9 / 8 : ℝ)))
      exact EReal.tendsto_coe.mpr h0
    refine (liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)).trans ht_ub.liminf_eq.le
    rw [eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog_le : (μ n ((fun x : ℝ => x / (n : ℝ)) ⁻¹' G)).log ≤
        ((Real.log 2 - (9 / 8 : ℝ) * (n : ℝ) : ℝ) : EReal) := by
      have h1 : (μ n ((fun x : ℝ => x / (n : ℝ)) ⁻¹' G)).log ≤
          (ENNReal.ofReal (2 * Real.exp (-(9 / 8 : ℝ) * (n : ℝ)))).log :=
        ENNReal.log_monotone (hupper_tail n hn)
      have hpos2 : 0 < 2 * Real.exp (-(9 / 8 : ℝ) * (n : ℝ)) := by positivity
      have h2 : (ENNReal.ofReal (2 * Real.exp (-(9 / 8 : ℝ) * (n : ℝ)))).log =
          ((Real.log (2 * Real.exp (-(9 / 8 : ℝ) * (n : ℝ))) : ℝ) : EReal) := by
        rw [ENNReal.log_ofReal_of_pos hpos2]
      rw [h2, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
      simpa [sub_eq_add_neg] using h1
    have h1n_nonneg : (0 : EReal) ≤ ((1 / (n : ℝ) : ℝ) : EReal) := by
      rw [EReal.coe_nonneg]
      positivity
    calc scaledLog n (μ n ((fun x : ℝ => x / (n : ℝ)) ⁻¹' G))
        = ((1 / (n : ℝ) : ℝ) : EReal) * (μ n ((fun x : ℝ => x / (n : ℝ)) ⁻¹' G)).log := rfl
      _ ≤ ((1 / (n : ℝ) : ℝ) : EReal) * ((Real.log 2 - (9 / 8 : ℝ) * (n : ℝ) : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left hlog_le h1n_nonneg
      _ = ((Real.log 2 / (n : ℝ) - (9 / 8 : ℝ) : ℝ) : EReal) := by
          rw [← EReal.coe_mul]
          congr 1
          field_simp [hnpos.ne']
  have hbad : ((-(101 / 100 : ℝ) : ℝ) : EReal) ≤ ((-(9 / 8 : ℝ) : ℝ) : EReal) :=
    hlhs_ge.trans (hlower.trans hliminf_le)
  rw [EReal.coe_le_coe_iff] at hbad
  norm_num at hbad
