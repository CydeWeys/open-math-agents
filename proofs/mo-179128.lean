import OMAStatements.S_mo_179128
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_179128.main := by
  rintro ⟨K, hK, h₀, v, hcomp, hnorm, hvq, hultra, -, hprod⟩
  letI : NormedField K := hK
  letI : CharZero K := h₀
  have hrat : ∀ n : ℕ, ∃ q : ℚ,
      Real.sqrt 2 < (q : ℝ) ∧ (q : ℝ) < Real.sqrt 2 + 1 / ((n : ℝ) + 1) := by
    intro n
    apply exists_rat_btwn
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose q hq_lt hq_gt using hrat
  have hq_tendsto : Filter.Tendsto (fun n => (q n : ℝ)) Filter.atTop (nhds (Real.sqrt 2)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hq_lt n).le)]
    linarith [hq_gt n]
  have hq_cauchy_K : CauchySeq (fun n => (q n : K)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc := Metric.cauchySeq_iff.mp hq_tendsto.cauchySeq ε hε
    rcases hc with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← Rat.cast_sub, hnorm (q m - q n), Rat.cast_sub, ← dist_eq_norm]
    exact hN m hm n hn
  obtain ⟨r, hr_tendsto⟩ := cauchySeq_tendsto_of_complete hq_cauchy_K
  have hr_sq : r ^ 2 = 2 := by
    have h1 : Filter.Tendsto (fun n => (q n : K) ^ 2) Filter.atTop (nhds (r ^ 2)) :=
      hr_tendsto.pow 2
    have h2 : Filter.Tendsto (fun n => (q n : K) ^ 2) Filter.atTop (nhds (2 : K)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h_eq : (fun n => ‖(q n : K) ^ 2 - 2‖) = (fun n => ‖(q n : ℝ) ^ 2 - 2‖) := by
        ext n
        have hcast : (q n : K) ^ 2 - (2 : K) = (((q n) ^ 2 - 2 : ℚ) : K) := by push_cast; ring
        rw [hcast, hnorm]
        push_cast
        rfl
      rw [h_eq]
      have hlim : Filter.Tendsto (fun n => (q n : ℝ) ^ 2 - 2) Filter.atTop (nhds (Real.sqrt 2 ^ 2 - 2)) :=
        (hq_tendsto.pow 2).sub_const 2
      have hsq2 : Real.sqrt 2 ^ 2 - 2 = 0 := by norm_num
      rw [hsq2] at hlim
      simpa using hlim.norm
    exact tendsto_nhds_unique h1 h2
  have h_norm_1pr : ‖1 + r‖ = 1 + Real.sqrt 2 := by
    have h1 : Filter.Tendsto (fun n => ‖1 + (q n : K)‖) Filter.atTop (nhds ‖1 + r‖) :=
      (tendsto_const_nhds.add hr_tendsto).norm
    have h2 : Filter.Tendsto (fun n => ‖1 + (q n : K)‖) Filter.atTop (nhds (1 + Real.sqrt 2)) := by
      have h_eq : (fun n => ‖1 + (q n : K)‖) = (fun n => ‖1 + (q n : ℝ)‖) := by
        ext n
        have hcast : (1 : K) + (q n : K) = ((1 + q n : ℚ) : K) := by push_cast; ring
        rw [hcast, hnorm]
        push_cast
        rfl
      rw [h_eq]
      have hlim : Filter.Tendsto (fun n => 1 + (q n : ℝ)) Filter.atTop (nhds (1 + Real.sqrt 2)) :=
        tendsto_const_nhds.add hq_tendsto
      have hpos : 0 ≤ 1 + Real.sqrt 2 := by positivity
      simpa [Real.norm_of_nonneg hpos] using hlim.norm
    exact tendsto_nhds_unique h1 h2
  have h1pr_ne : (1 + r) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h_norm_1pr
    have : 0 < 1 + Real.sqrt 2 := by positivity
    linarith
  have hv_all : ∀ p : {p : ℕ // Nat.Prime p}, v p (1 + r) = 1 := by
    intro p
    letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
    have hv2 : v p 2 = ‖(2 : Padic p.val)‖ := by
      simpa using hvq p (2 : ℚ)
    by_cases hp2 : p.val = 2
    · have hv2_lt : v p 2 < 1 := by
        rw [hv2]
        have h2p : (2 : Padic p.val) = (p.val : Padic p.val) := by norm_num [hp2]
        rw [h2p, Padic.norm_p]
        have hp_gt : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
        exact inv_lt_one_of_one_lt₀ hp_gt
      have hvr_lt : v p r < 1 := by
        have hsq : v p r ^ 2 < 1 := by
          rw [← map_pow, hr_sq]
          exact hv2_lt
        nlinarith [v p |>.nonneg r]
      have h_le : v p (1 + r) ≤ 1 := by
        calc v p (1 + r) ≤ max (v p 1) (v p r) := hultra p 1 r
        _ = max 1 (v p r) := by rw [map_one]
        _ ≤ 1 := max_le le_rfl hvr_lt.le
      have h_ge : 1 ≤ v p (1 + r) := by
        have h1 : (1 : ℝ) = v p ((1 + r) + (-r)) := by
          rw [add_neg_cancel_right, (v p).map_one]
        have hle := hultra p (1 + r) (-r)
        rw [← h1, (v p).map_neg] at hle
        exact le_of_not_gt fun hlt => by linarith [max_lt hlt hvr_lt]
      exact le_antisymm h_le h_ge
    · have hv2_eq : v p 2 = 1 := by
        rw [hv2]
        have hndvd : ¬ p.val ∣ 2 := by
          intro hdvd
          have hle := Nat.le_of_dvd (by norm_num) hdvd
          have hge := p.property.two_le
          omega
        exact le_antisymm (by simpa using Padic.norm_int_le_one (p := p.val) 2)
          (not_lt.mp fun hlt => hndvd (by simpa using Padic.norm_natCast_lt_one_iff.mp hlt))
      have hvr_eq : v p r = 1 := by
        have hsq : v p r ^ 2 = 1 := by
          rw [← (v p).map_pow, hr_sq]
          exact hv2_eq
        nlinarith [v p |>.nonneg r]
      have h_le1 : v p (1 + r) ≤ 1 := by
        calc v p (1 + r) ≤ max (v p 1) (v p r) := hultra p 1 r
        _ = 1 := by rw [(v p).map_one, hvr_eq, max_self]
      have h_le2 : v p (1 - r) ≤ 1 := by
        have hsub : 1 - r = 1 + (-r) := sub_eq_add_neg 1 r
        calc v p (1 - r) = v p (1 + (-r)) := by rw [hsub]
        _ ≤ max (v p 1) (v p (-r)) := hultra p 1 (-r)
        _ = 1 := by rw [(v p).map_one, (v p).map_neg, hvr_eq, max_self]
      have hmul : v p (1 + r) * v p (1 - r) = 1 := by
        rw [← (v p).map_mul]
        have heq : (1 + r) * (1 - r) = -1 := by
          linear_combination -hr_sq
        rw [heq, (v p).map_neg, (v p).map_one]
      have h0_1 : 0 ≤ v p (1 + r) := (v p).nonneg _
      have h0_2 : 0 ≤ v p (1 - r) := (v p).nonneg _
      nlinarith
  have hprod_1pr := hprod (1 + r) h1pr_ne
  have hprod_one : HasProd (fun _ : {p : ℕ // Nat.Prime p} => (1 : ℝ)) ‖1 + r‖⁻¹ := by
    simpa [hv_all] using hprod_1pr
  have h_inv_eq_one : ‖1 + r‖⁻¹ = 1 := by
    have ht1 : Filter.Tendsto (fun s : Finset {p : ℕ // Nat.Prime p} => ∏ _p ∈ s, (1 : ℝ))
        Filter.atTop (nhds ‖1 + r‖⁻¹) := hprod_one
    have ht2 : Filter.Tendsto (fun s : Finset {p : ℕ // Nat.Prime p} => ∏ _p ∈ s, (1 : ℝ))
        Filter.atTop (nhds (1 : ℝ)) := by
      simp
    exact tendsto_nhds_unique ht1 ht2
  have h_norm_eq_one : ‖1 + r‖ = 1 := inv_eq_one.mp h_inv_eq_one
  rw [h_norm_1pr] at h_norm_eq_one
  have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
  linarith
