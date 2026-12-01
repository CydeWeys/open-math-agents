import OMAStatements.S_mo_420694
import Mathlib

open OMA.S_mo_420694

private lemma sin_bounds {x x_lo x_hi : ℝ} (h0 : 0 < x_lo) (hle : x_lo ≤ x) (hhi : x ≤ x_hi)
    (h1 : x_hi ≤ 1) :
    x_lo - x_lo ^ 3 / 6 < Real.sin x ∧ Real.sin x ≤ x_hi := by
  have hx0 : 0 < x := lt_of_lt_of_le h0 hle
  have hx1 : x ≤ 1 := hhi.trans h1
  have hxlo1 : x_lo ≤ 1 := hle.trans hx1
  refine ⟨?_, (Real.sin_le hx0.le).trans hhi⟩
  have hdiff : (x - x ^ 3 / 6) - (x_lo - x_lo ^ 3 / 6) =
      (x - x_lo) * (1 - (x ^ 2 + x * x_lo + x_lo ^ 2) / 6) := by ring
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hxx : x * x_lo ≤ 1 := mul_le_one₀ hx1 h0.le hxlo1
  have hlo2 : x_lo ^ 2 ≤ 1 := by nlinarith
  have hfac : 0 ≤ 1 - (x ^ 2 + x * x_lo + x_lo ^ 2) / 6 := by linarith
  have hmono : x_lo - x_lo ^ 3 / 6 ≤ x - x ^ 3 / 6 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hle) hfac
    linarith
  exact lt_of_le_of_lt hmono (Real.sin_gt_sub_cube hx0)

private lemma cos_bounds {x x_lo x_hi : ℝ} (h0 : 0 < x_lo) (hle : x_lo ≤ x) (hhi : x ≤ x_hi)
    (h1 : x_hi ≤ 1) :
    1 - x_hi ^ 2 / 2 ≤ Real.cos x ∧ Real.cos x < 1 - 2 * (x_lo / 2 - (x_lo / 2) ^ 3 / 6) ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le h0 hle
  refine ⟨?_, ?_⟩
  · have h2 : x ^ 2 ≤ x_hi ^ 2 := by gcongr
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  · have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h2
      have hsc := Real.sin_sq_add_cos_sq (x / 2)
      linarith
    have hsb := (sin_bounds (by linarith) (by linarith : x_lo / 2 ≤ x / 2)
      (by linarith : x / 2 ≤ x_hi / 2) (by linarith)).1
    have hlo1 : x_lo ≤ 1 := (hle.trans hhi).trans h1
    have hfac : 0 < 1 - (x_lo / 2) ^ 2 / 6 := by
      have : (x_lo / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
      linarith
    have hpos : 0 < x_lo / 2 - (x_lo / 2) ^ 3 / 6 := by
      have : x_lo / 2 - (x_lo / 2) ^ 3 / 6 = (x_lo / 2) * (1 - (x_lo / 2) ^ 2 / 6) := by ring
      rw [this]
      exact mul_pos (by linarith) hfac
    have hsq : (x_lo / 2 - (x_lo / 2) ^ 3 / 6) ^ 2 < Real.sin (x / 2) ^ 2 := by gcongr
    linarith

private lemma sin_add_even_pi (x : ℝ) (m : ℕ) :
    Real.sin (x + ((2 * m : ℕ) : ℝ) * Real.pi) = Real.sin x := by
  rw [Real.sin_add]
  have hs : Real.sin (((2 * m : ℕ) : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi (2 * m)
  have hc : Real.cos (((2 * m : ℕ) : ℝ) * Real.pi) = 1 := by
    rw [Real.cos_nat_mul_pi, pow_mul, neg_one_sq, one_pow]
  rw [hs, hc]
  ring

private lemma sin_add_odd_pi (x : ℝ) (m : ℕ) :
    Real.sin (x + ((2 * m + 1 : ℕ) : ℝ) * Real.pi) = -Real.sin x := by
  rw [Real.sin_add]
  have hs : Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi (2 * m + 1)
  have hc : Real.cos (((2 * m + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
    rw [Real.cos_nat_mul_pi, pow_add, pow_one, pow_mul, neg_one_sq, one_pow]
    ring
  rw [hs, hc]
  ring

private lemma sin_odd_pi_sub (x : ℝ) (m : ℕ) :
    Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi - x) = Real.sin x := by
  rw [Real.sin_sub]
  have hs : Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi (2 * m + 1)
  have hc : Real.cos (((2 * m + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
    rw [Real.cos_nat_mul_pi, pow_add, pow_one, pow_mul, neg_one_sq, one_pow]
    ring
  rw [hs, hc]
  ring

private lemma eps_bounds :
    (507 / 10 ^ 11 : ℝ) ≤ (823115974 : ℝ) - (262005952 : ℝ) * Real.pi ∧
    (823115974 : ℝ) - (262005952 : ℝ) * Real.pi ≤ (508 / 10 ^ 11 : ℝ) := by
  have hpi_lo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi_hi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  constructor <;> linarith

private lemma hv55_bound :
    (0.926 : ℝ) < (2 : ℝ) ^ (55 : ℤ) * Real.sin (((823116029 - 55 : ℤ) : ℝ)) ^ 2 ∧
    (2 : ℝ) ^ (55 : ℤ) * Real.sin (((823116029 - 55 : ℤ) : ℝ)) ^ 2 < (0.930 : ℝ) := by
  let ε : ℝ := (823115974 : ℝ) - (262005952 : ℝ) * Real.pi
  have hε := eps_bounds
  have hn : ((823116029 - 55 : ℤ) : ℝ) = ε + ((2 * 131002976 : ℕ) : ℝ) * Real.pi := by
    dsimp [ε]; push_cast; ring
  rw [hn, sin_add_even_pi]
  have hsb := sin_bounds (by norm_num) hε.1 hε.2 (by norm_num)
  have hpow : (2 : ℝ) ^ (55 : ℤ) = (2 ^ 55 : ℝ) := by norm_num
  rw [hpow]
  have hlo0 : (0 : ℝ) < 507 / 10 ^ 11 - (507 / 10 ^ 11) ^ 3 / 6 := by norm_num
  have hsq_lo : (507 / 10 ^ 11 - (507 / 10 ^ 11) ^ 3 / 6 : ℝ) ^ 2 < Real.sin ε ^ 2 := by
    gcongr; exact hsb.1
  have hsq_hi : Real.sin ε ^ 2 ≤ (508 / 10 ^ 11 : ℝ) ^ 2 := by
    have hs0 : 0 ≤ Real.sin ε := le_of_lt (lt_trans hlo0 hsb.1)
    gcongr; exact hsb.2
  refine ⟨?_, ?_⟩
  · calc (0.926 : ℝ) < 2 ^ 55 * (507 / 10 ^ 11 - (507 / 10 ^ 11) ^ 3 / 6) ^ 2 := by norm_num
      _ < 2 ^ 55 * Real.sin ε ^ 2 := by gcongr
  · calc (2 : ℝ) ^ 55 * Real.sin ε ^ 2 ≤ 2 ^ 55 * (508 / 10 ^ 11) ^ 2 := by gcongr
      _ < 0.930 := by norm_num

private lemma hv11_bound :
    (0.641 : ℝ) < (2 : ℝ) ^ (11 : ℤ) * Real.sin (((823116029 - 11 : ℤ) : ℝ)) ^ 2 ∧
    (2 : ℝ) ^ (11 : ℤ) * Real.sin (((823116029 - 11 : ℤ) : ℝ)) ^ 2 < (0.643 : ℝ) := by
  let ε : ℝ := (823115974 : ℝ) - (262005952 : ℝ) * Real.pi
  have hε := eps_bounds
  let u11 : ℝ := 44 - 14 * Real.pi + ε
  have hn : ((823116029 - 11 : ℤ) : ℝ) = u11 + ((2 * 131002983 : ℕ) : ℝ) * Real.pi := by
    dsimp [ε, u11]; push_cast; ring
  rw [hn, sin_add_even_pi]
  have hpi_lo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi_hi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hu_lo : (0.0177 : ℝ) ≤ u11 := by dsimp [u11]; linarith [hε.1]
  have hu_hi : u11 ≤ (0.01771 : ℝ) := by dsimp [u11]; linarith [hε.2]
  have hsb := sin_bounds (by norm_num) hu_lo hu_hi (by norm_num)
  have hpow : (2 : ℝ) ^ (11 : ℤ) = (2048 : ℝ) := by norm_num
  rw [hpow]
  have hlo0 : (0 : ℝ) < 0.0177 - 0.0177 ^ 3 / 6 := by norm_num
  have hsq_lo : (0.0177 - 0.0177 ^ 3 / 6 : ℝ) ^ 2 < Real.sin u11 ^ 2 := by
    gcongr; exact hsb.1
  have hsq_hi : Real.sin u11 ^ 2 ≤ (0.01771 : ℝ) ^ 2 := by
    have hs0 : 0 ≤ Real.sin u11 := le_of_lt (lt_trans hlo0 hsb.1)
    gcongr; exact hsb.2
  refine ⟨?_, ?_⟩
  · calc (0.641 : ℝ) < 2048 * (0.0177 - 0.0177 ^ 3 / 6) ^ 2 := by norm_num
      _ < 2048 * Real.sin u11 ^ 2 := by gcongr
  · calc (2048 : ℝ) * Real.sin u11 ^ 2 ≤ 2048 * 0.01771 ^ 2 := by gcongr
      _ < 0.643 := by norm_num

private lemma hv0_bound :
    (0.999 : ℝ) < (2 : ℝ) ^ (0 : ℤ) * Real.sin (((823116029 - 0 : ℤ) : ℝ)) ^ 2 ∧
    (2 : ℝ) ^ (0 : ℤ) * Real.sin (((823116029 - 0 : ℤ) : ℝ)) ^ 2 ≤ (1 : ℝ) := by
  let ε : ℝ := (823115974 : ℝ) - (262005952 : ℝ) * Real.pi
  have hε := eps_bounds
  let y0 : ℝ := 55 - (35 / 2 : ℝ) * Real.pi + ε
  have hn : ((823116029 - 0 : ℤ) : ℝ) = (Real.pi / 2 + y0) + ((2 * 131002984 + 1 : ℕ) : ℝ) * Real.pi := by
    dsimp [ε, y0]; push_cast; ring
  rw [hn, sin_add_odd_pi, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp only [one_mul, zero_mul, add_zero]
  have hpi_lo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi_hi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hy_lo : (0.022 : ℝ) ≤ y0 := by dsimp [y0]; linarith [hε.1]
  have hy_hi : y0 ≤ (0.023 : ℝ) := by dsimp [y0]; linarith [hε.2]
  have hcb := cos_bounds (by norm_num) hy_lo hy_hi (by norm_num)
  have hpow : (2 : ℝ) ^ (0 : ℤ) = (1 : ℝ) := by norm_num
  rw [hpow, one_mul, neg_sq]
  refine ⟨?_, Real.cos_sq_le_one y0⟩
  have hlo0 : (0 : ℝ) < 1 - 0.023 ^ 2 / 2 := by norm_num
  have hsq_lo : (1 - 0.023 ^ 2 / 2 : ℝ) ^ 2 ≤ Real.cos y0 ^ 2 := by
    gcongr; exact hcb.1
  linarith [show (0.999 : ℝ) < (1 - 0.023 ^ 2 / 2) ^ 2 by norm_num]

private lemma hv1_bound :
    (0.624 : ℝ) < (2 : ℝ) ^ (1 : ℤ) * Real.sin (((823116029 - 1 : ℤ) : ℝ)) ^ 2 ∧
    (2 : ℝ) ^ (1 : ℤ) * Real.sin (((823116029 - 1 : ℤ) : ℝ)) ^ 2 < (0.625 : ℝ) := by
  let ε : ℝ := (823115974 : ℝ) - (262005952 : ℝ) * Real.pi
  have hε := eps_bounds
  let y1 : ℝ := 54 - (103 / 6 : ℝ) * Real.pi + ε
  have hn : ((823116029 - 1 : ℤ) : ℝ) = (Real.pi / 6 + y1) + ((2 * 131002984 + 1 : ℕ) : ℝ) * Real.pi := by
    dsimp [ε, y1]; push_cast; ring
  rw [hn, sin_add_odd_pi, Real.sin_add, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have hpi_lo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi_hi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hy_lo : (0.0693 : ℝ) ≤ y1 := by dsimp [y1]; linarith [hε.1]
  have hy_hi : y1 ≤ (0.06935 : ℝ) := by dsimp [y1]; linarith [hε.2]
  have hcb := cos_bounds (by norm_num) hy_lo hy_hi (by norm_num)
  have hsb := sin_bounds (by norm_num) hy_lo hy_hi (by norm_num)
  have hr3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.73205)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr3_hi : Real.sqrt 3 < (1.73206 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.73206)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc_pos : 0 < Real.cos y1 := lt_of_lt_of_le (by norm_num) hcb.1
  have hs_pos : 0 < Real.sin y1 := lt_trans (by norm_num) hsb.1
  have ht1 : (1.73205 : ℝ) / 2 * (0.0693 - 0.0693 ^ 3 / 6) < Real.sqrt 3 / 2 * Real.sin y1 := by
    have h1 := mul_lt_mul_of_pos_right (by linarith : (1.73205 : ℝ) / 2 < Real.sqrt 3 / 2)
      (by norm_num : (0 : ℝ) < 0.0693 - 0.0693 ^ 3 / 6)
    have h2 := mul_lt_mul_of_pos_left hsb.1 (by positivity : (0 : ℝ) < Real.sqrt 3 / 2)
    exact lt_trans h1 h2
  have ht2 : Real.sqrt 3 / 2 * Real.sin y1 ≤ (1.73206 : ℝ) / 2 * 0.06935 := by
    apply mul_le_mul
    · linarith
    · exact hsb.2
    · exact hs_pos.le
    · norm_num
  have hs1_lo : (0.5587 : ℝ) < 1 / 2 * Real.cos y1 + Real.sqrt 3 / 2 * Real.sin y1 := by
    have : (0.5587 : ℝ) < 1 / 2 * (1 - 0.06935 ^ 2 / 2) + 1.73205 / 2 * (0.0693 - 0.0693 ^ 3 / 6) := by norm_num
    linarith [hcb.1]
  have hs1_hi : 1 / 2 * Real.cos y1 + Real.sqrt 3 / 2 * Real.sin y1 < (0.5589 : ℝ) := by
    have : 1 / 2 * (1 - 2 * (0.0693 / 2 - (0.0693 / 2) ^ 3 / 6) ^ 2) + (1.73206 : ℝ) / 2 * 0.06935 < 0.5589 := by norm_num
    linarith [hcb.2]
  have hpow : (2 : ℝ) ^ (1 : ℤ) = (2 : ℝ) := by norm_num
  rw [hpow, neg_sq]
  have hsq_lo : (0.5587 : ℝ) ^ 2 < (1 / 2 * Real.cos y1 + Real.sqrt 3 / 2 * Real.sin y1) ^ 2 := by
    gcongr
  have hsq_hi : (1 / 2 * Real.cos y1 + Real.sqrt 3 / 2 * Real.sin y1) ^ 2 < (0.5589 : ℝ) ^ 2 := by
    have hpos : 0 ≤ 1 / 2 * Real.cos y1 + Real.sqrt 3 / 2 * Real.sin y1 := by linarith
    gcongr
  refine ⟨?_, ?_⟩
  · calc (0.624 : ℝ) < 2 * 0.5587 ^ 2 := by norm_num
      _ < 2 * (1 / 2 * Real.cos y1 + Real.sqrt 3 / 2 * Real.sin y1) ^ 2 := by gcongr
  · calc 2 * (1 / 2 * Real.cos y1 + Real.sqrt 3 / 2 * Real.sin y1) ^ 2 < 2 * 0.5589 ^ 2 := by gcongr
      _ < 0.625 := by norm_num

private lemma hv2_bound :
    (0.6265 : ℝ) < (2 : ℝ) ^ (2 : ℤ) * Real.sin (((823116029 - 2 : ℤ) : ℝ)) ^ 2 ∧
    (2 : ℝ) ^ (2 : ℤ) * Real.sin (((823116029 - 2 : ℤ) : ℝ)) ^ 2 < (0.6275 : ℝ) := by
  let ε : ℝ := (823115974 : ℝ) - (262005952 : ℝ) * Real.pi
  have hε := eps_bounds
  let y2 : ℝ := (135 / 8 : ℝ) * Real.pi - 53 - ε
  have hn : ((823116029 - 2 : ℤ) : ℝ) =
      ((2 * 131002984 + 1 : ℕ) : ℝ) * Real.pi - (Real.pi / 8 + y2) := by
    dsimp [ε, y2]; push_cast; ring
  rw [hn, sin_odd_pi_sub, Real.sin_add, Real.sin_pi_div_eight, Real.cos_pi_div_eight]
  have hpi_lo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi_hi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hy_lo : (0.01437 : ℝ) ≤ y2 := by dsimp [y2]; linarith [hε.2]
  have hy_hi : y2 ≤ (0.01438 : ℝ) := by dsimp [y2]; linarith [hε.1]
  have hcb := cos_bounds (by norm_num) hy_lo hy_hi (by norm_num)
  have hsb := sin_bounds (by norm_num) hy_lo hy_hi (by norm_num)
  have hr2_lo : (1.41421 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41421)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr2_hi : Real.sqrt 2 < (1.41422 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41422)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsp8_lo : (0.38268 : ℝ) < Real.sqrt (2 - Real.sqrt 2) / 2 := by
    have hsq : (0.76536 : ℝ) ^ 2 < 2 - Real.sqrt 2 := by
      linarith [show (0.76536 : ℝ) ^ 2 < 2 - 1.41422 by norm_num]
    have hrt : (0.76536 : ℝ) < Real.sqrt (2 - Real.sqrt 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.76536)]
      exact Real.sqrt_lt_sqrt (by norm_num) hsq
    linarith
  have hsp8_hi : Real.sqrt (2 - Real.sqrt 2) / 2 < (0.38269 : ℝ) := by
    have hsq : 2 - Real.sqrt 2 < (0.76538 : ℝ) ^ 2 := by
      linarith [show 2 - (1.41421 : ℝ) < 0.76538 ^ 2 by norm_num]
    have hrt : Real.sqrt (2 - Real.sqrt 2) < (0.76538 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.76538)]
      exact Real.sqrt_lt_sqrt (by linarith) hsq
    linarith
  have hcp8_lo : (0.92387 : ℝ) < Real.sqrt (2 + Real.sqrt 2) / 2 := by
    have hsq : (1.84774 : ℝ) ^ 2 < 2 + Real.sqrt 2 := by
      linarith [show (1.84774 : ℝ) ^ 2 < 2 + 1.41421 by norm_num]
    have hrt : (1.84774 : ℝ) < Real.sqrt (2 + Real.sqrt 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.84774)]
      exact Real.sqrt_lt_sqrt (by norm_num) hsq
    linarith
  have hcp8_hi : Real.sqrt (2 + Real.sqrt 2) / 2 < (0.92389 : ℝ) := by
    have hsq : 2 + Real.sqrt 2 < (1.84777 : ℝ) ^ 2 := by
      linarith [show 2 + (1.41422 : ℝ) < 1.84777 ^ 2 by norm_num]
    have hrt : Real.sqrt (2 + Real.sqrt 2) < (1.84777 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.84777)]
      exact Real.sqrt_lt_sqrt (by linarith) hsq
    linarith
  have hc_pos : 0 < Real.cos y2 := lt_of_lt_of_le (by norm_num) hcb.1
  have hs_pos : 0 < Real.sin y2 := lt_trans (by norm_num) hsb.1
  have ht1_lo : (0.38268 : ℝ) * (1 - 0.01438 ^ 2 / 2) < Real.sqrt (2 - Real.sqrt 2) / 2 * Real.cos y2 := by
    have h1 := mul_lt_mul_of_pos_right hsp8_lo (by norm_num : (0 : ℝ) < 1 - 0.01438 ^ 2 / 2)
    have h2 := mul_le_mul_of_nonneg_left hcb.1 (by linarith : (0 : ℝ) ≤ Real.sqrt (2 - Real.sqrt 2) / 2)
    exact lt_of_lt_of_le h1 h2
  have ht1_hi : Real.sqrt (2 - Real.sqrt 2) / 2 * Real.cos y2 < (0.38269 : ℝ) := by
    have h1 : Real.sqrt (2 - Real.sqrt 2) / 2 * Real.cos y2 ≤ Real.sqrt (2 - Real.sqrt 2) / 2 * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one y2) (by linarith : (0 : ℝ) ≤ Real.sqrt (2 - Real.sqrt 2) / 2)
    linarith
  have ht2_lo : (0.92387 : ℝ) * (0.01437 - 0.01437 ^ 3 / 6) < Real.sqrt (2 + Real.sqrt 2) / 2 * Real.sin y2 := by
    have h1 := mul_lt_mul_of_pos_right hcp8_lo (by norm_num : (0 : ℝ) < 0.01437 - 0.01437 ^ 3 / 6)
    have h2 := mul_lt_mul_of_pos_left hsb.1 (by linarith : (0 : ℝ) < Real.sqrt (2 + Real.sqrt 2) / 2)
    exact lt_trans h1 h2
  have ht2_hi : Real.sqrt (2 + Real.sqrt 2) / 2 * Real.sin y2 < (0.92389 : ℝ) * 0.01438 := by
    exact mul_lt_mul hcp8_hi hsb.2 hs_pos (by norm_num)
  have hs2_lo : (0.3958 : ℝ) <
      Real.sqrt (2 - Real.sqrt 2) / 2 * Real.cos y2 +
      Real.sqrt (2 + Real.sqrt 2) / 2 * Real.sin y2 := by
    have : (0.3958 : ℝ) < 0.38268 * (1 - 0.01438 ^ 2 / 2) + 0.92387 * (0.01437 - 0.01437 ^ 3 / 6) := by norm_num
    linarith
  have hs2_hi :
      Real.sqrt (2 - Real.sqrt 2) / 2 * Real.cos y2 +
      Real.sqrt (2 + Real.sqrt 2) / 2 * Real.sin y2 < (0.39605 : ℝ) := by
    have : (0.38269 : ℝ) + 0.92389 * 0.01438 < 0.39605 := by norm_num
    linarith
  have hpow : (2 : ℝ) ^ (2 : ℤ) = (4 : ℝ) := by norm_num
  rw [hpow]
  have hsq_lo : (0.3958 : ℝ) ^ 2 <
      (Real.sqrt (2 - Real.sqrt 2) / 2 * Real.cos y2 + Real.sqrt (2 + Real.sqrt 2) / 2 * Real.sin y2) ^ 2 := by
    gcongr
  have hsq_hi :
      (Real.sqrt (2 - Real.sqrt 2) / 2 * Real.cos y2 + Real.sqrt (2 + Real.sqrt 2) / 2 * Real.sin y2) ^ 2 <
      (0.39605 : ℝ) ^ 2 := by
    have hpos : 0 ≤ Real.sqrt (2 - Real.sqrt 2) / 2 * Real.cos y2 + Real.sqrt (2 + Real.sqrt 2) / 2 * Real.sin y2 := by linarith
    gcongr
  refine ⟨?_, ?_⟩
  · calc (0.6265 : ℝ) < 4 * 0.3958 ^ 2 := by norm_num
      _ < 4 * (Real.sqrt (2 - Real.sqrt 2) / 2 * Real.cos y2 + Real.sqrt (2 + Real.sqrt 2) / 2 * Real.sin y2) ^ 2 := by gcongr
  · calc 4 * (Real.sqrt (2 - Real.sqrt 2) / 2 * Real.cos y2 + Real.sqrt (2 + Real.sqrt 2) / 2 * Real.sin y2) ^ 2
      _ < 4 * 0.39605 ^ 2 := by gcongr
      _ < 0.6275 := by norm_num

private lemma main_of_bounds (k₀ : ℤ)
    (hv1 : (0.624 : ℝ) < (2 : ℝ) ^ (1 : ℤ) * Real.sin ((k₀ - 1 : ℤ) : ℝ) ^ 2 ∧
      (2 : ℝ) ^ (1 : ℤ) * Real.sin ((k₀ - 1 : ℤ) : ℝ) ^ 2 < (0.625 : ℝ))
    (hv2 : (0.6265 : ℝ) < (2 : ℝ) ^ (2 : ℤ) * Real.sin ((k₀ - 2 : ℤ) : ℝ) ^ 2 ∧
      (2 : ℝ) ^ (2 : ℤ) * Real.sin ((k₀ - 2 : ℤ) : ℝ) ^ 2 < (0.6275 : ℝ))
    (hv11 : (0.641 : ℝ) < (2 : ℝ) ^ (11 : ℤ) * Real.sin ((k₀ - 11 : ℤ) : ℝ) ^ 2 ∧
      (2 : ℝ) ^ (11 : ℤ) * Real.sin ((k₀ - 11 : ℤ) : ℝ) ^ 2 < (0.643 : ℝ))
    (hv55 : (0.926 : ℝ) < (2 : ℝ) ^ (55 : ℤ) * Real.sin ((k₀ - 55 : ℤ) : ℝ) ^ 2 ∧
      (2 : ℝ) ^ (55 : ℤ) * Real.sin ((k₀ - 55 : ℤ) : ℝ) ^ 2 < (0.930 : ℝ))
    (hv0 : (0.999 : ℝ) < (2 : ℝ) ^ (0 : ℤ) * Real.sin ((k₀ - 0 : ℤ) : ℝ) ^ 2 ∧
      (2 : ℝ) ^ (0 : ℤ) * Real.sin ((k₀ - 0 : ℤ) : ℝ) ^ 2 ≤ (1 : ℝ)) :
    ¬ ((Set.range (fun n : ℤ => Real.sin (n : ℝ) ^ 2 / (2 : ℝ) ^ n) ∩
        Set.Icc (1 / (2 : ℝ) ^ (k₀ + 1)) (1 / (2 : ℝ) ^ k₀)).encard < 5) := by
  intro hk
  let f : ℤ → ℝ := fun n => Real.sin (n : ℝ) ^ 2 / (2 : ℝ) ^ n
  have hshift (j : ℤ) : f (k₀ - j) * (2 : ℝ) ^ k₀ = (2 : ℝ) ^ j * Real.sin ((k₀ - j : ℤ) : ℝ) ^ 2 := by
    dsimp [f]
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    rw [div_mul_eq_mul_div, div_eq_iff (zpow_ne_zero _ h2)]
    have hpow : (2 : ℝ) ^ (k₀ - j) * (2 : ℝ) ^ j = (2 : ℝ) ^ k₀ := by
      rw [← zpow_add₀ h2, sub_add_cancel]
    calc Real.sin ((k₀ - j : ℤ) : ℝ) ^ 2 * (2 : ℝ) ^ k₀
        = Real.sin ((k₀ - j : ℤ) : ℝ) ^ 2 * ((2 : ℝ) ^ (k₀ - j) * (2 : ℝ) ^ j) := by rw [hpow]
      _ = (2 : ℝ) ^ j * Real.sin ((k₀ - j : ℤ) : ℝ) ^ 2 * (2 : ℝ) ^ (k₀ - j) := by ring
  have hw1 : (0.624 : ℝ) < f (k₀ - 1) * (2 : ℝ) ^ k₀ ∧ f (k₀ - 1) * (2 : ℝ) ^ k₀ < (0.625 : ℝ) := by
    rw [hshift 1]; exact hv1
  have hw2 : (0.6265 : ℝ) < f (k₀ - 2) * (2 : ℝ) ^ k₀ ∧ f (k₀ - 2) * (2 : ℝ) ^ k₀ < (0.6275 : ℝ) := by
    rw [hshift 2]; exact hv2
  have hw11 : (0.641 : ℝ) < f (k₀ - 11) * (2 : ℝ) ^ k₀ ∧ f (k₀ - 11) * (2 : ℝ) ^ k₀ < (0.643 : ℝ) := by
    rw [hshift 11]; exact hv11
  have hw55 : (0.926 : ℝ) < f (k₀ - 55) * (2 : ℝ) ^ k₀ ∧ f (k₀ - 55) * (2 : ℝ) ^ k₀ < (0.930 : ℝ) := by
    rw [hshift 55]; exact hv55
  have hw0 : (0.999 : ℝ) < f (k₀ - 0) * (2 : ℝ) ^ k₀ ∧ f (k₀ - 0) * (2 : ℝ) ^ k₀ ≤ (1 : ℝ) := by
    rw [hshift 0]; exact hv0
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k₀ := by positivity
  have hmem : ∀ n : ℤ, (1 / 2 : ℝ) ≤ f n * (2 : ℝ) ^ k₀ → f n * (2 : ℝ) ^ k₀ ≤ 1 →
      f n ∈ Set.range f ∩ Set.Icc (1 / (2 : ℝ) ^ (k₀ + 1)) (1 / (2 : ℝ) ^ k₀) := by
    intro n hlo hhi
    refine ⟨⟨n, rfl⟩, ?_, ?_⟩
    · rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      have : 1 / ((2 : ℝ) ^ k₀ * 2) = (1 / 2 : ℝ) / (2 : ℝ) ^ k₀ := by ring
      rw [this, div_le_iff₀ h2pos]
      exact hlo
    · rw [le_div_iff₀ h2pos]
      exact hhi
  have h12 : f (k₀ - 1) < f (k₀ - 2) :=
    lt_of_mul_lt_mul_right (by linarith [hw1.2, hw2.1]) h2pos.le
  have h211 : f (k₀ - 2) < f (k₀ - 11) :=
    lt_of_mul_lt_mul_right (by linarith [hw2.2, hw11.1]) h2pos.le
  have h1155 : f (k₀ - 11) < f (k₀ - 55) :=
    lt_of_mul_lt_mul_right (by linarith [hw11.2, hw55.1]) h2pos.le
  have h550 : f (k₀ - 55) < f (k₀ - 0) :=
    lt_of_mul_lt_mul_right (by linarith [hw55.2, hw0.1]) h2pos.le
  let T : Finset ℝ := {f (k₀ - 1), f (k₀ - 2), f (k₀ - 11), f (k₀ - 55), f (k₀ - 0)}
  have hT_card : T.card = 5 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact ne_of_lt h550
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> linarith [h1155, h550]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> linarith [h211, h1155, h550]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h) <;> linarith [h12, h211, h1155, h550]
  have hT_sub : (T : Set ℝ) ⊆ Set.range f ∩ Set.Icc (1 / (2 : ℝ) ^ (k₀ + 1)) (1 / (2 : ℝ) ^ k₀) := by
    intro x hx
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hmem (k₀ - 1) (by linarith [hw1.1]) (by linarith [hw1.2])
    · exact hmem (k₀ - 2) (by linarith [hw2.1]) (by linarith [hw2.2])
    · exact hmem (k₀ - 11) (by linarith [hw11.1]) (by linarith [hw11.2])
    · exact hmem (k₀ - 55) (by linarith [hw55.1]) (by linarith [hw55.2])
    · exact hmem (k₀ - 0) (by linarith [hw0.1]) hw0.2
  have hcard_le : (5 : ℕ∞) ≤
      (Set.range f ∩ Set.Icc (1 / (2 : ℝ) ^ (k₀ + 1)) (1 / (2 : ℝ) ^ k₀)).encard := by
    calc (5 : ℕ∞) = (T.card : ℕ∞) := by rw [hT_card]; norm_cast
      _ = (T : Set ℝ).encard := (Set.encard_coe_eq_coe_finsetCard T).symm
      _ ≤ _ := Set.encard_le_encard hT_sub
  exact not_lt.mpr hcard_le hk

theorem OMA.solution : type_of% @OMA.S_mo_420694.main := by
  intro hall
  exact main_of_bounds 823116029 hv1_bound hv2_bound hv11_bound hv55_bound hv0_bound (hall 823116029)
