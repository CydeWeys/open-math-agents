import OMAStatements.S_mo_141185
import Mathlib

open OMA.S_mo_141185

private lemma hasDerivAt_Li2_tsum {z : ℝ} (hz : |z| < 1) :
    HasDerivAt Li2 (∑' k : ℕ, z ^ k / ((k : ℝ) + 1)) z := by
  set r : ℝ := (|z| + 1) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : z ∈ Set.Ioo (-r) r := by
    have : |z| < r := by dsimp [r]; linarith
    exact abs_lt.mp this
  have h0r : (0 : ℝ) ∈ Set.Ioo (-r) r := by
    have : 0 < r := by positivity
    exact ⟨by linarith, this⟩
  have hu : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun k : ℕ => r ^ k)
    (g := fun k (w : ℝ) => w ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
    (g' := fun k (w : ℝ) => w ^ k / ((k : ℝ) + 1))
    hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => ?_) (fun k y hy => ?_) h0r ?_ hzr
  · have hpow : HasDerivAt (fun w : ℝ => w ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
        (((k + 1 : ℕ) : ℝ) * y ^ k / ((k : ℝ) + 1) ^ 2) y :=
      (hasDerivAt_pow (k + 1) y).div_const _
    refine hpow.congr_deriv ?_
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  · rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hyr : |y| ≤ r := le_of_lt (abs_lt.mpr hy)
    calc
      |y| ^ k / ((k : ℝ) + 1) ≤ |y| ^ k / 1 := by
        gcongr
        linarith
      _ = |y| ^ k := div_one _
      _ ≤ r ^ k := pow_le_pow_left₀ (abs_nonneg y) hyr k
  · simpa using summable_zero (α := ℝ) (ι := ℕ)

private lemma hasDerivAt_Li2_at_zero : HasDerivAt Li2 1 0 := by
  have h := hasDerivAt_Li2_tsum (z := 0) (by norm_num)
  refine h.congr_deriv ?_
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

private lemma hasDerivAt_Li2_of_ne_zero {z : ℝ} (hz0 : z ≠ 0) (hz : |z| < 1) :
    HasDerivAt Li2 (-Real.log (1 - z) / z) z := by
  have h := hasDerivAt_Li2_tsum hz
  refine h.congr_deriv ?_
  have hsum : HasSum (fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - z)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one hz
  have hmul : z * (∑' k : ℕ, z ^ k / ((k : ℝ) + 1)) =
      ∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) := by
    have hs : Summable (fun k : ℕ => z ^ k / ((k : ℝ) + 1)) := by
      refine .of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg z) hz) fun k => ?_
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      calc
        |z| ^ k / ((k : ℝ) + 1) ≤ |z| ^ k / 1 := by gcongr; linarith
        _ = |z| ^ k := div_one _
    rw [← hs.tsum_mul_left]
    congr 1
    ext k
    rw [pow_succ']
    ring
  rw [hsum.tsum_eq] at hmul
  exact (eq_div_iff_mul_eq hz0).mpr (by linarith)

private noncomputable def F (v : ℝ) : ℝ :=
  Li2 (v ^ 2) - 4 * Li2 v + 4 * Li2 (2 * v / (v + 1)) - Li2 (4 * v / (v + 1) ^ 2)

private lemma F_zero : F 0 = 0 := by
  have h0 : Li2 0 = 0 := by simp [Li2]
  simp [F, h0]

private lemma hasDerivAt_F_zero : HasDerivAt F 0 0 := by
  have hp2 : HasDerivAt (fun w : ℝ => w ^ 2) 0 (0 : ℝ) :=
    (hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num)
  have h1 : HasDerivAt (fun w : ℝ => Li2 (w ^ 2)) (1 * 0) (0 : ℝ) :=
    hasDerivAt_Li2_at_zero.comp_of_eq (0 : ℝ) hp2 (by norm_num)
  have h2 : HasDerivAt (fun w : ℝ => 4 * Li2 w) (4 * 1) (0 : ℝ) :=
    hasDerivAt_Li2_at_zero.const_mul 4
  have hq3 : HasDerivAt (fun w : ℝ => 2 * w / (w + 1)) 2 (0 : ℝ) := by
    have hnum : HasDerivAt (fun w : ℝ => 2 * w) 2 (0 : ℝ) :=
      ((hasDerivAt_id (0 : ℝ)).const_mul 2).congr_deriv (by norm_num)
    have hden : HasDerivAt (fun w : ℝ => w + 1) 1 (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).add_const 1
    exact (hnum.div hden (by norm_num)).congr_deriv (by norm_num)
  have h3 : HasDerivAt (fun w : ℝ => 4 * Li2 (2 * w / (w + 1))) (4 * (1 * 2)) (0 : ℝ) :=
    (hasDerivAt_Li2_at_zero.comp_of_eq (0 : ℝ) hq3 (by norm_num)).const_mul 4
  have hq4 : HasDerivAt (fun w : ℝ => 4 * w / (w + 1) ^ 2) 4 (0 : ℝ) := by
    have hnum : HasDerivAt (fun w : ℝ => 4 * w) 4 (0 : ℝ) :=
      ((hasDerivAt_id (0 : ℝ)).const_mul 4).congr_deriv (by norm_num)
    have hadd : HasDerivAt (fun w : ℝ => w + 1) 1 (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).add_const 1
    have hden : HasDerivAt (fun w : ℝ => (w + 1) ^ 2) 2 (0 : ℝ) :=
      ((hasDerivAt_pow 2 ((0 : ℝ) + 1)).comp_of_eq (0 : ℝ) hadd rfl).congr_deriv (by norm_num)
    exact (hnum.div hden (by norm_num)).congr_deriv (by norm_num)
  have h4 : HasDerivAt (fun w : ℝ => Li2 (4 * w / (w + 1) ^ 2)) (1 * 4) (0 : ℝ) :=
    hasDerivAt_Li2_at_zero.comp_of_eq (0 : ℝ) hq4 (by norm_num)
  exact (((h1.sub h2).add h3).sub h4).congr_deriv (by norm_num)

private lemma hasDerivAt_F_pos {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    HasDerivAt F 0 v := by
  have hv_add : v + 1 ≠ 0 := by linarith
  have hv_pos : 0 < 1 - v := by linarith
  have hv1p_pos : 0 < v + 1 := by linarith
  have h1_arg : |v ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg v)]
    nlinarith
  have h2_arg : |v| < 1 := by
    rw [abs_of_pos hv0]
    exact hv1
  have h3_val : 0 < 2 * v / (v + 1) := by positivity
  have h3_lt : 2 * v / (v + 1) < 1 := by
    rw [div_lt_one hv1p_pos]
    linarith
  have h3_arg : |2 * v / (v + 1)| < 1 := by
    rw [abs_of_pos h3_val]
    exact h3_lt
  have h4_val : 0 < 4 * v / (v + 1) ^ 2 := by positivity
  have h4_lt : 4 * v / (v + 1) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have h4_arg : |4 * v / (v + 1) ^ 2| < 1 := by
    rw [abs_of_pos h4_val]
    exact h4_lt
  have d1 : HasDerivAt (fun w : ℝ => Li2 (w ^ 2))
      ((-Real.log (1 - v ^ 2) / v ^ 2) * (2 * v)) v := by
    have hp : HasDerivAt (fun w : ℝ => w ^ 2) (2 * v) v :=
      (hasDerivAt_pow 2 v).congr_deriv (by ring)
    exact (hasDerivAt_Li2_of_ne_zero (z := v ^ 2) (by positivity) h1_arg).comp_of_eq v hp rfl
  have d2 : HasDerivAt (fun w : ℝ => 4 * Li2 w)
      (4 * (-Real.log (1 - v) / v)) v :=
    (hasDerivAt_Li2_of_ne_zero (z := v) hv0.ne' h2_arg).const_mul 4
  have dq3 : HasDerivAt (fun w : ℝ => 2 * w / (w + 1))
      (2 / (v + 1) ^ 2) v := by
    have hnum : HasDerivAt (fun w : ℝ => 2 * w) 2 v :=
      ((hasDerivAt_id v).const_mul 2).congr_deriv (by norm_num)
    have hden : HasDerivAt (fun w : ℝ => w + 1) 1 v :=
      (hasDerivAt_id v).add_const 1
    refine (hnum.div hden hv_add).congr_deriv ?_
    field_simp
    ring
  have d3 : HasDerivAt (fun w : ℝ => 4 * Li2 (2 * w / (w + 1)))
      (4 * ((-Real.log (1 - 2 * v / (v + 1)) / (2 * v / (v + 1))) * (2 / (v + 1) ^ 2))) v :=
    ((hasDerivAt_Li2_of_ne_zero (z := 2 * v / (v + 1)) h3_val.ne' h3_arg).comp_of_eq v dq3 rfl).const_mul 4
  have dq4 : HasDerivAt (fun w : ℝ => 4 * w / (w + 1) ^ 2)
      (4 * (1 - v) / (v + 1) ^ 3) v := by
    have hnum : HasDerivAt (fun w : ℝ => 4 * w) 4 v :=
      ((hasDerivAt_id v).const_mul 4).congr_deriv (by norm_num)
    have hadd : HasDerivAt (fun w : ℝ => w + 1) 1 v :=
      (hasDerivAt_id v).add_const 1
    have hden : HasDerivAt (fun w : ℝ => (w + 1) ^ 2) (2 * (v + 1)) v :=
      ((hasDerivAt_pow 2 (v + 1)).comp_of_eq v hadd rfl).congr_deriv (by ring)
    refine (hnum.div hden (pow_ne_zero 2 hv_add)).congr_deriv ?_
    field_simp
    ring
  have d4 : HasDerivAt (fun w : ℝ => Li2 (4 * w / (w + 1) ^ 2))
      ((-Real.log (1 - 4 * v / (v + 1) ^ 2) / (4 * v / (v + 1) ^ 2)) *
        (4 * (1 - v) / (v + 1) ^ 3)) v :=
    (hasDerivAt_Li2_of_ne_zero (z := 4 * v / (v + 1) ^ 2) h4_val.ne' h4_arg).comp_of_eq v dq4 rfl
  refine (((d1.sub d2).add d3).sub d4).congr_deriv ?_
  have hlog1 : Real.log (1 - v ^ 2) = Real.log (1 - v) + Real.log (v + 1) := by
    rw [show 1 - v ^ 2 = (1 - v) * (v + 1) by ring]
    exact Real.log_mul hv_pos.ne' hv1p_pos.ne'
  have hlog3 : Real.log (1 - 2 * v / (v + 1)) = Real.log (1 - v) - Real.log (v + 1) := by
    rw [show 1 - 2 * v / (v + 1) = (1 - v) / (v + 1) by field_simp; ring]
    exact Real.log_div hv_pos.ne' hv1p_pos.ne'
  have hlog4 : Real.log (1 - 4 * v / (v + 1) ^ 2) =
      2 * (Real.log (1 - v) - Real.log (v + 1)) := by
    rw [show 1 - 4 * v / (v + 1) ^ 2 = ((1 - v) / (v + 1)) ^ 2 by field_simp; ring,
      Real.log_pow, Real.log_div hv_pos.ne' hv1p_pos.ne']
    ring
  rw [hlog1, hlog3, hlog4]
  field_simp
  ring

private lemma F_eq_zero {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) : F v = 0 := by
  have hderiv : ∀ y ∈ Set.Ico (0 : ℝ) v, HasDerivWithinAt F 0 (Set.Ici y) y := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · exact hasDerivAt_F_zero.hasDerivWithinAt
    · exact (hasDerivAt_F_pos hy0 (lt_trans hy.2 hv1)).hasDerivWithinAt
  have hcont : ContinuousOn F (Set.Icc (0 : ℝ) v) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · exact hasDerivAt_F_zero.continuousAt.continuousWithinAt
    · exact (hasDerivAt_F_pos hy0 (lt_of_le_of_lt hy.2 hv1)).continuousAt.continuousWithinAt
  have heq := constant_of_has_deriv_right_zero hcont hderiv v ⟨hv0.le, le_rfl⟩
  rw [heq, F_zero]

theorem OMA.solution : type_of% @OMA.S_mo_141185.main := by
  intro n hn x hx1 hx2 hxeq
  let v : ℝ := 1 / x ^ (n + 1)
  have hx_pos : 0 < x := by linarith
  have hxp_gt1 : 1 < x ^ (n + 1) := one_lt_pow₀ hx1 (by omega)
  have hv0 : 0 < v := by positivity
  have hv1 : v < 1 := by
    dsimp [v]
    rw [div_lt_one (by positivity)]
    exact hxp_gt1
  have hv_rel : 2 * (1 / x) - 1 = v := by
    have hxpow : x ^ (n + 1) ≠ 0 := by positivity
    have hmul : (2 * (1 / x) - 1) * x ^ (n + 1) = 1 := by
      calc
        (2 * (1 / x) - 1) * x ^ (n + 1) = x ^ n * (2 - x) := by
          rw [pow_succ']
          field_simp
        _ = 1 := hxeq
    dsimp [v]
    exact (eq_div_iff_mul_eq hxpow).mpr hmul
  have hx_inv : 1 / x = (v + 1) / 2 := by linarith
  have harg1 : 1 / x ^ (2 * n + 2) = v ^ 2 := by
    dsimp [v]
    rw [show 2 * n + 2 = (n + 1) * 2 by omega, pow_mul]
    ring
  have harg2 : 1 / x ^ (n + 1) = v := rfl
  have harg3 : 1 / x ^ n = 2 * v / (v + 1) := by
    have hv1_pos : v + 1 ≠ 0 := by linarith
    calc
      1 / x ^ n = (1 / x ^ (n + 1)) * x := by
        rw [pow_succ']
        field_simp
      _ = v / (1 / x) := by dsimp [v]; field_simp
      _ = v / ((v + 1) / 2) := by rw [hx_inv]
      _ = 2 * v / (v + 1) := by field_simp
  have harg4 : 1 / x ^ (n - 1) = 4 * v / (v + 1) ^ 2 := by
    have hn_eq : n + 1 = (n - 1) + 2 := by omega
    have hv1_pos : v + 1 ≠ 0 := by linarith
    calc
      1 / x ^ (n - 1) = (1 / x ^ (n + 1)) * x ^ 2 := by
        rw [hn_eq, pow_add]
        field_simp
      _ = v / (1 / x) ^ 2 := by dsimp [v]; field_simp
      _ = v / ((v + 1) / 2) ^ 2 := by rw [hx_inv]
      _ = 4 * v / (v + 1) ^ 2 := by field_simp; ring
  rw [harg1, harg2, harg3, harg4]
  exact F_eq_zero hv0 hv1
