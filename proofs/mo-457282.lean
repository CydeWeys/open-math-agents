import OMAStatements.S_mo_457282

namespace OMA.S_mo_457282_Proof

open OMA.S_mo_457282 MeasureTheory Set

section BumpFunction

/-- `C^1` polynomial bump supported on `[1, 2]`. -/
noncomputable def b (t : ℝ) : ℝ :=
  if 1 ≤ t ∧ t ≤ 2 then ((t - 1) * (2 - t)) ^ 2 else 0

/-- Derivative of `b`. -/
noncomputable def b' (t : ℝ) : ℝ :=
  if 1 ≤ t ∧ t ≤ 2 then 2 * ((t - 1) * (2 - t)) * (3 - 2 * t) else 0

lemma b_eq_zero_of_not_mem {t : ℝ} (ht : ¬ (1 ≤ t ∧ t ≤ 2)) : b t = 0 := by
  simp [b, ht]

lemma b'_eq_zero_of_not_mem {t : ℝ} (ht : ¬ (1 ≤ t ∧ t ≤ 2)) : b' t = 0 := by
  simp [b', ht]

lemma b_pos_of_mem {t : ℝ} (ht1 : 1 < t) (ht2 : t < 2) : 0 < b t := by
  simp only [b, ht1.le, ht2.le, and_self, ↓reduceIte]
  exact sq_pos_of_pos (mul_pos (sub_pos.mpr ht1) (sub_pos.mpr ht2))

lemma hasDerivAt_b (t : ℝ) : HasDerivAt b (b' t) t := by
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have hb' : b' t = 0 := b'_eq_zero_of_not_mem (fun ⟨h1, _⟩ => by linarith)
    rw [hb']
    refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const t 0) ?_
    filter_upwards [eventually_lt_nhds ht1] with s hs
    exact b_eq_zero_of_not_mem (fun ⟨h1, _⟩ => by linarith)
  · have hb' : b' 1 = 0 := by simp [b']
    rw [hb', hasDerivAt_iff_isLittleO_nhds_zero]
    have hb1 : b 1 = 0 := by simp [b]
    rw [hb1]
    have hO : (fun h : ℝ => b (1 + h) - 0 - h • (0 : ℝ)) =O[nhds 0] (fun h : ℝ => h ^ 2) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      simp only [smul_zero, sub_zero, Real.norm_eq_abs, one_mul, abs_sq]
      unfold b
      split_ifs with hmem
      · have h2 : (2 - (1 + h)) ^ 2 ≤ 1 := by
          have : 0 ≤ 2 - (1 + h) := by linarith
          have : 2 - (1 + h) ≤ 1 := by linarith
          nlinarith
        have h_abs : |((1 + h - 1) * (2 - (1 + h))) ^ 2| = h ^ 2 * (2 - (1 + h)) ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg _)]
          ring
        rw [h_abs]
        nlinarith [sq_nonneg h]
      · simp [sq_nonneg h]
    exact hO.trans_isLittleO (by simpa using (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)))
  · rcases lt_trichotomy t 2 with ht2 | rfl | ht2
    · have hb' : b' t = 2 * ((t - 1) * (2 - t)) * (3 - 2 * t) := by
        simp [b', ht1.le, ht2.le]
      rw [hb']
      have h_poly : HasDerivAt (fun s : ℝ => ((s - 1) * (2 - s)) ^ 2)
          (2 * ((t - 1) * (2 - t)) * (3 - 2 * t)) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s - 1) * (2 - s)) (3 - 2 * t) t := by
          refine (((hasDerivAt_id t).sub_const 1).mul
            ((hasDerivAt_const t 2).sub (hasDerivAt_id t))).congr_deriv ?_
          dsimp
          ring
        refine (h1.pow 2).congr_deriv ?_
        norm_num
      refine h_poly.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht1, eventually_lt_nhds ht2] with s hs1 hs2
      simp [b, hs1.le, hs2.le]
    · have hb' : b' 2 = 0 := by simp [b']
      rw [hb', hasDerivAt_iff_isLittleO_nhds_zero]
      have hb2 : b 2 = 0 := by simp [b]
      rw [hb2]
      have hO : (fun h : ℝ => b (2 + h) - 0 - h • (0 : ℝ)) =O[nhds 0] (fun h : ℝ => h ^ 2) := by
        refine Asymptotics.IsBigO.of_bound 1 ?_
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with h hh
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
        simp only [smul_zero, sub_zero, Real.norm_eq_abs, one_mul, abs_sq]
        unfold b
        split_ifs with hmem
        · have h1 : (2 + h - 1) ^ 2 ≤ 1 := by
            have : 0 ≤ 2 + h - 1 := by linarith
            have : 2 + h - 1 ≤ 1 := by linarith
            nlinarith
          have h_abs : |((2 + h - 1) * (2 - (2 + h))) ^ 2| = (2 + h - 1) ^ 2 * h ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg _)]
            ring
          rw [h_abs]
          nlinarith [sq_nonneg h]
        · simp [sq_nonneg h]
      exact hO.trans_isLittleO (by simpa using (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)))
    · have hb' : b' t = 0 := b'_eq_zero_of_not_mem (fun ⟨_, h2⟩ => by linarith)
      rw [hb']
      refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const t 0) ?_
      filter_upwards [eventually_gt_nhds ht2] with s hs
      exact b_eq_zero_of_not_mem (fun ⟨_, h2⟩ => by linarith)

lemma continuous_b : Continuous b :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_b t).continuousAt

lemma continuous_b' : Continuous b' := by
  have heq : b' = fun t : ℝ =>
      if t ≤ 1 then 0 else if t ≤ 2 then 2 * ((t - 1) * (2 - t)) * (3 - 2 * t) else 0 := by
    ext t
    by_cases h1 : t ≤ 1 <;> by_cases h2 : t ≤ 2
    · rcases eq_or_lt_of_le h1 with rfl | hlt
      · simp [b']
      · simp [b', h1, show ¬ (1 ≤ t ∧ t ≤ 2) from fun ⟨ha, _⟩ => by linarith]
    · simp [b', h1, show ¬ (1 ≤ t ∧ t ≤ 2) from fun ⟨_, hb⟩ => h2 hb]
    · have h1' : 1 ≤ t := le_of_not_ge h1
      simp [b', h1, h1', h2]
    · rw [b'_eq_zero_of_not_mem (fun ⟨_, hb⟩ => h2 hb), if_neg h1, if_neg h2]
  rw [heq]
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    norm_num
  · intro t ht
    have ht_lt : t ≤ 2 := by linarith
    simp [ht_lt, show 2 * ((t - 1) * (2 - t)) * (3 - 2 * t) = 0 by rw [ht]; norm_num]

noncomputable def bump (a r x : ℝ) : ℝ := b (1 + (x - a) / r)

noncomputable def bump' (a r x : ℝ) : ℝ := r⁻¹ * b' (1 + (x - a) / r)

lemma continuous_bump (a r : ℝ) : Continuous (bump a r) :=
  continuous_b.comp (by fun_prop)

lemma continuous_bump' (a r : ℝ) : Continuous (bump' a r) :=
  continuous_const.mul (continuous_b'.comp (by fun_prop))

lemma hasDerivAt_bump (a r x : ℝ) : HasDerivAt (bump a r) (bump' a r x) x := by
  have h1 : HasDerivAt (fun s => 1 + (s - a) / r) r⁻¹ x := by
    refine ((hasDerivAt_const x 1).add
      (((hasDerivAt_id x).sub_const a).div_const r)).congr_deriv ?_
    simp [one_div]
  exact ((hasDerivAt_b (1 + (x - a) / r)).comp x h1).congr_deriv (by unfold bump'; ring)

lemma bump_eq_zero_of_not_mem {a r x : ℝ} (hr : 0 < r) (hx : ¬ (a ≤ x ∧ x ≤ a + r)) :
    bump a r x = 0 := by
  apply b_eq_zero_of_not_mem
  intro ⟨h1, h2⟩
  apply hx
  constructor
  · have : 0 ≤ (x - a) / r := by linarith
    have : 0 ≤ x - a := (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
    linarith
  · have : (x - a) / r ≤ 1 := by linarith
    have : x - a ≤ r := (div_le_one hr).mp this
    linarith

lemma bump'_eq_zero_of_not_mem {a r x : ℝ} (hr : 0 < r) (hx : ¬ (a ≤ x ∧ x ≤ a + r)) :
    bump' a r x = 0 := by
  unfold bump'
  rw [b'_eq_zero_of_not_mem]
  · simp
  · intro ⟨h1, h2⟩
    apply hx
    constructor
    · have : 0 ≤ (x - a) / r := by linarith
      have : 0 ≤ x - a := (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
      linarith
    · have : (x - a) / r ≤ 1 := by linarith
      have : x - a ≤ r := (div_le_one hr).mp this
      linarith

lemma bump_pos_of_mem {a r x : ℝ} (hr : 0 < r) (hx1 : a < x) (hx2 : x < a + r) :
    0 < bump a r x := by
  apply b_pos_of_mem
  · have : 0 < (x - a) / r := div_pos (sub_pos.mpr hx1) hr
    linarith
  · have : (x - a) / r < 1 := (div_lt_one hr).mpr (by linarith)
    linarith

end BumpFunction

section CounterexampleFamily

noncomputable def ρ (k : ℕ) : ℝ := (3 : ℝ) ^ (-(k + 2 : ℤ))

lemma ρ_pos (k : ℕ) : 0 < ρ k := by
  unfold ρ
  positivity

lemma ρ_le_one_ninth (k : ℕ) : ρ k ≤ 1 / 9 := by
  calc ρ k = (3 : ℝ) ^ (-(k + 2 : ℤ)) := rfl
    _ ≤ (3 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = 1 / 9 := by norm_num

lemma three_mul_ρ_succ_le (k : ℕ) : 3 * ρ (k + 1) = ρ k := by
  unfold ρ
  have h_exp : (-(↑(k + 1) + 2 : ℤ)) = (-(k + 2 : ℤ)) - 1 := by omega
  rw [h_exp, zpow_sub₀ (by norm_num), zpow_one]
  ring

lemma two_mul_ρ_lt_of_lt {j k : ℕ} (hjk : j < k) : 2 * ρ k < ρ j := by
  have hk_le : k ≥ j + 1 := hjk
  have h_pow : (-(k + 2 : ℤ)) ≤ -(↑(j + 1) + 2 : ℤ) := by omega
  have h_le : ρ k ≤ ρ (j + 1) := by
    unfold ρ
    exact zpow_le_zpow_right₀ (by norm_num) h_pow
  have h3 := three_mul_ρ_succ_le j
  have hpos := ρ_pos (j + 1)
  linarith

noncomputable def hFun (k : ℕ) : ℝ → ℝ := bump (ρ k) (ρ k)
noncomputable def hFun' (k : ℕ) : ℝ → ℝ := bump' (ρ k) (ρ k)
noncomputable def gFun (k : ℕ) : ℝ → ℝ := bump (1 / 2 + ρ k) (ρ k)
noncomputable def gFun' (k : ℕ) : ℝ → ℝ := bump' (1 / 2 + ρ k) (ρ k)

lemma hFun_eq_b (k : ℕ) (x : ℝ) : hFun k x = b ((ρ k)⁻¹ * x) := by
  unfold hFun bump
  congr 1
  have hr := (ρ_pos k).ne'
  field_simp [hr]
  ring

lemma hFun'_eq_b' (k : ℕ) (x : ℝ) : hFun' k x = (ρ k)⁻¹ * b' ((ρ k)⁻¹ * x) := by
  unfold hFun' bump'
  congr 2
  have hr := (ρ_pos k).ne'
  field_simp [hr]
  ring

lemma hFun_support (k : ℕ) {x : ℝ} (hx : ¬ (ρ k ≤ x ∧ x ≤ 2 * ρ k)) :
    hFun k x = 0 :=
  bump_eq_zero_of_not_mem (ρ_pos k) (by simpa [two_mul] using hx)

lemma hFun'_support (k : ℕ) {x : ℝ} (hx : ¬ (ρ k ≤ x ∧ x ≤ 2 * ρ k)) :
    hFun' k x = 0 :=
  bump'_eq_zero_of_not_mem (ρ_pos k) (by simpa [two_mul] using hx)

lemma gFun_support (k : ℕ) {x : ℝ} (hx : ¬ (1 / 2 + ρ k ≤ x ∧ x ≤ 1 / 2 + 2 * ρ k)) :
    gFun k x = 0 :=
  bump_eq_zero_of_not_mem (ρ_pos k) (by
    convert hx using 1
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)

lemma gFun'_support (k : ℕ) {x : ℝ} (hx : ¬ (1 / 2 + ρ k ≤ x ∧ x ≤ 1 / 2 + 2 * ρ k)) :
    gFun' k x = 0 :=
  bump'_eq_zero_of_not_mem (ρ_pos k) (by
    convert hx using 1
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)

noncomputable def A_const : ℝ := ∫ t in (1 : ℝ)..2, t ^ 2 * (b' t) ^ 2
noncomputable def B_const : ℝ := ∫ t in (1 : ℝ)..2, (b t) ^ 2

lemma B_const_pos : 0 < B_const := by
  unfold B_const
  exact intervalIntegral.integral_pos (by norm_num : (1 : ℝ) < 2)
    (continuous_b.pow 2).continuousOn (fun t _ => sq_nonneg _)
    ⟨3 / 2, ⟨by norm_num, by norm_num⟩, sq_pos_of_pos (b_pos_of_mem (by norm_num) (by norm_num))⟩

lemma A_const_nonneg : 0 ≤ A_const := by
  unfold A_const
  refine intervalIntegral.integral_nonneg (by norm_num) fun t _ => ?_
  positivity

noncomputable def C_const : ℝ := A_const / B_const + 1

lemma C_const_pos : 0 < C_const := by
  unfold C_const
  have h1 := A_const_nonneg
  have h2 := B_const_pos
  positivity

lemma integral_Ioo_eq_intervalIntegral (F : ℝ → ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, F x = ∫ x in (0 : ℝ)..1, F x := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le (zero_le_one)]

lemma intervalIntegral_scale_eq {G : ℝ → ℝ} (hG : Continuous G)
    (hG_supp : ∀ t, ¬ (1 ≤ t ∧ t ≤ 2) → G t = 0) (k : ℕ) :
    ∫ x in (0 : ℝ)..1, G ((ρ k)⁻¹ * x) = ρ k * ∫ t in (1 : ℝ)..2, G t := by
  set r := ρ k
  have hr : 0 < r := ρ_pos k
  have hr_le : r ≤ 1 / 9 := ρ_le_one_ninth k
  have h0_le : (0 : ℝ) ≤ r := hr.le
  have h1_le : r ≤ 2 * r := by linarith
  have h2_le : 2 * r ≤ 1 := by linarith
  have h_int : IntervalIntegrable (fun x => G (r⁻¹ * x)) volume 0 1 :=
    (hG.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have h_int_r1 : IntervalIntegrable (fun x => G (r⁻¹ * x)) volume r 1 :=
    h_int.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨h0_le, by linarith⟩)))
  have h_split1 : ∫ x in (0 : ℝ)..1, G (r⁻¹ * x) =
      (∫ x in (0 : ℝ)..r, G (r⁻¹ * x)) + ∫ x in r..1, G (r⁻¹ * x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h_int.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨h0_le, by linarith⟩))))
      h_int_r1).symm
  have h_split2 : ∫ x in r..1, G (r⁻¹ * x) =
      (∫ x in r..(2 * r), G (r⁻¹ * x)) + ∫ x in (2 * r)..1, G (r⁻¹ * x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h_int_r1.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨h1_le, h2_le⟩))))
      (h_int_r1.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨h1_le, h2_le⟩))))).symm
  have h_zero1 : ∫ x in (0 : ℝ)..r, G (r⁻¹ * x) = 0 := by
    rw [intervalIntegral.integral_of_le h0_le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    apply hG_supp
    intro ⟨h1, _⟩
    have : r ≤ x := by
      have := (le_inv_mul_iff₀ hr).mp h1
      linarith
    linarith [hx.2]
  have h_zero2 : ∫ x in (2 * r)..1, G (r⁻¹ * x) = 0 := by
    rw [intervalIntegral.integral_of_le h2_le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    apply hG_supp
    intro ⟨_, h2⟩
    have : x ≤ 2 * r := by
      have := (inv_mul_le_iff₀ hr).mp h2
      linarith
    linarith [hx.1]
  rw [h_split1, h_split2, h_zero1, h_zero2, zero_add, add_zero]
  rw [intervalIntegral.integral_comp_mul_left G (inv_ne_zero hr.ne')]
  have h_eq1 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  have h_eq2 : r⁻¹ * (2 * r) = 2 := by field_simp [hr.ne']
  rw [h_eq1, h_eq2, inv_inv, smul_eq_mul]

lemma hFun_sq_integral (k : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, (hFun k x) ^ 2 = ρ k * B_const := by
  rw [integral_Ioo_eq_intervalIntegral]
  have heq : (fun x => (hFun k x) ^ 2) = fun x => (b ((ρ k)⁻¹ * x)) ^ 2 := by
    ext x; rw [hFun_eq_b]
  rw [heq]
  exact intervalIntegral_scale_eq (continuous_b.pow 2)
    (fun t ht => by simp [b_eq_zero_of_not_mem ht]) k

lemma hFun'_sq_integral (k : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * (hFun' k x) ^ 2 = ρ k * A_const := by
  rw [integral_Ioo_eq_intervalIntegral]
  have heq : (fun x => x ^ 2 * (hFun' k x) ^ 2) =
      fun x => ((ρ k)⁻¹ * x) ^ 2 * (b' ((ρ k)⁻¹ * x)) ^ 2 := by
    ext x
    rw [hFun'_eq_b']
    ring
  rw [heq]
  exact intervalIntegral_scale_eq ((continuous_id.pow 2).mul (continuous_b'.pow 2))
    (fun t ht => by simp [b'_eq_zero_of_not_mem ht]) k

noncomputable def G_int (k : ℕ) : ℝ := ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * (gFun' k x) ^ 2

noncomputable def M_scale (k : ℕ) : ℝ := Real.sqrt (G_int k / (ρ k * B_const)) + 1

noncomputable def uFun (k : ℕ) (x : ℝ) : ℝ := gFun k x + M_scale k * hFun k x

noncomputable def uFun' (k : ℕ) (x : ℝ) : ℝ := gFun' k x + M_scale k * hFun' k x

lemma continuous_uFun (k : ℕ) : Continuous (uFun k) :=
  (continuous_bump _ _).add (continuous_const.mul (continuous_bump _ _))

lemma continuous_uFun' (k : ℕ) : Continuous (uFun' k) :=
  (continuous_bump' _ _).add (continuous_const.mul (continuous_bump' _ _))

lemma hasDerivAt_uFun (k : ℕ) (x : ℝ) : HasDerivAt (uFun k) (uFun' k x) x :=
  (hasDerivAt_bump _ _ x).add ((hasDerivAt_bump _ _ x).const_mul (M_scale k))

lemma uFun_support_subset (k : ℕ) {x : ℝ}
    (hx : ¬ ((ρ k ≤ x ∧ x ≤ 2 * ρ k) ∨ (1 / 2 + ρ k ≤ x ∧ x ≤ 1 / 2 + 2 * ρ k))) :
    uFun k x = 0 ∧ uFun' k x = 0 := by
  rw [not_or] at hx
  rw [uFun, uFun', hFun_support k hx.1, gFun_support k hx.2,
    hFun'_support k hx.1, gFun'_support k hx.2]
  simp

lemma uFun_disjoint {j k : ℕ} (hjk : j ≠ k) (x : ℝ) :
    uFun j x * uFun k x = 0 ∧ uFun' j x * uFun' k x = 0 := by
  wlog hlt : j < k
  · have hkj : k < j := lt_of_le_of_ne (le_of_not_gt hlt) hjk.symm
    simpa [mul_comm] using this hjk.symm x hkj
  have h2k : 2 * ρ k < ρ j := two_mul_ρ_lt_of_lt hlt
  have h2j : 2 * ρ j ≤ 2 / 9 := by linarith [ρ_le_one_ninth j]
  by_cases hj : (ρ j ≤ x ∧ x ≤ 2 * ρ j) ∨ (1 / 2 + ρ j ≤ x ∧ x ≤ 1 / 2 + 2 * ρ j)
  · have hk : ¬ ((ρ k ≤ x ∧ x ≤ 2 * ρ k) ∨ (1 / 2 + ρ k ≤ x ∧ x ≤ 1 / 2 + 2 * ρ k)) := by
      rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
      · rintro (⟨_, hk2⟩ | ⟨hk1, _⟩) <;> linarith [ρ_pos k]
      · rintro (⟨_, hk2⟩ | ⟨_, hk2⟩) <;> linarith [ρ_pos k]
    obtain ⟨hk1, hk2⟩ := uFun_support_subset k hk
    simp [hk1, hk2]
  · obtain ⟨hj1, hj2⟩ := uFun_support_subset j hj
    simp [hj1, hj2]

lemma uFun_ineq (k : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * (uFun' k x) ^ 2 ≤
      C_const * ∫ x in Ioo (0 : ℝ) 1, (uFun k x) ^ 2 := by
  have h_disj : ∀ x : ℝ, gFun k x * hFun k x = 0 ∧ gFun' k x * hFun' k x = 0 := by
    intro x
    have h2 : 2 * ρ k ≤ 2 / 9 := by linarith [ρ_le_one_ninth k]
    by_cases hx : ρ k ≤ x ∧ x ≤ 2 * ρ k
    · have hg : ¬ (1 / 2 + ρ k ≤ x ∧ x ≤ 1 / 2 + 2 * ρ k) := by
        intro ⟨h1, _⟩; linarith [ρ_pos k]
      simp [gFun_support k hg, gFun'_support k hg]
    · simp [hFun_support k hx, hFun'_support k hx]
  have h_int_u : (fun x => (uFun k x) ^ 2) =
      fun x => (gFun k x) ^ 2 + (M_scale k) ^ 2 * (hFun k x) ^ 2 := by
    ext x
    have hgh := (h_disj x).1
    unfold uFun
    linear_combination 2 * M_scale k * hgh
  have h_int_u' : (fun x => x ^ 2 * (uFun' k x) ^ 2) =
      fun x => x ^ 2 * (gFun' k x) ^ 2 + (M_scale k) ^ 2 * (x ^ 2 * (hFun' k x) ^ 2) := by
    ext x
    have hgh := (h_disj x).2
    unfold uFun'
    linear_combination 2 * x ^ 2 * M_scale k * hgh
  have hg_int : IntegrableOn (fun x => (gFun k x) ^ 2) (Ioo 0 1) :=
    ((continuous_bump _ _).pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hh_int : IntegrableOn (fun x => (M_scale k) ^ 2 * (hFun k x) ^ 2) (Ioo 0 1) :=
    (continuous_const.mul ((continuous_bump _ _).pow 2)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hg'_int : IntegrableOn (fun x => x ^ 2 * (gFun' k x) ^ 2) (Ioo 0 1) :=
    ((continuous_id.pow 2).mul ((continuous_bump' _ _).pow 2)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hh'_int : IntegrableOn (fun x => (M_scale k) ^ 2 * (x ^ 2 * (hFun' k x) ^ 2)) (Ioo 0 1) :=
    (continuous_const.mul ((continuous_id.pow 2).mul ((continuous_bump' _ _).pow 2))).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  rw [h_int_u, h_int_u', integral_add hg'_int hh'_int, integral_add hg_int hh_int]
  rw [integral_const_mul, integral_const_mul, hFun'_sq_integral, hFun_sq_integral]
  have hG_ge : 0 ≤ G_int k := by
    unfold G_int
    refine setIntegral_nonneg measurableSet_Ioo fun x _ => by positivity
  have hρB_pos : 0 < ρ k * B_const := mul_pos (ρ_pos k) B_const_pos
  have hM_sq : G_int k / (ρ k * B_const) ≤ (M_scale k) ^ 2 := by
    unfold M_scale
    have hsqrt := Real.sq_sqrt (div_nonneg hG_ge hρB_pos.le)
    have hnonneg : 0 ≤ Real.sqrt (G_int k / (ρ k * B_const)) := Real.sqrt_nonneg _
    nlinarith
  have hM_mul : G_int k ≤ (M_scale k) ^ 2 * (ρ k * B_const) :=
    (div_le_iff₀ hρB_pos).mp hM_sq
  have hg_sq_nonneg : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, (gFun k x) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun x _ => sq_nonneg _
  have hC_eq : C_const * (ρ k * B_const) = ρ k * A_const + ρ k * B_const := by
    unfold C_const
    field_simp [B_const_pos.ne']
  have h_rhs : C_const * ((∫ x in Ioo (0 : ℝ) 1, (gFun k x) ^ 2) + (M_scale k) ^ 2 * (ρ k * B_const)) ≥
      (M_scale k) ^ 2 * (ρ k * A_const) + (M_scale k) ^ 2 * (ρ k * B_const) := by
    have h1 : C_const * (M_scale k) ^ 2 * (ρ k * B_const) =
        (M_scale k) ^ 2 * (ρ k * A_const) + (M_scale k) ^ 2 * (ρ k * B_const) := by
      calc C_const * (M_scale k) ^ 2 * (ρ k * B_const)
          = (M_scale k) ^ 2 * (C_const * (ρ k * B_const)) := by ring
        _ = (M_scale k) ^ 2 * (ρ k * A_const + ρ k * B_const) := by rw [hC_eq]
        _ = (M_scale k) ^ 2 * (ρ k * A_const) + (M_scale k) ^ 2 * (ρ k * B_const) := by ring
    nlinarith [C_const_pos]
  change G_int k + (M_scale k) ^ 2 * (ρ k * A_const) ≤ _
  linarith

end CounterexampleFamily

section LinearCombinationsAndDisproof

lemma isWeakDeriv_of_hasDerivAt {u v : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v) :
    IsWeakDeriv u v := by
  intro φ hφ hφ_supp hφ_tsupp
  have hφ0 : φ 0 = 0 := by
    by_contra h
    have hmem : (0 : ℝ) ∈ tsupport φ := subset_tsupport φ h
    have h0 := hφ_tsupp hmem
    linarith [h0.1]
  have hφ1 : φ 1 = 0 := by
    by_contra h
    have hmem : (1 : ℝ) ∈ tsupport φ := subset_tsupport φ h
    have h1 := hφ_tsupp hmem
    linarith [h1.2]
  rw [integral_Ioo_eq_intervalIntegral, integral_Ioo_eq_intervalIntegral]
  have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := u) (v := φ) (u' := v) (v' := deriv φ) (a := (0 : ℝ)) (b := 1)
    (fun x _ => hu x)
    (fun x _ => (hφ.differentiable (by simp)).differentiableAt.hasDerivAt)
    (hv.intervalIntegrable 0 1)
    ((hφ.continuous_deriv (by simp)).intervalIntegrable 0 1)
  rw [hφ0, hφ1, mul_zero, mul_zero, sub_zero] at h_ibp
  linarith

lemma sq_sum_of_pairwise_mul_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h_disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have h_cross : f a * ∑ i ∈ s, f i = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi => h_disj a (Finset.mem_insert_self _ _) i
        (Finset.mem_insert_of_mem hi) (fun heq => ha (heq ▸ hi))
    rw [mul_assoc, h_cross, mul_zero, add_zero]
    congr 1
    exact ih fun i hi j hj hij =>
      h_disj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij

theorem disproof :
    ¬ (∀ C : ℝ, 0 < C → ∀ W : Submodule ℝ (ℝ → ℝ),
      (∀ u ∈ W, ∃ v, InH u v ∧
        ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * v x ^ 2 ≤ C * ∫ x in Ioo (0 : ℝ) 1, u x ^ 2) →
      ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ N : ℕ, ∀ f : Fin (N + 1) → ℝ → ℝ, (∀ i, f i ∈ W) →
        ∃ c : Fin (N + 1) → ℝ, c ≠ 0 ∧
          ∀ᵐ x ∂(volume.restrict (Ioo δ 1)), ∑ i, c i * f i x = 0) := by
  intro hmain
  let W : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range uFun)
  have hW_bound : ∀ u ∈ W, ∃ v, InH u v ∧
      ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * v x ^ 2 ≤
        C_const * ∫ x in Ioo (0 : ℝ) 1, u x ^ 2 := by
    intro u hu
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu
    obtain ⟨c, rfl⟩ := hu
    let s := c.support
    have hsum_u : (c.sum fun k a => a • uFun k) = fun x => ∑ k ∈ s, c k * uFun k x := by
      ext x
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, s]
    let v : ℝ → ℝ := fun x => ∑ k ∈ s, c k * uFun' k x
    have hv_cont : Continuous v :=
      continuous_finsetSum s fun k _ => continuous_const.mul (continuous_uFun' k)
    have hu_cont : Continuous (c.sum fun k a => a • uFun k) := by
      rw [hsum_u]
      exact continuous_finsetSum s fun k _ => continuous_const.mul (continuous_uFun k)
    have hderiv : ∀ x, HasDerivAt (c.sum fun k a => a • uFun k) (v x) x := by
      intro x
      have hsum_fn : (c.sum fun k a => a • uFun k) = ∑ k ∈ s, (fun y => c k * uFun k y) := by
        ext y
        simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, s]
      rw [hsum_fn]
      exact HasDerivAt.sum fun k _ => (hasDerivAt_uFun k x).const_mul (c k)
    refine ⟨v, ⟨hu_cont.locallyIntegrable.locallyIntegrableOn _,
      hv_cont.locallyIntegrable.locallyIntegrableOn _,
      isWeakDeriv_of_hasDerivAt hderiv hv_cont,
      ((continuous_id.pow 2).mul (hv_cont.pow 2)).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self,
      (hu_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self⟩, ?_⟩
    have hsq_u : (fun x => (c.sum fun k a => a • uFun k) x ^ 2) =
        fun x => ∑ k ∈ s, (c k) ^ 2 * (uFun k x) ^ 2 := by
      ext x
      rw [hsum_u]
      rw [sq_sum_of_pairwise_mul_zero s (fun k => c k * uFun k x)]
      · refine Finset.sum_congr rfl fun k _ => by ring
      · intro j _ k _ hjk
        have hdisj := (uFun_disjoint hjk x).1
        linear_combination c j * c k * hdisj
    have hsq_v : (fun x => x ^ 2 * v x ^ 2) =
        fun x => ∑ k ∈ s, (c k) ^ 2 * (x ^ 2 * (uFun' k x) ^ 2) := by
      ext x
      dsimp [v]
      rw [sq_sum_of_pairwise_mul_zero s (fun k => c k * uFun' k x)]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      · intro j _ k _ hjk
        have hdisj := (uFun_disjoint hjk x).2
        linear_combination c j * c k * hdisj
    rw [hsq_u, hsq_v]
    have h_int_sum_v : ∫ x in Ioo (0 : ℝ) 1, ∑ k ∈ s, (c k) ^ 2 * (x ^ 2 * (uFun' k x) ^ 2) =
        ∑ k ∈ s, ∫ x in Ioo (0 : ℝ) 1, (c k) ^ 2 * (x ^ 2 * (uFun' k x) ^ 2) :=
      integral_finsetSum s (fun k _ =>
        (continuous_const.mul ((continuous_id.pow 2).mul ((continuous_uFun' k).pow 2))).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self)
    have h_int_sum_u : ∫ x in Ioo (0 : ℝ) 1, ∑ k ∈ s, (c k) ^ 2 * (uFun k x) ^ 2 =
        ∑ k ∈ s, ∫ x in Ioo (0 : ℝ) 1, (c k) ^ 2 * (uFun k x) ^ 2 :=
      integral_finsetSum s (fun k _ =>
        (continuous_const.mul ((continuous_uFun k).pow 2)).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self)
    rw [h_int_sum_v, h_int_sum_u, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [integral_const_mul, integral_const_mul]
    have h_ineq_k := uFun_ineq k
    have hc_sq : 0 ≤ (c k) ^ 2 := sq_nonneg _
    nlinarith
  have h_res := hmain C_const C_const_pos W hW_bound (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := h_res
  let f : Fin (N + 1) → ℝ → ℝ := fun i => uFun i.val
  have hf_mem : ∀ i, f i ∈ W := fun i =>
    Submodule.subset_span (Set.mem_range_self i.val)
  obtain ⟨c, hc_ne, hc_ae⟩ := hN f hf_mem
  have hc_exists : ∃ i₀ : Fin (N + 1), c i₀ ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hc_ne
    ext i
    exact h_all i
  obtain ⟨i₀, hci₀⟩ := hc_exists
  let a := (1 / 2 : ℝ) + ρ i₀.val
  let b_end := (1 / 2 : ℝ) + 2 * ρ i₀.val
  have hρ_pos := ρ_pos i₀.val
  have hρ_le := ρ_le_one_ninth i₀.val
  have hab : a < b_end := by dsimp [a, b_end]; linarith
  have h_sub : Ioo a b_end ⊆ Ioo (1 / 2 : ℝ) 1 := by
    intro x hx
    dsimp [a, b_end] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h_ae_sub : ∀ᵐ x ∂(volume.restrict (Ioo a b_end)), ∑ i, c i * f i x = 0 :=
    MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono h_sub le_rfl) hc_ae
  have h_pos_meas : (volume.restrict (Ioo a b_end)) Set.univ ≠ 0 := by
    rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have h_neBot : (ae (volume.restrict (Ioo a b_end))).NeBot :=
    MeasureTheory.ae_neBot.mpr (fun h => h_pos_meas (by simp [h]))
  have h_all_eq : ∀ᵐ x ∂(volume.restrict (Ioo a b_end)), x ∈ Ioo a b_end ∧ ∑ i, c i * f i x = 0 :=
    (ae_restrict_mem measurableSet_Ioo).and h_ae_sub
  obtain ⟨x, hx_mem, hx_sum⟩ := h_all_eq.exists
  dsimp [a, b_end] at hx_mem
  have hfi_zero : ∀ i : Fin (N + 1), i ≠ i₀ → f i x = 0 := by
    intro i hi
    have hval : i.val ≠ i₀.val := Fin.val_ne_of_ne hi
    have hh : hFun i.val x = 0 := by
      apply hFun_support
      intro ⟨_, h2⟩
      have := ρ_le_one_ninth i.val
      linarith [hx_mem.1, ρ_pos i₀.val]
    have hg : gFun i.val x = 0 := by
      apply gFun_support
      intro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · have := two_mul_ρ_lt_of_lt hlt
        linarith [hx_mem.2]
      · have := two_mul_ρ_lt_of_lt hgt
        linarith [hx_mem.1]
    simp [f, uFun, hh, hg]
  have hfi₀_pos : 0 < f i₀ x := by
    have hh : hFun i₀.val x = 0 := by
      apply hFun_support
      intro ⟨_, h2⟩
      linarith [hx_mem.1]
    have hg : 0 < gFun i₀.val x := by
      apply bump_pos_of_mem hρ_pos hx_mem.1
      linarith [hx_mem.2]
    simpa [f, uFun, hh] using hg
  have h_sum_eq : ∑ i : Fin (N + 1), c i * f i x = c i₀ * f i₀ x := by
    rw [Finset.sum_eq_single i₀]
    · intro i _ hi
      rw [hfi_zero i hi, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ _))
  rw [h_sum_eq] at hx_sum
  rcases mul_eq_zero.mp hx_sum with hc0 | hf0
  · exact hci₀ hc0
  · exact hfi₀_pos.ne' hf0

end LinearCombinationsAndDisproof

end OMA.S_mo_457282_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457282.main) :=
  OMA.S_mo_457282_Proof.disproof
