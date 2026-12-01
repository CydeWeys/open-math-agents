import OMAStatements.S_mo_231818

open MeasureTheory Filter Set
open scoped Topology Interval

namespace OMA.S_mo_231818

section Helpers

private noncomputable def ψ (y : ℝ) : ℝ :=
  expNegInvGlue (1 / 2 - y) * expNegInvGlue (y + 1 / 2)

private noncomputable def φ (t : ℝ) : ℝ :=
  expNegInvGlue (t - 1 / 4) * expNegInvGlue (3 / 4 - t)

private noncomputable def rho₁ (y t : ℝ) : ℝ :=
  ψ y * deriv φ t - (1 / 2 : ℝ) * deriv (deriv ψ) y * φ t

private lemma ψ_contDiff : ContDiff ℝ (⊤ : ℕ∞) ψ :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const))

private lemma φ_contDiff : ContDiff ℝ (⊤ : ℕ∞) φ :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma ψ1_contDiff : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) :=
  (contDiff_infty_iff_deriv.mp (by simpa using ψ_contDiff)).2

private lemma ψ2_contDiff : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv ψ)) :=
  (contDiff_infty_iff_deriv.mp (by simpa using ψ1_contDiff)).2

private lemma φ1_contDiff : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) :=
  (contDiff_infty_iff_deriv.mp (by simpa using φ_contDiff)).2

private lemma ψ_zero_of_notMem {y : ℝ} (hy : y ∉ Ioo (-1 / 2 : ℝ) (1 / 2)) : ψ y = 0 := by
  simp only [mem_Ioo, not_and, not_lt] at hy
  by_cases h1 : y ≤ -1 / 2
  · simp [ψ]; right; linarith
  · have h2 : 1 / 2 ≤ y := hy (lt_of_not_ge h1)
    simp [ψ]; left; linarith

private lemma φ_zero_of_notMem {t : ℝ} (ht : t ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : φ t = 0 := by
  simp only [mem_Ioo, not_and, not_lt] at ht
  by_cases h1 : t ≤ 1 / 4
  · simp [φ]; left; linarith
  · have h2 : 3 / 4 ≤ t := ht (lt_of_not_ge h1)
    simp [φ]; right; linarith

private lemma ψ_vanish_outer {y : ℝ} (hy : y ∉ Icc (-1 / 2 : ℝ) (1 / 2)) :
    ψ y = 0 ∧ deriv ψ y = 0 ∧ deriv (deriv ψ) y = 0 := by
  have h_open : (Icc (-1 / 2 : ℝ) (1 / 2))ᶜ ∈ 𝓝 y :=
    isClosed_Icc.isOpen_compl.mem_nhds hy
  have h_ev0 : ψ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [h_open] with z hz
    exact ψ_zero_of_notMem fun h => hz ⟨h.1.le, h.2.le⟩
  have h0 : ψ y = 0 := h_ev0.eq_of_nhds
  have h_ev1 : deriv ψ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [Eventually.eventually_nhds h_ev0] with z hz
    rw [EventuallyEq.deriv_eq hz, deriv_const]
  exact ⟨h0, h_ev1.eq_of_nhds, by rw [h_ev1.deriv_eq, deriv_const]⟩

private lemma φ_vanish_outer {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    φ t = 0 ∧ deriv φ t = 0 := by
  have h_open : (Icc (1 / 4 : ℝ) (3 / 4))ᶜ ∈ 𝓝 t := by
    refine isClosed_Icc.isOpen_compl.mem_nhds ?_
    intro hmem
    exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have h_ev0 : φ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [h_open] with s hs
    exact φ_zero_of_notMem fun h => hs ⟨h.1.le, h.2.le⟩
  exact ⟨h_ev0.eq_of_nhds, by rw [h_ev0.deriv_eq, deriv_const]⟩

private lemma admissible_rho₁ : Admissible rho₁ := by
  refine ⟨?_, ?_⟩
  · exact ((ψ_contDiff.comp contDiff_fst).mul (φ1_contDiff.comp contDiff_snd)).sub
      ((contDiff_const.mul (ψ2_contDiff.comp contDiff_fst)).mul (φ_contDiff.comp contDiff_snd))
  · intro y t hne
    by_contra h_not
    rw [not_and_or] at h_not
    rcases h_not with hy | ht
    · obtain ⟨h0, _, h2⟩ := ψ_vanish_outer (y := y) fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
      apply hne
      simp [rho₁, h0, h2]
    · obtain ⟨h0, h1⟩ := φ_vanish_outer ht
      apply hne
      simp [rho₁, h0, h1]

private lemma admissible_zero : Admissible (fun _ _ => 0) :=
  ⟨contDiff_const, fun _ _ h => (h rfl).elim⟩

private lemma rho₁_ne_zero : rho₁ ≠ (fun _ _ => 0) := by
  intro h_eq
  have h_val := congrFun (congrFun h_eq 0) (1 / 2)
  have hφ_symm : (fun t : ℝ => φ (1 - t)) = φ := by
    ext t
    simp only [φ]
    rw [mul_comm]
    congr 2 <;> ring
  have hφ_deriv_half : deriv φ (1 / 2) = 0 := by
    have hd : HasDerivAt (fun t : ℝ => φ (1 - t)) (-deriv φ (1 - 1 / 2)) (1 / 2) := by
      have hd1 : HasDerivAt φ (deriv φ (1 - 1 / 2)) (1 - 1 / 2) :=
        (φ_contDiff.differentiable (by simp) _).hasDerivAt
      have hd2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) (1 / 2) := by
        simpa [sub_eq_add_neg, add_comm] using (hasDerivAt_id (1 / 2 : ℝ)).neg.add_const 1
      exact (hd1.comp (1 / 2 : ℝ) hd2).congr_deriv (by ring)
    rw [hφ_symm] at hd
    have h1 : deriv φ (1 / 2) = -deriv φ (1 - 1 / 2) := hd.deriv
    norm_num at h1
    linarith
  let g_loc : ℝ → ℝ := fun y => Real.exp (-(1 / 2 - y)⁻¹ - (y + 1 / 2)⁻¹)
  let g_loc' : ℝ → ℝ := fun y => (((y + 1 / 2) ^ 2)⁻¹ - ((1 / 2 - y) ^ 2)⁻¹) * g_loc y
  have hψ_ev : ψ =ᶠ[𝓝 (0 : ℝ)] g_loc := by
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1 / 2) (1 / 2))] with y hy
    have h1 : 0 < 1 / 2 - y := by linarith [hy.2]
    have h2 : 0 < y + 1 / 2 := by linarith [hy.1]
    simp only [ψ, g_loc, expNegInvGlue]
    rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2), ← Real.exp_add, ← sub_eq_add_neg]
  have h_loc_deriv : ∀ y ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt g_loc (g_loc' y) y := by
    intro y hy
    have h1 : 1 / 2 - y ≠ 0 := by linarith [hy.2]
    have h2 : y + 1 / 2 ≠ 0 := by linarith [hy.1]
    have hd1 : HasDerivAt (fun z => -(1 / 2 - z)⁻¹) (-((1 / 2 - y) ^ 2)⁻¹) y := by
      have ha : HasDerivAt (fun z => 1 / 2 - z) (-1) y := by
        simpa [sub_eq_add_neg, add_comm] using (hasDerivAt_id y).neg.add_const (1 / 2 : ℝ)
      exact (ha.inv h1).neg.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun z => (z + 1 / 2)⁻¹) (-((y + 1 / 2) ^ 2)⁻¹) y := by
      have ha : HasDerivAt (fun z => z + 1 / 2) 1 y :=
        (hasDerivAt_id y).add_const (1 / 2 : ℝ)
      exact (ha.inv h2).congr_deriv (by ring)
    exact ((hd1.sub hd2).exp).congr_deriv (by simp only [g_loc, g_loc', Pi.sub_apply]; ring)
  have hψ'_ev : deriv ψ =ᶠ[𝓝 (0 : ℝ)] g_loc' := by
    filter_upwards [Eventually.eventually_nhds hψ_ev,
      isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1 / 2) (1 / 2))] with y hy hy_mem
    rw [EventuallyEq.deriv_eq hy]
    exact (h_loc_deriv y hy_mem).deriv
  have h_deriv_g_loc' : HasDerivAt g_loc' (-32 * g_loc 0) 0 := by
    have ha : HasDerivAt (fun y : ℝ => ((y + 1 / 2) ^ 2)⁻¹) (-16) 0 := by
      have h_sq : HasDerivAt (fun y : ℝ => (y + 1 / 2) ^ 2) 1 0 :=
        (((hasDerivAt_id (0 : ℝ)).add_const (1 / 2 : ℝ)).pow 2).congr_deriv (by norm_num)
      exact (h_sq.inv (by norm_num)).congr_deriv (by norm_num)
    have hb : HasDerivAt (fun y : ℝ => ((1 / 2 - y) ^ 2)⁻¹) 16 0 := by
      have h_sq : HasDerivAt (fun y : ℝ => (1 / 2 - y) ^ 2) (-1) 0 := by
        have hs : HasDerivAt (fun y : ℝ => 1 / 2 - y) (-1) 0 := by
          simpa [sub_eq_add_neg, add_comm] using (hasDerivAt_id (0 : ℝ)).neg.add_const (1 / 2 : ℝ)
        exact (hs.pow 2).congr_deriv (by norm_num)
      exact (h_sq.inv (by norm_num)).congr_deriv (by norm_num)
    have hc : HasDerivAt g_loc (g_loc' 0) 0 := h_loc_deriv 0 (by norm_num)
    have h_sub : HasDerivAt (fun y : ℝ => ((y + 1 / 2) ^ 2)⁻¹ - ((1 / 2 - y) ^ 2)⁻¹) (-32) 0 :=
      (ha.sub hb).congr_deriv (by norm_num)
    refine (h_sub.mul hc).congr_deriv ?_
    norm_num
  have hψ''_0 : deriv (deriv ψ) 0 = -32 * g_loc 0 := by
    rw [hψ'_ev.deriv_eq]
    exact h_deriv_g_loc'.deriv
  have hg0_pos : 0 < g_loc 0 := Real.exp_pos _
  have hφ_half_pos : 0 < φ (1 / 2) := by
    dsimp [φ]
    exact mul_pos (expNegInvGlue.pos_of_pos (by norm_num))
      (expNegInvGlue.pos_of_pos (by norm_num))
  simp only [rho₁, hφ_deriv_half, mul_zero, zero_sub, hψ''_0] at h_val
  nlinarith

private noncomputable def gK (T x t y : ℝ) : ℝ := K (T - t) (x - y)

private noncomputable def gtK (T x t y : ℝ) : ℝ :=
  (1 / (2 * (T - t)) - (x - y) ^ 2 / (2 * (T - t) ^ 2)) * gK T x t y

private noncomputable def gyK (T x t y : ℝ) : ℝ :=
  ((x - y) / (T - t)) * gK T x t y

private noncomputable def gyyK (T x t y : ℝ) : ℝ :=
  (-(1 / (T - t)) + (x - y) ^ 2 / (T - t) ^ 2) * gK T x t y

private lemma gK_pde {T x t y : ℝ} (ha : T - t ≠ 0) :
    gtK T x t y + (1 / 2 : ℝ) * gyyK T x t y = 0 := by
  dsimp [gtK, gyyK]
  field_simp [ha]
  ring

private lemma gK_contOn {T : ℝ} (_hT : 1 < T) (x : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => gK T x p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have h_pos_a : ∀ t ∈ Icc (0 : ℝ) 1, 0 < T - t := fun t ht => by linarith [ht.2]
  dsimp [gK, K]
  refine ContinuousOn.div ?_ ?_ ?_
  · refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((continuous_const.sub continuous_snd).pow 2).neg.continuousOn
    · exact (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn
    · rintro ⟨t, y⟩ ⟨ht, _⟩
      exact (mul_pos two_pos (h_pos_a t ht)).ne'
  · exact Real.continuous_sqrt.comp_continuousOn
      (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn
  · rintro ⟨t, y⟩ ⟨ht, _⟩
    exact (Real.sqrt_pos.mpr (mul_pos (by positivity) (h_pos_a t ht))).ne'

private lemma gK_contOn_t {T : ℝ} (hT : 1 < T) (x y : ℝ) :
    ContinuousOn (fun t => gK T x t y) (Icc (0 : ℝ) 1) := by
  have h_pos_a : ∀ t ∈ Icc (0 : ℝ) 1, 0 < T - t := fun t ht => by linarith [ht.2]
  dsimp [gK, K]
  refine ContinuousOn.div ?_ ?_ ?_
  · refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.div continuousOn_const
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn ?_
    intro t ht; exact (mul_pos two_pos (h_pos_a t ht)).ne'
  · exact Real.continuous_sqrt.comp_continuousOn
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
  · intro t ht; exact (Real.sqrt_pos.mpr (mul_pos (by positivity) (h_pos_a t ht))).ne'

private lemma gK_cont_y {T x t : ℝ} (_ha : 0 < T - t) : Continuous (fun y => gK T x t y) := by
  dsimp [gK, K]
  refine Continuous.div_const ?_ _
  refine Real.continuous_exp.comp ?_
  exact (((continuous_const.sub continuous_id).pow 2).neg).div_const _

private lemma gtK_contOn {T : ℝ} (hT : 1 < T) (x : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => gtK T x p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have h_pos_a : ∀ t ∈ Icc (0 : ℝ) 1, 0 < T - t := fun t ht => by linarith [ht.2]
  refine ContinuousOn.mul ?_ (gK_contOn hT x)
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.div continuousOn_const
      (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn ?_
    rintro ⟨t, y⟩ ⟨ht, _⟩; exact (mul_pos two_pos (h_pos_a t ht)).ne'
  · refine ContinuousOn.div ((continuous_const.sub continuous_snd).pow 2).continuousOn
      (continuous_const.mul ((continuous_const.sub continuous_fst).pow 2)).continuousOn ?_
    rintro ⟨t, y⟩ ⟨ht, _⟩; exact (mul_pos two_pos (pow_pos (h_pos_a t ht) 2)).ne'

private lemma gtK_contOn_t {T : ℝ} (hT : 1 < T) (x y : ℝ) :
    ContinuousOn (fun t => gtK T x t y) (Icc (0 : ℝ) 1) := by
  have h_pos_a : ∀ t ∈ Icc (0 : ℝ) 1, 0 < T - t := fun t ht => by linarith [ht.2]
  refine ContinuousOn.mul ?_ (gK_contOn_t hT x y)
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.div continuousOn_const
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn ?_
    intro t ht; exact (mul_pos two_pos (h_pos_a t ht)).ne'
  · refine ContinuousOn.div continuousOn_const
      (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn ?_
    intro t ht; exact (mul_pos two_pos (pow_pos (h_pos_a t ht) 2)).ne'

private lemma gtK_cont_y {T x t : ℝ} (ha : 0 < T - t) : Continuous (fun y => gtK T x t y) := by
  refine Continuous.mul ?_ (gK_cont_y ha)
  exact continuous_const.sub (((continuous_const.sub continuous_id).pow 2).div_const _)

private lemma gyK_cont_y {T x t : ℝ} (ha : 0 < T - t) : Continuous (fun y => gyK T x t y) := by
  refine Continuous.mul ?_ (gK_cont_y ha)
  exact (continuous_const.sub continuous_id).div_const _

private lemma gyyK_contOn {T : ℝ} (hT : 1 < T) (x : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => gyyK T x p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have h_pos_a : ∀ t ∈ Icc (0 : ℝ) 1, 0 < T - t := fun t ht => by linarith [ht.2]
  refine ContinuousOn.mul ?_ (gK_contOn hT x)
  refine ContinuousOn.add ?_ ?_
  · refine (ContinuousOn.div continuousOn_const
      (continuous_const.sub continuous_fst).continuousOn ?_).neg
    rintro ⟨t, y⟩ ⟨ht, _⟩; exact (h_pos_a t ht).ne'
  · refine ContinuousOn.div ((continuous_const.sub continuous_snd).pow 2).continuousOn
      ((continuous_const.sub continuous_fst).pow 2).continuousOn ?_
    rintro ⟨t, y⟩ ⟨ht, _⟩; exact (pow_pos (h_pos_a t ht) 2).ne'

private lemma gyyK_cont_y {T x t : ℝ} (ha : 0 < T - t) : Continuous (fun y => gyyK T x t y) := by
  refine Continuous.mul ?_ (gK_cont_y ha)
  exact continuous_const.add (((continuous_const.sub continuous_id).pow 2).div_const _)

private lemma gtK_hasDerivAt {T : ℝ} (hT : 1 < T) (x t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun s => gK T x s y) (gtK T x t y) t := by
  have ha : 0 < T - t := by linarith [ht.2]
  have h_sub : HasDerivAt (fun s => T - s) (-1) t := by
    simpa [sub_eq_add_neg, add_comm] using (hasDerivAt_id t).neg.add_const T
  have h_den : HasDerivAt (fun s => Real.sqrt (2 * Real.pi * (T - s)))
      ((2 * Real.pi * (-1)) / (2 * Real.sqrt (2 * Real.pi * (T - t)))) t :=
    (h_sub.const_mul (2 * Real.pi)).sqrt (by positivity)
  have h_exp_arg : HasDerivAt (fun s => -((x - y) ^ 2) / (2 * (T - s)))
      (-((x - y) ^ 2) * (-(2 * (-1)) / (2 * (T - t)) ^ 2)) t := by
    have h2 : HasDerivAt (fun s => (2 * (T - s))⁻¹) (-(2 * (-1)) / (2 * (T - t)) ^ 2) t :=
      (h_sub.const_mul 2).inv (by positivity)
    simpa only [div_eq_mul_inv] using h2.const_mul (-((x - y) ^ 2))
  have h_div := h_exp_arg.exp.div h_den (Real.sqrt_pos.mpr (by positivity)).ne'
  dsimp only [gK, K]
  refine h_div.congr_deriv ?_
  dsimp only [gtK, gK, K]
  have hsqrt_ne : Real.sqrt (2 * Real.pi * (T - t)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [ha.ne', Real.pi_ne_zero, hsqrt_ne]
  have hsq : Real.sqrt (2 * (T - t) * Real.pi) ^ 2 = 2 * (T - t) * Real.pi :=
    Real.sq_sqrt (by positivity)
  rw [hsq]
  ring

private lemma gyK_hasDerivAt {T : ℝ} (hT : 1 < T) (x t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => gK T x t z) (gyK T x t y) y := by
  have ha : 0 < T - t := by linarith [ht.2]
  have h_arg : HasDerivAt (fun z => -((x - z) ^ 2) / (2 * (T - t))) ((x - y) / (T - t)) y := by
    have h1 : HasDerivAt (fun z => x - z) (-1) y := by
      simpa [sub_eq_add_neg, add_comm] using (hasDerivAt_id y).neg.add_const x
    refine ((h1.pow 2).neg.div_const (2 * (T - t))).congr_deriv ?_
    norm_num
    field_simp [ha.ne']
  dsimp only [gK, K]
  refine (h_arg.exp.div_const (Real.sqrt (2 * Real.pi * (T - t)))).congr_deriv ?_
  dsimp only [gyK, gK, K]
  ring

private lemma gyyK_hasDerivAt {T : ℝ} (hT : 1 < T) (x t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => gyK T x t z) (gyyK T x t y) y := by
  have ha : 0 < T - t := by linarith [ht.2]
  have h1 : HasDerivAt (fun z => (x - z) / (T - t)) (-(1 / (T - t))) y := by
    have hsub : HasDerivAt (fun z => x - z) (-1) y := by
      simpa [sub_eq_add_neg, add_comm] using (hasDerivAt_id y).neg.add_const x
    simpa only [neg_div] using hsub.div_const (T - t)
  refine (h1.mul (gyK_hasDerivAt hT x t ht y)).congr_deriv ?_
  dsimp only [gyyK, gyK]
  field_simp [ha.ne']

private lemma f_rho₁_eq_zero (T : ℝ) (hT : 1 < T) (x : ℝ) : f rho₁ T x = 0 := by
  have h_pos_a : ∀ t ∈ Icc (0 : ℝ) 1, 0 < T - t := fun t ht => by linarith [ht.2]
  have hψ_diff0 : ∀ y, HasDerivAt ψ (deriv ψ y) y := fun y =>
    (ψ_contDiff.differentiable (by simp) y).hasDerivAt
  have hψ_diff1 : ∀ y, HasDerivAt (deriv ψ) (deriv (deriv ψ) y) y := fun y =>
    (ψ1_contDiff.differentiable (by simp) y).hasDerivAt
  have hφ_diff0 : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    (φ_contDiff.differentiable (by simp) t).hasDerivAt
  have hψ_cont : Continuous ψ := ψ_contDiff.continuous
  have hψ1_cont : Continuous (deriv ψ) := ψ1_contDiff.continuous
  have hψ2_cont : Continuous (deriv (deriv ψ)) := ψ2_contDiff.continuous
  have hφ_cont : Continuous φ := φ_contDiff.continuous
  have hφ1_cont : Continuous (deriv φ) := φ1_contDiff.continuous
  have h_inner_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ y, rho₁ y t * K (T - t) (x - y)) =
        ∫ y in (-1 : ℝ)..1, (ψ y * deriv φ t * gK T x t y -
          (1 / 2 : ℝ) * deriv (deriv ψ) y * φ t * gK T x t y) := by
    intro t _
    have h_supp : ∀ y ∉ Icc (-1 : ℝ) 1, rho₁ y t * K (T - t) (x - y) = 0 := by
      intro y hy
      obtain ⟨h0, _, h2⟩ := ψ_vanish_outer (y := y) fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [rho₁, h0, h2]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_supp,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [rho₁, gK]
    ring
  have h_f_eq : f rho₁ T x =
      ∫ t in (0 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        (ψ y * deriv φ t * gK T x t y - (1 / 2 : ℝ) * deriv (deriv ψ) y * φ t * gK T x t y) := by
    simp only [f]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact h_inner_eq t ht
  have h_int_rect : ∀ (F : ℝ → ℝ → ℝ),
      ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) →
      IntegrableOn (Function.uncurry F) (uIoc 0 1 ×ˢ uIoc (-1) 1) := by
    intro F hF
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (by rw [uIoc_of_le (by norm_num)]; exact Ioc_subset_Icc_self)
        (by rw [uIoc_of_le (by norm_num)]; exact Ioc_subset_Icc_self))
  have h_int_A : IntegrableOn (Function.uncurry fun t y => ψ y * deriv φ t * gK T x t y)
      (uIoc 0 1 ×ˢ uIoc (-1) 1) :=
    h_int_rect _ ((((hψ_cont.comp continuous_snd).mul
      (hφ1_cont.comp continuous_fst)).continuousOn).mul (gK_contOn hT x))
  have h_int_B : IntegrableOn
      (Function.uncurry fun t y => (1 / 2 : ℝ) * deriv (deriv ψ) y * φ t * gK T x t y)
      (uIoc 0 1 ×ˢ uIoc (-1) 1) :=
    h_int_rect _ ((((continuous_const.mul (hψ2_cont.comp continuous_snd)).mul
      (hφ_cont.comp continuous_fst)).continuousOn).mul (gK_contOn hT x))
  have h_int_outer : ∀ (F : ℝ → ℝ → ℝ),
      IntegrableOn (Function.uncurry F) (uIoc 0 1 ×ˢ uIoc (-1) 1) →
      IntervalIntegrable (fun t => ∫ y in (-1 : ℝ)..1, F t y) volume 0 1 := by
    intro F hF
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hF' : Integrable (Function.uncurry F)
        ((volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict (uIoc (-1 : ℝ) 1))) := by
      simpa [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hF
    have hint := hF'.integral_prod_left
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1),
      uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hint
    simpa [IntegrableOn, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hint
  have hm1 := ψ_vanish_outer (y := -1) (by norm_num)
  have hp1 := ψ_vanish_outer (y := 1) (by norm_num)
  have hφ0 : φ 0 = 0 := φ_zero_of_notMem (by norm_num)
  have hφ1 : φ 1 = 0 := φ_zero_of_notMem (by norm_num)
  have h_split : f rho₁ T x =
      (∫ t in (0 : ℝ)..1, ∫ y in (-1 : ℝ)..1, ψ y * deriv φ t * gK T x t y) -
      ∫ t in (0 : ℝ)..1, ∫ y in (-1 : ℝ)..1, (1 / 2 : ℝ) * deriv (deriv ψ) y * φ t * gK T x t y := by
    rw [h_f_eq]
    have h_in : ∀ t ∈ [[(0 : ℝ), 1]],
        (∫ y in (-1 : ℝ)..1,
          (ψ y * deriv φ t * gK T x t y - (1 / 2 : ℝ) * deriv (deriv ψ) y * φ t * gK T x t y)) =
        (∫ y in (-1 : ℝ)..1, ψ y * deriv φ t * gK T x t y) -
        (∫ y in (-1 : ℝ)..1, (1 / 2 : ℝ) * deriv (deriv ψ) y * φ t * gK T x t y) := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hg_y := gK_cont_y (x := x) (h_pos_a t ht)
      refine intervalIntegral.integral_sub ?_ ?_
      · exact ((hψ_cont.mul continuous_const).mul hg_y).intervalIntegrable (-1) 1
      · exact (((continuous_const.mul hψ2_cont).mul continuous_const).mul hg_y).intervalIntegrable (-1) 1
    rw [intervalIntegral.integral_congr h_in]
    exact intervalIntegral.integral_sub (h_int_outer _ h_int_A) (h_int_outer _ h_int_B)
  have hA : (∫ t in (0 : ℝ)..1, ∫ y in (-1 : ℝ)..1, ψ y * deriv φ t * gK T x t y) =
      ∫ t in (0 : ℝ)..1, ∫ y in (-1 : ℝ)..1, -(ψ y * φ t * gtK T x t y) := by
    rw [intervalIntegral_intervalIntegral_swap h_int_A]
    have h_ibp : ∀ y ∈ [[(-1 : ℝ), 1]],
        (∫ t in (0 : ℝ)..1, ψ y * deriv φ t * gK T x t y) =
        ∫ t in (0 : ℝ)..1, -(ψ y * φ t * gtK T x t y) := by
      intro y hy
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
      have h_eq1 : (∫ t in (0 : ℝ)..1, ψ y * deriv φ t * gK T x t y) =
          ∫ t in (0 : ℝ)..1, (ψ y * gK T x t y) * deriv φ t :=
        intervalIntegral.integral_congr fun t _ => by ring
      rw [h_eq1]
      have hu : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt (fun s => ψ y * gK T x s y) (ψ y * gtK T x t y) t := by
        intro t ht
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact (gtK_hasDerivAt hT x t ht y).const_mul (ψ y)
      have hv : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt φ (deriv φ t) t := fun t _ => hφ_diff0 t
      have hu' : IntervalIntegrable (fun t => ψ y * gtK T x t y) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact (continuousOn_const.mul (gtK_contOn_t hT x y)).integrableOn_Icc
      have hv' : IntervalIntegrable (deriv φ) volume 0 1 := hφ1_cont.intervalIntegrable 0 1
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv', hφ1, hφ0]
      simp only [mul_zero, sub_self, zero_sub, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [intervalIntegral.integral_congr h_ibp]
    have h_int_neg : IntegrableOn (Function.uncurry fun t y => -(ψ y * φ t * gtK T x t y))
        (uIoc 0 1 ×ˢ uIoc (-1) 1) :=
      h_int_rect _ ((((hψ_cont.comp continuous_snd).mul
        (hφ_cont.comp continuous_fst)).continuousOn.mul (gtK_contOn hT x)).neg)
    exact (intervalIntegral_intervalIntegral_swap h_int_neg).symm
  have hB : (∫ t in (0 : ℝ)..1, ∫ y in (-1 : ℝ)..1, (1 / 2 : ℝ) * deriv (deriv ψ) y * φ t * gK T x t y) =
      ∫ t in (0 : ℝ)..1, ∫ y in (-1 : ℝ)..1, (1 / 2 : ℝ) * ψ y * φ t * gyyK T x t y := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ha := h_pos_a t ht
    have h_l : (∫ y in (-1 : ℝ)..1, (1 / 2 : ℝ) * deriv (deriv ψ) y * φ t * gK T x t y) =
        ((1 / 2 : ℝ) * φ t) * ∫ y in (-1 : ℝ)..1, gK T x t y * deriv (deriv ψ) y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => by ring
    have h_r : (∫ y in (-1 : ℝ)..1, (1 / 2 : ℝ) * ψ y * φ t * gyyK T x t y) =
        ((1 / 2 : ℝ) * φ t) * ∫ y in (-1 : ℝ)..1, gyyK T x t y * ψ y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => by ring
    rw [h_l, h_r]
    congr 1
    have h_ibp1 : (∫ y in (-1 : ℝ)..1, gK T x t y * deriv (deriv ψ) y) =
        -∫ y in (-1 : ℝ)..1, gyK T x t y * deriv ψ y := by
      have hu : ∀ y ∈ [[(-1 : ℝ), 1]], HasDerivAt (fun z => gK T x t z) (gyK T x t y) y :=
        fun y _ => gyK_hasDerivAt hT x t ht y
      have hv : ∀ y ∈ [[(-1 : ℝ), 1]], HasDerivAt (deriv ψ) (deriv (deriv ψ) y) y :=
        fun y _ => hψ_diff1 y
      have hu' : IntervalIntegrable (fun y => gyK T x t y) volume (-1) 1 :=
        (gyK_cont_y ha).intervalIntegrable (-1) 1
      have hv' : IntervalIntegrable (deriv (deriv ψ)) volume (-1) 1 :=
        hψ2_cont.intervalIntegrable (-1) 1
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv', hp1.2.1, hm1.2.1]
      simp
    have h_ibp2 : (∫ y in (-1 : ℝ)..1, gyK T x t y * deriv ψ y) =
        -∫ y in (-1 : ℝ)..1, gyyK T x t y * ψ y := by
      have hu : ∀ y ∈ [[(-1 : ℝ), 1]], HasDerivAt (fun z => gyK T x t z) (gyyK T x t y) y :=
        fun y _ => gyyK_hasDerivAt hT x t ht y
      have hv : ∀ y ∈ [[(-1 : ℝ), 1]], HasDerivAt ψ (deriv ψ y) y :=
        fun y _ => hψ_diff0 y
      have hu' : IntervalIntegrable (fun y => gyyK T x t y) volume (-1) 1 :=
        (gyyK_cont_y ha).intervalIntegrable (-1) 1
      have hv' : IntervalIntegrable (deriv ψ) volume (-1) 1 := hψ1_cont.intervalIntegrable (-1) 1
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv', hp1.1, hm1.1]
      simp
    rw [h_ibp1, h_ibp2, neg_neg]
  rw [h_split, hA, hB]
  have h_int_A' : IntegrableOn (Function.uncurry fun t y => -(ψ y * φ t * gtK T x t y))
      (uIoc 0 1 ×ˢ uIoc (-1) 1) :=
    h_int_rect _ ((((hψ_cont.comp continuous_snd).mul
      (hφ_cont.comp continuous_fst)).continuousOn.mul (gtK_contOn hT x)).neg)
  have h_int_B' : IntegrableOn (Function.uncurry fun t y => (1 / 2 : ℝ) * ψ y * φ t * gyyK T x t y)
      (uIoc 0 1 ×ˢ uIoc (-1) 1) :=
    h_int_rect _ ((((continuous_const.mul (hψ_cont.comp continuous_snd)).mul
      (hφ_cont.comp continuous_fst)).continuousOn).mul (gyyK_contOn hT x))
  rw [← intervalIntegral.integral_sub (h_int_outer _ h_int_A') (h_int_outer _ h_int_B')]
  have h_outer_zero : ∀ t ∈ [[(0 : ℝ), 1]],
      (∫ y in (-1 : ℝ)..1, -(ψ y * φ t * gtK T x t y)) -
      (∫ y in (-1 : ℝ)..1, (1 / 2 : ℝ) * ψ y * φ t * gyyK T x t y) = 0 := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ha := h_pos_a t ht
    have h_inner_sub :
        (∫ y in (-1 : ℝ)..1, -(ψ y * φ t * gtK T x t y)) -
        (∫ y in (-1 : ℝ)..1, (1 / 2 : ℝ) * ψ y * φ t * gyyK T x t y) =
        ∫ y in (-1 : ℝ)..1, (-(ψ y * φ t * gtK T x t y) - (1 / 2 : ℝ) * ψ y * φ t * gyyK T x t y) := by
      symm
      refine intervalIntegral.integral_sub ?_ ?_
      · exact (((hψ_cont.mul continuous_const).mul (gtK_cont_y ha)).neg).intervalIntegrable (-1) 1
      · exact (((continuous_const.mul hψ_cont).mul continuous_const).mul
          (gyyK_cont_y ha)).intervalIntegrable (-1) 1
    rw [h_inner_sub]
    have h_inner_zero : ∀ y ∈ [[(-1 : ℝ), 1]],
        -(ψ y * φ t * gtK T x t y) - (1 / 2 : ℝ) * ψ y * φ t * gyyK T x t y = 0 := by
      intro y _
      have hpde := gK_pde (T := T) (x := x) (t := t) (y := y) ha.ne'
      calc
        -(ψ y * φ t * gtK T x t y) - (1 / 2 : ℝ) * ψ y * φ t * gyyK T x t y
            = -(ψ y * φ t * (gtK T x t y + (1 / 2 : ℝ) * gyyK T x t y)) := by ring
        _ = 0 := by rw [hpde, mul_zero, neg_zero]
    rw [intervalIntegral.integral_congr h_inner_zero, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr h_outer_zero, intervalIntegral.integral_zero]

private lemma f_zero_eq_zero (T x : ℝ) : f (fun _ _ => 0) T x = 0 := by
  simp [f]

end Helpers

end OMA.S_mo_231818

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231818.main) := by
  rintro ⟨T, hT, h_uniq⟩
  have h_eq : OMA.S_mo_231818.rho₁ = (fun _ _ => 0) :=
    h_uniq OMA.S_mo_231818.rho₁ (fun _ _ => 0)
      OMA.S_mo_231818.admissible_rho₁ OMA.S_mo_231818.admissible_zero
      (fun x => by
        rw [OMA.S_mo_231818.f_rho₁_eq_zero T hT x, OMA.S_mo_231818.f_zero_eq_zero])
  exact OMA.S_mo_231818.rho₁_ne_zero h_eq
