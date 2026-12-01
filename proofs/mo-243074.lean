import OMAStatements.S_mo_243074

open scoped NNReal Topology
open Filter Unitization CStarAlgebra

namespace OMA.P_mo_243074

private noncomputable def tVal (n : ℕ) : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ (n + 1)

private noncomputable def fRamp (n : ℕ) (x : ℝ≥0) : ℝ≥0 :=
  min 1 ((x - tVal (n + 1)) / (tVal n - tVal (n + 1)))

private theorem tVal_pos (n : ℕ) : 0 < tVal n := by
  dsimp [tVal]
  positivity

private theorem tVal_succ_lt (n : ℕ) : tVal (n + 1) < tVal n := by
  dsimp [tVal]
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (by positivity) (by norm_num)

private theorem fRamp_zero (n : ℕ) : fRamp n 0 = 0 := by
  simp [fRamp, tsub_eq_zero_of_le zero_le]

private theorem fRamp_continuous (n : ℕ) : Continuous (fRamp n) := by
  unfold fRamp
  fun_prop

private theorem fRamp_le_one (n : ℕ) (x : ℝ≥0) : fRamp n x ≤ 1 :=
  min_le_left _ _

private theorem fRamp_eq_one_of_le (n : ℕ) {x : ℝ≥0} (hx : tVal n ≤ x) : fRamp n x = 1 := by
  unfold fRamp
  rw [min_eq_left]
  rw [le_div_iff₀ (tsub_pos_of_lt (tVal_succ_lt n))]
  rw [one_mul]
  exact tsub_le_tsub_right hx _

private theorem fRamp_eq_zero_of_le (n : ℕ) {x : ℝ≥0} (hx : x ≤ tVal (n + 1)) : fRamp n x = 0 := by
  simp [fRamp, tsub_eq_zero_of_le hx]

private theorem fRamp_mono (n : ℕ) (x : ℝ≥0) : fRamp n x ≤ fRamp (n + 1) x := by
  by_cases hx : x ≤ tVal (n + 1)
  · rw [fRamp_eq_zero_of_le n hx]
    exact zero_le
  · have hx' : tVal (n + 1) ≤ x := le_of_not_ge hx
    rw [fRamp_eq_one_of_le (n + 1) hx']
    exact fRamp_le_one n x

private theorem fRamp_succ_mul (n : ℕ) (x : ℝ≥0) : fRamp (n + 1) x * fRamp n x = fRamp n x := by
  by_cases hx : x ≤ tVal (n + 1)
  · rw [fRamp_eq_zero_of_le n hx, mul_zero]
  · have hx' : tVal (n + 1) ≤ x := le_of_not_ge hx
    rw [fRamp_eq_one_of_le (n + 1) hx', one_mul]

private theorem one_sub_fRamp_mul_id_mul (n : ℕ) (x : ℝ≥0) :
    (1 - fRamp n x) * x * (1 - fRamp n x) ≤ tVal n := by
  by_cases hx : tVal n ≤ x
  · rw [fRamp_eq_one_of_le n hx, tsub_self]
    simp
  · have hx' : x ≤ tVal n := le_of_not_ge hx
    calc (1 - fRamp n x) * x * (1 - fRamp n x)
        ≤ 1 * x * 1 := by
          gcongr
          · exact tsub_le_self
          · exact tsub_le_self
      _ = x := by simp
      _ ≤ tVal n := hx'

end OMA.P_mo_243074

theorem OMA.solution : type_of% @OMA.S_mo_243074.main := by
  intro A _ _ _ ⟨e, he⟩
  let c : ℕ → ℝ := fun n => (2 : ℝ)⁻¹ ^ (n + 1) * (‖e n‖ ^ 2 + 1)⁻¹
  have hc_pos : ∀ n, 0 < c n := fun n => by dsimp [c]; positivity
  have hterm_norm : ∀ n, ‖c n • (e n * star (e n))‖ ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (hc_pos n).le]
    calc c n * ‖e n * star (e n)‖
        ≤ c n * (‖e n‖ * ‖star (e n)‖) := by gcongr; exact norm_mul_le _ _
      _ = c n * ‖e n‖ ^ 2 := by rw [norm_star, sq]
      _ = (2 : ℝ)⁻¹ ^ (n + 1) * (‖e n‖ ^ 2 * (‖e n‖ ^ 2 + 1)⁻¹) := by dsimp [c]; ring
      _ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * 1 := by
          gcongr
          rw [← div_eq_mul_inv, div_le_one (by positivity)]
          linarith
      _ = (2 : ℝ)⁻¹ ^ (n + 1) := mul_one _
  have hsumm_geom : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1)) := by
    have : (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1)) = fun n => (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n := by
      ext n; rw [pow_succ']
    rw [this]
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hsumm : Summable (fun n => c n • (e n * star (e n))) :=
    Summable.of_norm_bounded hsumm_geom hterm_norm
  let h : A := ∑' n, c n • (e n * star (e n))
  have hterm_nonneg : ∀ n, 0 ≤ c n • (e n * star (e n)) := fun n =>
    smul_nonneg (hc_pos n).le (mul_star_self_nonneg (e n))
  have hh_nonneg : 0 ≤ h := by
    have htend : Tendsto (fun N => ∑ n ∈ Finset.range N, c n • (e n * star (e n))) atTop (𝓝 h) :=
      hsumm.hasSum.tendsto_sum_nat
    refine isClosed_Ici.mem_of_tendsto htend (Eventually.of_forall fun N => ?_)
    exact Finset.sum_nonneg fun n _ => hterm_nonneg n
  have hterm_le_h : ∀ k, c k • (e k * star (e k)) ≤ h := by
    intro k
    have htend : Tendsto (fun N => ∑ n ∈ Finset.range N, c n • (e n * star (e n))) atTop (𝓝 h) :=
      hsumm.hasSum.tendsto_sum_nat
    refine isClosed_Ici.mem_of_tendsto htend (eventually_atTop.mpr ⟨k + 1, fun N hN => ?_⟩)
    exact Finset.single_le_sum (fun n _ => hterm_nonneg n) (Finset.mem_range.mpr hN)
  let a : ℕ → A := fun n => cfcₙ (OMA.P_mo_243074.fRamp n) h
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n => cfcₙ_nonneg_of_predicate
  have ha_norm : ∀ n, ‖a n‖ ≤ 1 := by
    intro n
    have hnn : ‖a n‖₊ ≤ 1 :=
      nnnorm_cfcₙ_nnreal_le (a := h) (f := OMA.P_mo_243074.fRamp n) fun x _ =>
        OMA.P_mo_243074.fRamp_le_one n x
    exact_mod_cast hnn
  have ha_mono : Monotone a := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [← Unitization.inr_le_iff _ _ (ha_nonneg n).isSelfAdjoint (ha_nonneg (n + 1)).isSelfAdjoint]
    dsimp [a]
    rw [Unitization.nnreal_cfcₙ_eq_cfc_inr h _ (OMA.P_mo_243074.fRamp_zero n),
      Unitization.nnreal_cfcₙ_eq_cfc_inr h _ (OMA.P_mo_243074.fRamp_zero (n + 1))]
    have hh_inr : 0 ≤ (h : A⁺¹) := Unitization.inr_nonneg_iff.mpr hh_nonneg
    rw [cfc_nnreal_le_iff _ _ _ (QuasispectrumRestricts.nnreal_of_nonneg hh_inr)
      (OMA.P_mo_243074.fRamp_continuous n).continuousOn
      (OMA.P_mo_243074.fRamp_continuous (n + 1)).continuousOn hh_inr]
    exact fun x _ => OMA.P_mo_243074.fRamp_mono n x
  have ha_comm : ∀ m n, a m * a n = a n * a m := by
    intro m n
    dsimp [a]
    rw [← cfcₙ_mul _ _ h (OMA.P_mo_243074.fRamp_continuous m).continuousOn
        (OMA.P_mo_243074.fRamp_zero m) (OMA.P_mo_243074.fRamp_continuous n).continuousOn
        (OMA.P_mo_243074.fRamp_zero n),
      ← cfcₙ_mul _ _ h (OMA.P_mo_243074.fRamp_continuous n).continuousOn
        (OMA.P_mo_243074.fRamp_zero n) (OMA.P_mo_243074.fRamp_continuous m).continuousOn
        (OMA.P_mo_243074.fRamp_zero m)]
    refine cfcₙ_congr fun x _ => mul_comm _ _
  have ha_absorb : ∀ n, a (n + 1) * a n = a n := by
    intro n
    dsimp [a]
    rw [← cfcₙ_mul _ _ h (OMA.P_mo_243074.fRamp_continuous (n + 1)).continuousOn
        (OMA.P_mo_243074.fRamp_zero (n + 1)) (OMA.P_mo_243074.fRamp_continuous n).continuousOn
        (OMA.P_mo_243074.fRamp_zero n)]
    exact cfcₙ_congr fun x _ => OMA.P_mo_243074.fRamp_succ_mul n x
  have ha_tendsto_left : ∀ m : A, Tendsto (fun n => a n * m) atTop (𝓝 m) := by
    have ha_ek : ∀ k, Tendsto (fun n => a n * e k) atTop (𝓝 (e k)) := by
      intro k
      have hconj_bound : ∀ n, c k * ‖e k - a n * e k‖ ^ 2 ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
        intro n
        have h1an_nonneg : 0 ≤ (1 : A⁺¹) - (a n : A⁺¹) := by
          have han_le : (a n : A⁺¹) ≤ 1 := by
            rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (Unitization.inr_nonneg_iff.mpr (ha_nonneg n)),
              Unitization.norm_inr]
            exact ha_norm n
          exact sub_nonneg.mpr han_le
        have h1an_sa : IsSelfAdjoint ((1 : A⁺¹) - (a n : A⁺¹)) := h1an_nonneg.isSelfAdjoint
        have hle_inr : c k • ((e k : A⁺¹) * star (e k : A⁺¹)) ≤ (h : A⁺¹) := by
          have h0 := (Unitization.inr_le_iff _ _ (hterm_nonneg k).isSelfAdjoint hh_nonneg.isSelfAdjoint).mpr
            (hterm_le_h k)
          simpa only [Unitization.inr_smul, Unitization.inr_mul, Unitization.inr_star] using h0
        have hle_conj : ((1 : A⁺¹) - (a n : A⁺¹)) * (c k • ((e k : A⁺¹) * star (e k : A⁺¹))) *
            ((1 : A⁺¹) - (a n : A⁺¹)) ≤
            ((1 : A⁺¹) - (a n : A⁺¹)) * (h : A⁺¹) * ((1 : A⁺¹) - (a n : A⁺¹)) := by
          simpa only [h1an_sa.star_eq] using
            star_left_conjugate_le_conjugate hle_inr ((1 : A⁺¹) - (a n : A⁺¹))
        have hnonneg_lhs : 0 ≤ ((1 : A⁺¹) - (a n : A⁺¹)) * (c k • ((e k : A⁺¹) * star (e k : A⁺¹))) *
            ((1 : A⁺¹) - (a n : A⁺¹)) := by
          have h_eq : ((1 : A⁺¹) - (a n : A⁺¹)) * (c k • ((e k : A⁺¹) * star (e k : A⁺¹))) *
              ((1 : A⁺¹) - (a n : A⁺¹)) =
              c k • ((((1 : A⁺¹) - (a n : A⁺¹)) * (e k : A⁺¹)) *
                star (((1 : A⁺¹) - (a n : A⁺¹)) * (e k : A⁺¹))) := by
            rw [mul_smul_comm, smul_mul_assoc]
            congr 1
            simp only [star_mul, h1an_sa.star_eq, mul_assoc]
          rw [h_eq]
          exact smul_nonneg (hc_pos k).le (mul_star_self_nonneg _)
        have hnorm_le := norm_le_norm_of_nonneg_of_le hnonneg_lhs hle_conj
        have hlhs_norm : ‖((1 : A⁺¹) - (a n : A⁺¹)) * (c k • ((e k : A⁺¹) * star (e k : A⁺¹))) *
            ((1 : A⁺¹) - (a n : A⁺¹))‖ = c k * ‖e k - a n * e k‖ ^ 2 := by
          have h_eq : ((1 : A⁺¹) - (a n : A⁺¹)) * (c k • ((e k : A⁺¹) * star (e k : A⁺¹))) *
              ((1 : A⁺¹) - (a n : A⁺¹)) =
              c k • ((((1 : A⁺¹) - (a n : A⁺¹)) * (e k : A⁺¹)) *
                star (((1 : A⁺¹) - (a n : A⁺¹)) * (e k : A⁺¹))) := by
            rw [mul_smul_comm, smul_mul_assoc]
            congr 1
            simp only [star_mul, h1an_sa.star_eq, mul_assoc]
          rw [h_eq, norm_smul, Real.norm_of_nonneg (hc_pos k).le]
          congr 1
          have h_cstar : ‖(((1 : A⁺¹) - (a n : A⁺¹)) * (e k : A⁺¹)) *
              star (((1 : A⁺¹) - (a n : A⁺¹)) * (e k : A⁺¹))‖ =
              ‖((1 : A⁺¹) - (a n : A⁺¹)) * (e k : A⁺¹)‖ ^ 2 := by
            have h1 := CStarRing.norm_star_mul_self (x := star (((1 : A⁺¹) - (a n : A⁺¹)) * (e k : A⁺¹)))
            rw [star_star, norm_star, ← sq] at h1
            exact h1
          have h_sub : ((1 : A⁺¹) - (a n : A⁺¹)) * (e k : A⁺¹) = ((e k - a n * e k : A) : A⁺¹) := by
            rw [sub_mul, one_mul, Unitization.inr_sub, Unitization.inr_mul]
          rw [h_cstar, h_sub, Unitization.norm_inr]
        have hrhs_norm : ‖((1 : A⁺¹) - (a n : A⁺¹)) * (h : A⁺¹) * ((1 : A⁺¹) - (a n : A⁺¹))‖ ≤
            (2 : ℝ)⁻¹ ^ (n + 1) := by
          have hh_inr : 0 ≤ (h : A⁺¹) := Unitization.inr_nonneg_iff.mpr hh_nonneg
          have h1f_cont : Continuous (fun x : ℝ≥0 => 1 - OMA.P_mo_243074.fRamp n x) :=
            continuous_const.sub (OMA.P_mo_243074.fRamp_continuous n)
          have hcfc_eq : ((1 : A⁺¹) - (a n : A⁺¹)) * (h : A⁺¹) * ((1 : A⁺¹) - (a n : A⁺¹)) =
              cfc (fun x : ℝ≥0 => (1 - OMA.P_mo_243074.fRamp n x) * x *
                (1 - OMA.P_mo_243074.fRamp n x)) (h : A⁺¹) := by
            have ha_cfc : (a n : A⁺¹) = cfc (OMA.P_mo_243074.fRamp n) (h : A⁺¹) :=
              Unitization.nnreal_cfcₙ_eq_cfc_inr h _ (OMA.P_mo_243074.fRamp_zero n)
            have h1_sub : (1 : A⁺¹) - (a n : A⁺¹) =
                cfc (fun x : ℝ≥0 => 1 - OMA.P_mo_243074.fRamp n x) (h : A⁺¹) := by
              rw [ha_cfc, ← cfc_one (R := ℝ≥0) (h : A⁺¹) hh_inr,
                ← cfc_tsub (1 : ℝ≥0 → ℝ≥0) (OMA.P_mo_243074.fRamp n) (h : A⁺¹)
                  (fun _ _ => OMA.P_mo_243074.fRamp_le_one n _) hh_inr
                  continuousOn_const (OMA.P_mo_243074.fRamp_continuous n).continuousOn]
              rfl
            rw [h1_sub]
            nth_rw 2 [← cfc_id' ℝ≥0 (h : A⁺¹)]
            rw [← cfc_mul (fun x : ℝ≥0 => 1 - OMA.P_mo_243074.fRamp n x) (fun x : ℝ≥0 => x) (h : A⁺¹)
                h1f_cont.continuousOn continuousOn_id,
              ← cfc_mul (fun x : ℝ≥0 => (1 - OMA.P_mo_243074.fRamp n x) * x)
                (fun x : ℝ≥0 => 1 - OMA.P_mo_243074.fRamp n x) (h : A⁺¹)
                (h1f_cont.mul continuous_id).continuousOn h1f_cont.continuousOn]
          rw [hcfc_eq]
          have hbound_nn : ‖cfc (fun x : ℝ≥0 => (1 - OMA.P_mo_243074.fRamp n x) * x *
              (1 - OMA.P_mo_243074.fRamp n x)) (h : A⁺¹)‖₊ ≤ OMA.P_mo_243074.tVal n :=
            nnnorm_cfc_nnreal_le (a := (h : A⁺¹))
              (f := fun x : ℝ≥0 => (1 - OMA.P_mo_243074.fRamp n x) * x *
                (1 - OMA.P_mo_243074.fRamp n x))
              fun x _ => OMA.P_mo_243074.one_sub_fRamp_mul_id_mul n x
          exact_mod_cast hbound_nn
        linarith
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hgeom : Tendsto (fun n : ℕ => (c k)⁻¹ * (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) := by
        have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul
          ((c k)⁻¹ * (2 : ℝ)⁻¹)
        simpa [pow_succ', mul_assoc] using h0
      rw [Metric.tendsto_atTop] at hgeom
      rcases hgeom (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      have hsq : ‖e k - a n * e k‖ ^ 2 < ε ^ 2 := by
        have h1 := hconj_bound n
        have h2 : (c k)⁻¹ * (2 : ℝ)⁻¹ ^ (n + 1) < ε ^ 2 := by
          simpa [dist_zero_right, Real.norm_of_nonneg (by positivity : 0 ≤ (c k)⁻¹ * (2 : ℝ)⁻¹ ^ (n + 1)),
            abs_of_pos (hc_pos k)] using hN n hn
        calc ‖e k - a n * e k‖ ^ 2
            ≤ (c k)⁻¹ * (2 : ℝ)⁻¹ ^ (n + 1) := by
              rw [← mul_le_mul_iff_right₀ (hc_pos k)]
              calc c k * ‖e k - a n * e k‖ ^ 2
                  ≤ (2 : ℝ)⁻¹ ^ (n + 1) := h1
                _ = c k * ((c k)⁻¹ * (2 : ℝ)⁻¹ ^ (n + 1)) := by
                    field_simp [(hc_pos k).ne']
          _ < ε ^ 2 := h2
      nlinarith [norm_nonneg (e k - a n * e k), hε]
    intro m
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hem := he.tendsto_mul_right m
    simp only [tendsto_map'_iff, Function.comp_def] at hem
    rw [Metric.tendsto_atTop] at hem
    rcases hem (ε / 3) (by linarith) with ⟨k, hk⟩
    have h_ek_diff : ‖e k * m - m‖ < ε / 3 := by
      simpa [dist_eq_norm] using hk k le_rfl
    have haek := ha_ek k
    rw [Metric.tendsto_atTop] at haek
    rcases haek (ε / (3 * (‖m‖ + 1))) (by positivity) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have h1an_norm : ‖(1 : A⁺¹) - (a n : A⁺¹)‖ ≤ 1 := by
      have han_nonneg : 0 ≤ (a n : A⁺¹) := Unitization.inr_nonneg_iff.mpr (ha_nonneg n)
      have han_le : (a n : A⁺¹) ≤ 1 := by
        rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ han_nonneg, Unitization.norm_inr]
        exact ha_norm n
      have h0 : 0 ≤ (1 : A⁺¹) - (a n : A⁺¹) := sub_nonneg.mpr han_le
      rw [CStarAlgebra.norm_le_one_iff_of_nonneg _ h0]
      exact sub_le_self _ han_nonneg
    have h_split : ((m - a n * m : A) : A⁺¹) =
        ((1 : A⁺¹) - (a n : A⁺¹)) * ((m - e k * m : A) : A⁺¹) +
        ((e k - a n * e k : A) : A⁺¹) * (m : A⁺¹) := by
      simp only [Unitization.inr_sub, Unitization.inr_mul]
      noncomm_ring
    have hbound : ‖m - a n * m‖ ≤ ‖(1 : A⁺¹) - (a n : A⁺¹)‖ * ‖m - e k * m‖ +
        ‖e k - a n * e k‖ * ‖m‖ := by
      rw [← Unitization.norm_inr (𝕜 := ℂ), h_split]
      calc ‖((1 : A⁺¹) - (a n : A⁺¹)) * ((m - e k * m : A) : A⁺¹) +
            ((e k - a n * e k : A) : A⁺¹) * (m : A⁺¹)‖
          ≤ ‖((1 : A⁺¹) - (a n : A⁺¹)) * ((m - e k * m : A) : A⁺¹)‖ +
            ‖((e k - a n * e k : A) : A⁺¹) * (m : A⁺¹)‖ := norm_add_le _ _
        _ ≤ ‖(1 : A⁺¹) - (a n : A⁺¹)‖ * ‖((m - e k * m : A) : A⁺¹)‖ +
            ‖((e k - a n * e k : A) : A⁺¹)‖ * ‖(m : A⁺¹)‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = ‖(1 : A⁺¹) - (a n : A⁺¹)‖ * ‖m - e k * m‖ + ‖e k - a n * e k‖ * ‖m‖ := by
            simp only [Unitization.norm_inr]
    have h_aek : ‖e k - a n * e k‖ < ε / (3 * (‖m‖ + 1)) := by
      simpa [dist_eq_norm, norm_sub_rev] using hN n hn
    have h1 : ‖(1 : A⁺¹) - (a n : A⁺¹)‖ * ‖m - e k * m‖ < ε / 3 := by
      calc ‖(1 : A⁺¹) - (a n : A⁺¹)‖ * ‖m - e k * m‖
          ≤ 1 * ‖m - e k * m‖ := mul_le_mul_of_nonneg_right h1an_norm (norm_nonneg _)
        _ = ‖e k * m - m‖ := by rw [one_mul, norm_sub_rev]
        _ < ε / 3 := h_ek_diff
    have h2 : ‖e k - a n * e k‖ * ‖m‖ < ε / 3 := by
      calc ‖e k - a n * e k‖ * ‖m‖
          ≤ (ε / (3 * (‖m‖ + 1))) * ‖m‖ := mul_le_mul_of_nonneg_right h_aek.le (norm_nonneg _)
        _ < (ε / (3 * (‖m‖ + 1))) * (‖m‖ + 1) :=
            mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
        _ = ε / 3 := by field_simp
    linarith
  have ha_tendsto_right : ∀ m : A, Tendsto (m * ·) (map a atTop) (𝓝 m) := by
    rw [CStarAlgebra.tendsto_mul_left_iff_tendsto_mul_right]
    · intro m
      simpa [tendsto_map'_iff, Function.comp_def] using ha_tendsto_left m
    · rw [eventually_map]
      exact Eventually.of_forall fun n => (ha_nonneg n).isSelfAdjoint
  refine ⟨a, ⟨?_, ?_⟩, ha_nonneg, ha_norm, ha_mono, ha_comm, ha_absorb⟩
  · exact ha_tendsto_right
  · intro m
    simpa [tendsto_map'_iff, Function.comp_def] using ha_tendsto_left m
