import OMAStatements.S_mo_53276

open MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_53276.main := by
  intro p hp0 hp1 hp_half
  have hcoin_prob : IsProbabilityMeasure (OMA.S_mo_53276.coin p) := by
    refine ⟨?_⟩
    simp only [OMA.S_mo_53276.coin, Measure.coe_add, Measure.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
    norm_num
  have hbern_prob : IsProbabilityMeasure (OMA.S_mo_53276.bern p) := by
    unfold OMA.S_mo_53276.bern
    infer_instance
  let ind : Bool → ℝ := fun b => if b then 0 else 1
  have hind_meas : Measurable ind := Measurable.of_discrete
  let X : ℕ → (ℤ → Bool) → ℝ := fun n x => ind (x (n : ℤ))
  have hX_meas : ∀ n : ℕ, Measurable (X n) := fun n =>
    hind_meas.comp (measurable_pi_apply (n : ℤ))
  have hX_int : Integrable (X 0) (OMA.S_mo_53276.bern p) :=
    Integrable.of_bound (hX_meas 0).aestronglyMeasurable 1
      (ae_of_all _ fun x => by dsimp [X, ind]; split_ifs <;> norm_num)
  have hX_indep : Pairwise
      (Function.onFun (fun x1 x2 => ProbabilityTheory.IndepFun x1 x2 (OMA.S_mo_53276.bern p)) X) := by
    have hall : ProbabilityTheory.iIndepFun (fun (i : ℤ) (x : ℤ → Bool) => ind (x i))
        (OMA.S_mo_53276.bern p) :=
      ProbabilityTheory.iIndepFun_infinitePi (P := fun _ => OMA.S_mo_53276.coin p)
        (fun _ => hind_meas)
    intro i j hij
    exact hall.indepFun (by exact_mod_cast hij)
  have hX_ident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (X i) (X 0)
      (OMA.S_mo_53276.bern p) (OMA.S_mo_53276.bern p) := by
    intro i
    refine ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable, ?_⟩
    change Measure.map (ind ∘ fun x : ℤ → Bool => x (i : ℤ)) (OMA.S_mo_53276.bern p) =
      Measure.map (ind ∘ fun x : ℤ → Bool => x (0 : ℤ)) (OMA.S_mo_53276.bern p)
    rw [← Measure.map_map hind_meas (measurable_pi_apply (i : ℤ)),
      ← Measure.map_map hind_meas (measurable_pi_apply (0 : ℤ))]
    unfold OMA.S_mo_53276.bern
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hX_mean : ∫ x, X 0 x ∂(OMA.S_mo_53276.bern p) = p := by
    change ∫ x : ℤ → Bool, ind (x (0 : ℤ)) ∂(OMA.S_mo_53276.bern p) = p
    rw [← integral_map (measurable_pi_apply (0 : ℤ)).aemeasurable
      hind_meas.aestronglyMeasurable]
    have hmap : Measure.map (fun x : ℤ → Bool => x (0 : ℤ)) (OMA.S_mo_53276.bern p) =
        OMA.S_mo_53276.coin p := by
      unfold OMA.S_mo_53276.bern
      exact Measure.infinitePi_map_eval (fun _ => OMA.S_mo_53276.coin p) 0
    rw [hmap]
    unfold OMA.S_mo_53276.coin
    have : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac false) := ⟨by simp⟩
    have : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac true) := ⟨by simp⟩
    have hi1 : Integrable ind (ENNReal.ofReal p • Measure.dirac false) :=
      Integrable.of_finite
    have hi2 : Integrable ind (ENNReal.ofReal (1 - p) • Measure.dirac true) :=
      Integrable.of_finite
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [ind, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  have hslln : ∀ᵐ x ∂(OMA.S_mo_53276.bern p),
      Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i x) Filter.atTop (𝓝 p) := by
    have hs := ProbabilityTheory.strong_law_ae X hX_int hX_indep hX_ident
    rw [hX_mean] at hs
    simpa [smul_eq_mul] using hs
  let G : Set (ℤ → Bool) :=
    {x | Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i x) Filter.atTop (𝓝 p)}
  have hG_meas : MeasurableSet G := by
    refine measurableSet_tendsto (𝓝 p) fun n => ?_
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ => hX_meas i)
  have hG_ae : ∀ᵐ x ∂(OMA.S_mo_53276.bern p), x ∈ G := hslln
  have hG_shift : ∀ x : ℤ → Bool, OMA.S_mo_53276.shift x ∈ G ↔ x ∈ G := by
    have hshift_eq : ∀ (x : ℤ → Bool) (n : ℕ),
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i (OMA.S_mo_53276.shift x) =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i x + (n : ℝ)⁻¹ * (X n x - X 0 x) := by
      intro x n
      have hsum : ∑ i ∈ Finset.range n, X i (OMA.S_mo_53276.shift x) =
          ∑ i ∈ Finset.range n, X i x + X n x - X 0 x := by
        have h1 : ∑ i ∈ Finset.range n, X i (OMA.S_mo_53276.shift x) =
            ∑ i ∈ Finset.range n, X (i + 1) x := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [X, OMA.S_mo_53276.shift, Nat.cast_add, Nat.cast_one]
        have h2 : ∑ i ∈ Finset.range n, X (i + 1) x + X 0 x = ∑ i ∈ Finset.range (n + 1), X i x := by
          rw [Finset.sum_range_succ']
        have h3 : ∑ i ∈ Finset.range (n + 1), X i x = ∑ i ∈ Finset.range n, X i x + X n x :=
          Finset.sum_range_succ _ _
        linarith
      rw [hsum]
      ring
    have hdiff_zero : ∀ x : ℤ → Bool,
        Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (X n x - X 0 x)) Filter.atTop (𝓝 0) := by
      intro x
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      have hb : ‖X n x - X 0 x‖ ≤ 1 := by
        dsimp [X, ind]
        split_ifs <;> norm_num
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg n)) hb
    intro x
    constructor <;> intro hx
    · have hsub : (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i x) =
          fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i (OMA.S_mo_53276.shift x) -
            (n : ℝ)⁻¹ * (X n x - X 0 x) := by
        ext n; rw [hshift_eq]; ring
      dsimp [G] at hx ⊢
      rw [hsub]
      simpa using hx.sub (hdiff_zero x)
    · have hadd : (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i (OMA.S_mo_53276.shift x)) =
          fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i x +
            (n : ℝ)⁻¹ * (X n x - X 0 x) := by
        ext n; exact hshift_eq x n
      dsimp [G] at hx ⊢
      rw [hadd]
      simpa using hx.add (hdiff_zero x)
  have hG_flip : ∀ x : ℤ → Bool, x ∈ G → OMA.S_mo_53276.flip x ∉ G := by
    intro x hx hfx
    have hflip_eq : ∀ n : ℕ, 0 < n →
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i (OMA.S_mo_53276.flip x) =
          1 - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i x := by
      intro n hn
      have hsum : ∑ i ∈ Finset.range n, X i (OMA.S_mo_53276.flip x) =
          (n : ℝ) - ∑ i ∈ Finset.range n, X i x := by
        have hpt : ∀ i, X i (OMA.S_mo_53276.flip x) = 1 - X i x := by
          intro i; dsimp [X, ind, OMA.S_mo_53276.flip]; by_cases hxi : x (i : ℤ) <;> simp [hxi]
        simp only [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one]
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [hsum, mul_sub, inv_mul_cancel₀ hnR]
    have h1p : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i (OMA.S_mo_53276.flip x))
        Filter.atTop (𝓝 (1 - p)) := by
      have hev : ∀ᶠ (n : ℕ) in Filter.atTop,
          1 - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i x =
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i (OMA.S_mo_53276.flip x) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact (hflip_eq n hn).symm
      exact Filter.Tendsto.congr' hev (tendsto_const_nhds.sub hx)
    have heq : 1 - p = p := tendsto_nhds_unique h1p hfx
    apply hp_half
    linarith
  have hflip_meas : Measurable OMA.S_mo_53276.flip := by
    refine measurable_pi_lambda _ fun i => ?_
    exact Measurable.of_discrete.comp (measurable_pi_apply i)
  have hflip_shift : ∀ x, OMA.S_mo_53276.flip (OMA.S_mo_53276.shift x) =
      OMA.S_mo_53276.shift (OMA.S_mo_53276.flip x) := fun _ => rfl
  have hflip_flip : ∀ x, OMA.S_mo_53276.flip (OMA.S_mo_53276.flip x) = x := by
    intro x; ext i; simp [OMA.S_mo_53276.flip]
  classical
  let ψ : (ℤ → Bool) → (ℤ → Bool) := fun x =>
    if x ∈ G then x else if OMA.S_mo_53276.flip x ∈ G then OMA.S_mo_53276.flip x else fun _ => false
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite hG_meas measurable_id
      (Measurable.ite (hG_meas.preimage hflip_meas) hflip_meas measurable_const)
  · intro x
    by_cases hx : x ∈ G <;> by_cases hfx : OMA.S_mo_53276.flip x ∈ G
    · exfalso; exact hG_flip x hx hfx
    · have hsx : OMA.S_mo_53276.shift x ∈ G := (hG_shift x).mpr hx
      simp [ψ, hx, hsx]
    · have hsx : OMA.S_mo_53276.shift x ∉ G := fun h => hx ((hG_shift x).mp h)
      have hsfx : OMA.S_mo_53276.shift (OMA.S_mo_53276.flip x) ∈ G := (hG_shift _).mpr hfx
      simp only [ψ, hx, hfx, hsx, hflip_shift, hsfx, if_true, if_false]
    · have hsx : OMA.S_mo_53276.shift x ∉ G := fun h => hx ((hG_shift x).mp h)
      have hsfx : OMA.S_mo_53276.flip (OMA.S_mo_53276.shift x) ∉ G := by
        rw [hflip_shift]; exact fun h => hfx ((hG_shift _).mp h)
      simp only [ψ, hx, hfx, hsx, hsfx, if_false]; rfl
  · have hae : ψ =ᵐ[OMA.S_mo_53276.bern p] id := by
      filter_upwards [hG_ae] with x hx
      simp [ψ, hx]
    rw [Measure.map_congr hae, Measure.map_id]
  · filter_upwards [hG_ae] with x hx
    refine ⟨0, 0, le_rfl, ?_⟩
    filter_upwards [hG_ae] with x' hx'
    intro h0
    have h00 : x' 0 = x 0 := h0 0 le_rfl le_rfl
    simp [ψ, hx, hx', h00]
  · filter_upwards [hG_ae] with x hx
    have hfx : OMA.S_mo_53276.flip x ∉ G := hG_flip x hx
    simp [ψ, hx, hfx, hflip_flip]
