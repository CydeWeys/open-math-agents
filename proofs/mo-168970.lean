import OMAStatements.S_mo_168970

open MeasureTheory ProbabilityTheory TopologicalSpace Cardinal

namespace Counterexample_mo_168970

lemma volume_preCantorSet_le (n : ℕ) : volume (preCantorSet n) ≤ (2 / 3 : ENNReal) ^ n := by
  induction n with
  | zero =>
    simp [preCantorSet_zero, Real.volume_Icc]
  | succ n ih =>
    rw [preCantorSet_succ]
    refine (measure_union_le _ _).trans ?_
    have h1 : volume ((· / 3) '' preCantorSet n) = (1 / 3 : ENNReal) * volume (preCantorSet n) := by
      have himg : ((· / 3) '' preCantorSet n) = ((3 : ℝ) * ·) ⁻¹' preCantorSet n := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy]; simpa [mul_div_cancel₀] using hx,
          fun hy => ⟨3 * y, hy, by ring⟩⟩
      rw [himg, Real.volume_preimage_mul_left (by norm_num)]
      norm_num [ENNReal.ofReal_div_of_pos]
    have h2 : volume ((fun x : ℝ => (2 + x) / 3) '' preCantorSet n) =
        (1 / 3 : ENNReal) * volume (preCantorSet n) := by
      have himg : ((fun x : ℝ => (2 + x) / 3) '' preCantorSet n) =
          ((3 : ℝ) * ·) ⁻¹' ((· + (-2 : ℝ)) ⁻¹' preCantorSet n) := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨x, hx, hxy⟩
          rw [← hxy]
          have : 3 * ((2 + x) / 3) + (-2) = x := by ring
          rwa [this]
        · intro hy
          exact ⟨3 * y + (-2), hy, by ring⟩
      rw [himg, Real.volume_preimage_mul_left (by norm_num), measure_preimage_add_right]
      norm_num [ENNReal.ofReal_div_of_pos]
    rw [h1, h2]
    calc
      (1 / 3 : ENNReal) * volume (preCantorSet n) + (1 / 3 : ENNReal) * volume (preCantorSet n)
        = (2 / 3 : ENNReal) * volume (preCantorSet n) := by
          rw [← add_mul]
          congr 1
          rw [ENNReal.div_eq_inv_mul, mul_one, ← two_mul, mul_comm, ← ENNReal.div_eq_inv_mul]
      _ ≤ (2 / 3 : ENNReal) * (2 / 3 : ENNReal) ^ n := by gcongr
      _ = (2 / 3 : ENNReal) ^ (n + 1) := by rw [pow_succ']

lemma volume_cantorSet : volume cantorSet = 0 := by
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have htend : Filter.Tendsto (fun n : ℕ => ((2 / 3 : ℝ) ^ n)) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hε_real : (0 : ℝ) < ε := by positivity
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε_real)).exists
  have hle : volume cantorSet ≤ (2 / 3 : ENNReal) ^ n :=
    (measure_mono (Set.iInter_subset preCantorSet n)).trans (volume_preCantorSet_le n)
  refine hle.trans ?_
  have : ((2 / 3 : ENNReal) ^ n) = ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
    rw [ENNReal.ofReal_pow (by positivity)]
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [this]
  exact (ENNReal.ofReal_le_ofReal hn.le).trans (by simp)

lemma exists_nonMeasurable_subset_cantorSet :
    ∃ S : Set ℝ, S ⊆ cantorSet ∧ ¬ MeasurableSet S := by
  by_contra! h
  have hle : #(Set cantorSet) ≤ #{t : Set ℝ | MeasurableSet t} := by
    refine Cardinal.mk_le_of_injective (f := fun A : Set cantorSet =>
      ⟨((↑) : cantorSet → ℝ) '' A, h _ (Subtype.coe_image_subset cantorSet A)⟩) ?_
    intro A B hAB
    have hAB' : ((↑) : cantorSet → ℝ) '' A = ((↑) : cantorSet → ℝ) '' B := congrArg Subtype.val hAB
    exact Subtype.coe_injective.image_injective hAB'
  have hcantor_card : #cantorSet = 𝔠 := by
    rw [Cardinal.mk_congr cantorSetEquivNatToBool, Cardinal.mk_pi, Cardinal.prod_const,
      Cardinal.mk_fintype, Cardinal.mk_denumerable]
    simp only [lift_aleph0, Cardinal.lift_ofNat, Fintype.card_bool, Nat.cast_ofNat]
    exact Cardinal.two_power_aleph0
  have hset_cantor : #(Set cantorSet) = 2 ^ 𝔠 := by
    rw [Cardinal.mk_set, hcantor_card]
  have hmeas_le : #{t : Set ℝ | MeasurableSet t} ≤ 𝔠 := by
    have hcard := MeasurableSpace.cardinal_measurableSet_le_continuum (s := countableBasis ℝ)
      ((countable_countableBasis ℝ).le_aleph0.trans aleph0_le_continuum)
    rwa [← (isBasis_countableBasis ℝ).borel_eq_generateFrom, ← BorelSpace.measurable_eq (α := ℝ)] at hcard
  have hcontr : (2 : Cardinal) ^ 𝔠 ≤ 𝔠 := by
    calc
      (2 : Cardinal) ^ 𝔠 = #(Set cantorSet) := hset_cantor.symm
      _ ≤ #{t : Set ℝ | MeasurableSet t} := hle
      _ ≤ 𝔠 := hmeas_le
  exact not_le_of_gt (Cardinal.cantor 𝔠) hcontr

end Counterexample_mo_168970

open OMA.S_mo_168970 in
open Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168970.main) := by
  intro hmain
  obtain ⟨S, hS_sub, hS_nonmeas⟩ := Counterexample_mo_168970.exists_nonMeasurable_subset_cantorSet
  let γ : Measure ℝ := gaussianReal (0 : ℝ) 1
  let Ω : Type := NullMeasurableSpace ℝ γ
  let P : Measure Ω := γ.completion
  have : IsProbabilityMeasure P := ⟨show γ Set.univ = 1 from measure_univ⟩
  let toReal : Ω → ℝ := fun ω => ω
  let W : ℝ → Ω → ℝ := fun h ω =>
    if toReal ω - h ∈ S then h * toReal ω + 1 else h * toReal ω
  have hP_complete : P.IsComplete := Measure.completion.isComplete γ
  have hW_ae : ∀ h : ℝ, W h =ᵐ[P] fun ω : Ω => h * toReal ω := by
    intro h
    have hnull_pre : γ ((fun x : ℝ => x - h) ⁻¹' cantorSet) = 0 := by
      apply gaussianReal_absolutelyContinuous 0 one_ne_zero
      have hpre : ((fun x : ℝ => x - h) ⁻¹' cantorSet) = (· + (-h)) ⁻¹' cantorSet := by
        ext x; simp [sub_eq_add_neg]
      rw [hpre, measure_preimage_add_right]
      exact Counterexample_mo_168970.volume_cantorSet
    have hnull : P {ω : Ω | W h ω ≠ h * toReal ω} = 0 := by
      refine le_antisymm ?_ bot_le
      calc
        P {ω : Ω | W h ω ≠ h * toReal ω}
          ≤ P {ω : Ω | toReal ω - h ∈ cantorSet} := by
            refine measure_mono fun ω hω => ?_
            simp only [Set.mem_ofPred_eq] at hω ⊢
            dsimp only [W] at hω
            split_ifs at hω with hs
            · exact hS_sub hs
            · exact False.elim (hω rfl)
        _ = γ ((fun x : ℝ => x - h) ⁻¹' cantorSet) := rfl
        _ = 0 := hnull_pre
    exact ae_iff.2 (by simpa [ne_eq] using hnull)
  have hW_meas : ∀ h : ℝ, Measurable (W h) := by
    intro h
    have hid : @Measurable Ω ℝ _ _ toReal :=
      (measurable_id : Measurable (id : ℝ → ℝ)).nullMeasurable.measurable'
    exact (hid.const_mul h).congr_ae (hW_ae h).symm
  have hW_law : ∀ (n : ℕ) (h : Fin n → ℝ) (a : Fin n → ℝ),
      Measure.map (fun ω => ∑ i, a i * W (h i) ω) P
        = gaussianReal 0 (‖∑ i, a i • h i‖₊ ^ 2) := by
    intro n h a
    have hsum_ae : (fun ω : Ω => ∑ i, a i * W (h i) ω) =ᵐ[P]
        fun ω : Ω => (∑ i, a i * h i) * toReal ω := by
      have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, W (h i) ω = h i * toReal ω :=
        ae_all_iff.2 (fun i => hW_ae (h i))
      filter_upwards [hall] with ω hω
      simp_rw [hω, ← mul_assoc, ← Finset.sum_mul]
    rw [Measure.map_congr hsum_ae]
    let c : ℝ := ∑ i, a i * h i
    have hmap : Measure.map (fun ω : Ω => c * toReal ω) P = γ.map (c * ·) := by
      ext s hs
      have hmeas_c : @Measurable Ω ℝ _ _ (fun ω : Ω => c * toReal ω) :=
        ((measurable_id : Measurable (id : ℝ → ℝ)).nullMeasurable.measurable').const_mul c
      have hmeas_cr : Measurable (fun x : ℝ => c * x) := by fun_prop
      rw [Measure.map_apply hmeas_c hs, Measure.map_apply hmeas_cr hs]
      rfl
    rw [hmap, gaussianReal_map_const_mul c, mul_zero]
    congr 1
    ext
    simp [c, smul_eq_mul, sq_abs]
  have hae : ∀ᵐ ω ∂P, Measurable (fun h => W h ω) :=
    hmain ℝ Ω P W hP_complete hW_meas hW_law
  have hnever : ∀ ω : Ω, ¬ Measurable (fun h => W h ω) := by
    intro ω hm
    have hdiff : Measurable (fun h : ℝ => W h ω - h * toReal ω) :=
      hm.sub (measurable_id.mul_const (toReal ω))
    have hpre1 : MeasurableSet ((fun h : ℝ => toReal ω - h) ⁻¹' S) := by
      have heq : ((fun h : ℝ => toReal ω - h) ⁻¹' S) =
          (fun h : ℝ => W h ω - h * toReal ω) ⁻¹' {1} := by
        ext h
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        dsimp only [W]
        split_ifs with hs <;> simp [hs]
      rw [heq]
      exact hdiff (MeasurableSet.singleton 1)
    have hS : MeasurableSet S := by
      have heq : S = (fun x : ℝ => toReal ω - x) ⁻¹' ((fun h : ℝ => toReal ω - h) ⁻¹' S) := by
        ext x; simp
      rw [heq]
      exact (continuous_const.sub continuous_id).measurable hpre1
    exact hS_nonmeas hS
  have hzero : P {ω : Ω | ¬ Measurable (fun h => W h ω)} = 0 := ae_iff.1 hae
  have huniv : {ω : Ω | ¬ Measurable (fun h => W h ω)} = Set.univ := Set.eq_univ_of_forall hnever
  rw [huniv, measure_univ] at hzero
  exact one_ne_zero hzero
