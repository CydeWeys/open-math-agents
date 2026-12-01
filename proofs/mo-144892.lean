import OMAStatements.S_mo_144892

open MeasureTheory OMA.S_mo_144892

namespace OMA.S_mo_144892.Disproof

private lemma compact_isGδ_countable_coords {A : Type} {X : A → Type}
    [∀ a, TopologicalSpace (X a)] [∀ a, DiscreteTopology (X a)]
    (K : Set (∀ a, X a)) (hK : IsCompact K) (hG : IsGδ K) :
    ∃ S : Set A, S.Countable ∧ ∀ x y : (∀ a, X a), (∀ a ∈ S, x a = y a) → (x ∈ K ↔ y ∈ K) := by
  obtain ⟨U, hU_open, hU_eq⟩ := hG.eq_iInter_nat
  have hcov : ∀ n : ℕ, ∃ (t : Finset (∀ a, X a)) (F : (∀ a, X a) → Finset A),
      K ⊆ (⋃ x ∈ t, {y | ∀ a ∈ F x, y a = x a}) ∧
      (⋃ x ∈ t, {y | ∀ a ∈ F x, y a = x a}) ⊆ U n := by
    intro n
    classical
    have hpt : ∀ x : (∀ a, X a), x ∈ K →
        ∃ F : Finset A, {y : (∀ a, X a) | ∀ a ∈ F, y a = x a} ⊆ U n := by
      intro x hx
      have hxU : x ∈ U n := Set.mem_iInter.mp (hU_eq ▸ hx) n
      obtain ⟨I, u, hIu_prop, hIu⟩ := isOpen_pi_iff.mp (hU_open n) x hxU
      refine ⟨I, fun y hy => hIu fun a ha => ?_⟩
      rw [hy a (Finset.mem_coe.mp ha)]
      exact (hIu_prop a (Finset.mem_coe.mp ha)).2
    choose F hF using fun x (hx : x ∈ K) => hpt x hx
    let V : (∀ a, X a) → Set (∀ a, X a) := fun x =>
      if hx : x ∈ K then {y | ∀ a ∈ F x hx, y a = x a} else ∅
    have hV_open : ∀ x, IsOpen (V x) := by
      intro x
      by_cases hx : x ∈ K
      · simp only [V, dif_pos hx]
        have heq : {y : ∀ a, X a | ∀ a ∈ F x hx, y a = x a} =
            ⋂ a ∈ F x hx, (fun y : ∀ a, X a => y a) ⁻¹' {x a} := by
          ext y; simp
        rw [heq]
        exact isOpen_biInter_finset fun a _ =>
          (continuous_apply a).isOpen_preimage _ (isOpen_discrete {x a})
      · simp only [V, dif_neg hx]
        exact isOpen_empty
    have hK_sub : K ⊆ ⋃ x ∈ K, V x := by
      intro x hx
      refine Set.mem_biUnion hx ?_
      simp only [V, dif_pos hx]
      exact fun _ _ => rfl
    obtain ⟨t, htK, htfin, hKt⟩ := hK.elim_finite_subcover_image (fun x _ => hV_open x) hK_sub
    refine ⟨htfin.toFinset, fun x => if hx : x ∈ K then F x hx else ∅, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (hKt hy)
      have hxK : x ∈ K := htK hxt
      simp only [V, dif_pos hxK, Set.mem_ofPred_eq] at hyx
      refine Set.mem_iUnion₂.mpr ⟨x, htfin.mem_toFinset.mpr hxt, ?_⟩
      simpa [dif_pos hxK] using hyx
    · intro y hy
      obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp hy
      have hxK : x ∈ K := htK (htfin.mem_toFinset.mp hxt)
      simp only [Set.mem_ofPred_eq, dif_pos hxK] at hyx
      exact hF x hxK hyx
  choose t F ht_sup ht_sub using hcov
  refine ⟨⋃ n : ℕ, (⋃ x ∈ t n, (F n x : Set A)), ?_, ?_⟩
  · exact Set.countable_iUnion fun n =>
      (t n).countable_toSet.biUnion fun x _ => (F n x).countable_toSet
  · intro x y hxy
    have hW : ∀ n, x ∈ (⋃ z ∈ t n, {w : ∀ a, X a | ∀ a ∈ F n z, w a = z a}) ↔
        y ∈ (⋃ z ∈ t n, {w : ∀ a, X a | ∀ a ∈ F n z, w a = z a}) := by
      intro n
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor <;> rintro ⟨z, hzt, hz⟩ <;> refine ⟨z, hzt, fun a ha => ?_⟩
      · rw [← hxy a (Set.mem_iUnion.mpr ⟨n, Set.mem_biUnion hzt ha⟩), hz a ha]
      · rw [hxy a (Set.mem_iUnion.mpr ⟨n, Set.mem_biUnion hzt ha⟩), hz a ha]
    constructor <;> intro hx
    · rw [hU_eq, Set.mem_iInter]
      intro n
      exact ht_sub n ((hW n).mp (ht_sup n hx))
    · rw [hU_eq, Set.mem_iInter]
      intro n
      exact ht_sub n ((hW n).mpr (ht_sup n hx))

end OMA.S_mo_144892.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144892.main) := by
  intro hmain
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have : ContinuousAdd (ZMod 2) := ⟨continuous_of_discreteTopology⟩
  have : ContinuousNeg (ZMod 2) := ⟨continuous_of_discreteTopology⟩
  have : IsTopologicalAddGroup (ZMod 2) := ⟨⟩
  let : MeasurableSpace (ZMod 2) := borel (ZMod 2)
  have : BorelSpace (ZMod 2) := ⟨rfl⟩
  let K₀2 : TopologicalSpace.PositiveCompacts (ZMod 2) := ⊤
  let μ0 : Measure (ZMod 2) := Measure.addHaarMeasure K₀2
  have hμ0_prob : IsProbabilityMeasure μ0 := by
    constructor
    change μ0 (K₀2 : Set (ZMod 2)) = 1
    exact Measure.addHaarMeasure_self
  have hμ0_half : ∀ c : ZMod 2, μ0 {c} = (1 / 2 : ENNReal) := by
    have h01 : μ0 {0} = μ0 {1} := by
      have hpre : (fun x : ZMod 2 => (1 : ZMod 2) + x) ⁻¹' {1} = {0} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact add_eq_left
      rw [← hpre, MeasureTheory.measure_preimage_add μ0 1 {1}]
    have hsum : μ0 {0} + μ0 {1} = 1 := by
      have huniv : ({0} ∪ {1} : Set (ZMod 2)) = Set.univ := by
        ext x
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        fin_cases x
        · left; rfl
        · right; rfl
      have hdisj : Disjoint ({0} : Set (ZMod 2)) {1} := by simp
      rw [← measure_union hdisj (MeasurableSet.singleton 1), huniv, hμ0_prob.measure_univ]
    intro c
    have hval : μ0 {0} = (1 / 2 : ENNReal) := by
      rw [← h01, ← two_mul] at hsum
      have := congrArg (fun x : ENNReal => (1 / 2 : ENNReal) * x) hsum
      simpa [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ENNReal) ≠ 0)
        (by norm_num : (2 : ENNReal) ≠ ⊤)] using this
    fin_cases c
    · exact hval
    · exact h01 ▸ hval
  let μ : ℝ → Measure (ZMod 2) := fun _ => μ0
  have hμ_unif : ∀ a : ℝ, UnifRegular (μ a) := by
    intro a
    refine ⟨Set.univ, Set.countable_univ, ?_, ?_⟩
    · intro K _
      exact ⟨Set.toFinite K |>.isCompact, (isOpen_discrete K).isGδ⟩
    · intro U _
      refine le_antisymm ?_ ?_
      · exact le_iSup₂_of_le U trivial (le_iSup_of_le subset_rfl le_rfl)
      · exact iSup₂_le fun K _ => iSup_le fun hKU => measure_mono hKU
  let : MeasurableSpace (ℝ → ZMod 2) := borel (ℝ → ZMod 2)
  have : BorelSpace (ℝ → ZMod 2) := ⟨rfl⟩
  let K₀G : TopologicalSpace.PositiveCompacts (ℝ → ZMod 2) := ⊤
  let ν : Measure (ℝ → ZMod 2) := Measure.addHaarMeasure K₀G
  have : IsProbabilityMeasure ν := by
    constructor
    change ν (K₀G : Set (ℝ → ZMod 2)) = 1
    exact Measure.addHaarMeasure_self
  have hν_prod : IsProductMeasure μ ν := by
    intro F B _
    let C : (F → ZMod 2) → Set (ℝ → ZMod 2) :=
      fun v => {f | ∀ a (ha : a ∈ F), f a = v ⟨a, ha⟩}
    have hC_meas : ∀ v, MeasurableSet (C v) := by
      intro v
      have hopen : IsOpen (C v) := by
        have heq : C v = ⋂ a : F, (fun f : ℝ → ZMod 2 => f a.1) ⁻¹' {v a} := by
          ext f; simp [C]
        rw [heq]
        exact isOpen_iInter_of_finite fun a =>
          (continuous_apply a.1).isOpen_preimage _ (isOpen_discrete {v a})
      exact hopen.measurableSet
    have hC_eq : ∀ v : F → ZMod 2, ν (C v) = ν (C 0) := by
      intro v
      let gv : ℝ → ZMod 2 := fun a => if ha : a ∈ F then v ⟨a, ha⟩ else 0
      have hpre : (fun f : ℝ → ZMod 2 => -gv + f) ⁻¹' C 0 = C v := by
        ext f
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, C,
          gv]
        constructor <;> intro h a ha
        · have h1 := h a ha
          rw [dif_pos ha, neg_add_eq_zero] at h1
          exact h1.symm
        · rw [dif_pos ha, h a ha, neg_add_cancel]
      rw [← hpre, MeasureTheory.measure_preimage_add ν (-gv) (C 0)]
    have hC_disj : Pairwise fun v w : F → ZMod 2 => Disjoint (C v) (C w) := by
      intro v w hvw
      rw [Set.disjoint_left]
      intro f hfv hfw
      apply hvw
      ext a
      rw [← hfv a.1 a.2, hfw a.1 a.2]
    have hC_univ : (⋃ v : F → ZMod 2, C v) = Set.univ := by
      ext f
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_univ, iff_true, C]
      exact ⟨fun a => f a.1, fun _ _ => rfl⟩
    have hsum_univ : ν Set.univ = ∑ v : F → ZMod 2, ν (C v) := by
      rw [← hC_univ, measure_iUnion hC_disj hC_meas, tsum_fintype]
    have hC0 : ν (C 0) = (1 / 2 : ENNReal) ^ F.card := by
      rw [measure_univ] at hsum_univ
      simp_rw [hC_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_univ
      have hne0 : ((2 : ENNReal) ^ F.card) ≠ 0 := by positivity
      have hneTop : ((2 : ENNReal) ^ F.card) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      have hmul := congrArg (fun x : ENNReal => ((2 : ENNReal) ^ F.card)⁻¹ * x) hsum_univ.symm
      rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hneTop, one_mul, mul_one] at hmul
      rw [hmul, ENNReal.inv_pow, one_div]
    classical
    let S_F : Finset (F → ZMod 2) := Finset.univ.filter (fun v => ∀ a : F, v a ∈ B a.1)
    have hpi_eq : ((F : Set ℝ).pi B) = ⋃ v ∈ S_F, C v := by
      ext f
      simp only [Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_ofPred_eq, exists_prop, S_F, C]
      constructor
      · intro hf
        refine ⟨fun a => f a.1, fun a => hf a.1 a.2, fun _ _ => rfl⟩
      · rintro ⟨v, hvB, hfv⟩ a ha
        rw [hfv a ha]
        exact hvB ⟨a, ha⟩
    rw [hpi_eq, measure_biUnion_finset (fun v _ w _ hvw => hC_disj hvw) (fun v _ => hC_meas v)]
    simp_rw [hC_eq, hC0]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard : S_F.card = ∏ a ∈ F, (Finset.univ.filter (· ∈ B a)).card := by
      have h1 : S_F.card = Fintype.card {v : F → ZMod 2 // ∀ a : F, v a ∈ B a.1} :=
        (Fintype.card_subtype (fun v : F → ZMod 2 => ∀ a : F, v a ∈ B a.1)).symm
      rw [h1]
      have hequiv : {v : F → ZMod 2 // ∀ a : F, v a ∈ B a.1} ≃ ∀ a : F, {x : ZMod 2 // x ∈ B a.1} :=
        ⟨fun v a => ⟨v.1 a, v.2 a⟩, fun v => ⟨fun a => (v a).1, fun a => (v a).2⟩,
          fun _ => rfl, fun _ => rfl⟩
      rw [Fintype.card_congr hequiv, Fintype.card_pi]
      simp_rw [Fintype.card_subtype]
      exact Finset.prod_coe_sort F (fun a => (Finset.univ.filter (· ∈ B a)).card)
    rw [hcard, Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hBa : B a = ⋃ x ∈ Finset.univ.filter (· ∈ B a), ({x} : Set (ZMod 2)) := by
      ext x; simp
    conv_rhs => rw [hBa]
    rw [measure_biUnion_finset (fun x _ y _ hxy => by simp [hxy])
      (fun x _ => MeasurableSet.singleton x)]
    simp_rw [show ∀ x : ZMod 2, μ a {x} = (1 / 2 : ENNReal) from hμ0_half]
    simp [one_div]
  have hunif_G := hmain ℝ (fun _ => ZMod 2) μ (fun a => ⟨hμ0_prob, inferInstance, hμ_unif a⟩)
    ν inferInstance inferInstance hν_prod
  obtain ⟨𝒜, h𝒜_count, h𝒜_prop, h𝒜_sup⟩ := hunif_G
  choose S hS_count hS_dep using fun K (hK : K ∈ 𝒜) =>
    OMA.S_mo_144892.Disproof.compact_isGδ_countable_coords K (h𝒜_prop K hK).1 (h𝒜_prop K hK).2
  let Sall : Set ℝ := ⋃ K ∈ 𝒜, ⋃ hK : K ∈ 𝒜, S K hK
  have hSall_count : Sall.Countable :=
    h𝒜_count.biUnion fun K hK => Set.countable_iUnion fun hK' => hS_count K hK'
  have hne_univ : Sall ≠ Set.univ := fun h =>
    not_countable (α := ℝ) (Set.countable_univ_iff.mp (h ▸ hSall_count))
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ ∉ Sall := by
    by_contra! hall
    exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
  let U : Set (ℝ → ZMod 2) := {y | y a₀ = 1}
  have hU_open : IsOpen U := (continuous_apply a₀).isOpen_preimage {1} (isOpen_discrete {1})
  have hνU : ν U = (1 / 2 : ENNReal) := by
    have hU_pi : U = (({a₀} : Finset ℝ) : Set ℝ).pi (fun _ => {1}) := by
      ext y; simp [U]
    rw [hU_pi, hν_prod {a₀} (fun _ => {1}) (fun _ _ => MeasurableSet.singleton 1)]
    simpa [one_div] using hμ0_half 1
  have hsup0 : (⨆ K ∈ 𝒜, ⨆ (_ : K ⊆ U), ν K) = 0 := by
    refine le_antisymm (iSup₂_le fun K hK => iSup_le fun hKU => ?_) (zero_le)
    have hK_empty : K = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hyK
      let y' : ℝ → ZMod 2 := Function.update y a₀ 0
      have hagree : ∀ a ∈ S K hK, y' a = y a := by
        intro a haS
        apply Function.update_of_ne
        rintro rfl
        exact ha₀ (Set.mem_biUnion hK (Set.mem_iUnion.mpr ⟨hK, haS⟩))
      have hy'K : y' ∈ K := (hS_dep K hK y' y hagree).mpr hyK
      have hy'U : y' ∈ U := hKU hy'K
      simp [U, y'] at hy'U
    rw [hK_empty, measure_empty]
  have heq := h𝒜_sup U hU_open
  rw [hνU, hsup0] at heq
  norm_num at heq
