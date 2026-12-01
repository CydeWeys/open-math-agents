import OMAStatements.S_mo_224397

/-!
# Cartesian square root of a measure preserving action

Source: https://mathoverflow.net/questions/224397
-/

namespace OMA.P_mo_224397

open MeasureTheory ProbabilityTheory OMA.S_mo_224397

universe u v

private lemma preservesMeasure_chart {G : Type v} {W X : Type u} [Group G]
    [MeasurableSpace W] [MeasurableSpace X] [MulAction G W] [MulAction G X]
    {ρ : Measure W} {ν : Measure X} {i : W → X}
    (hi : IsConullChart (G := G) ρ ν i) (hν : PreservesMeasure (G := G) ν) :
    PreservesMeasure (G := G) ρ := by
  intro g
  rcases hi with ⟨hi_emb, hi_mp, hi_eqv⟩
  have hg_meas : Measurable (fun w : W => g • w) := by
    rw [← hi_emb.measurable_comp_iff]
    have hfun : i ∘ (fun w : W => g • w) = (fun x : X => g • x) ∘ i := funext (hi_eqv g)
    rw [hfun]
    exact (hν g).measurable.comp hi_emb.measurable
  refine ⟨hg_meas, ?_⟩
  ext A hA
  rw [Measure.map_apply hg_meas hA]
  have hiA : MeasurableSet (i '' A) := hi_emb.measurableSet_image' hA
  have hpre : (fun w : W => g • w) ⁻¹' A = i ⁻¹' ((fun x : X => g • x) ⁻¹' (i '' A)) := by
    ext w
    simp only [Set.mem_preimage]
    rw [← hi_eqv g w, hi_emb.injective.mem_set_image]
  rw [hpre, hi_mp.measure_preimage ((hν g).measurable hiA).nullMeasurableSet,
    (hν g).measure_preimage hiA.nullMeasurableSet, ← hi_mp.measure_preimage hiA.nullMeasurableSet,
    hi_emb.injective.preimage_image]

private lemma mp_forward_imp {G : Type v} [Group G] {X : Type u} [MeasurableSpace X]
    [MulAction G X] (ν : Measure X) [IsProbabilityMeasure ν] (hν : PreservesMeasure (G := G) ν)
    (hroot : HasCartesianRoot (G := G) ν) :
    HasIndependentFlip (G := G) ν := by
  classical
  rcases hroot with ⟨Y, mY, aY, μ, hμ_prob, hμ_pres, W, mW, aW, ρ, i, f, hi, hf⟩
  rcases hi with ⟨hi_emb, hi_mp, hi_eqv⟩
  rcases hf with ⟨hf_emb, hf_mp, hf_eqv⟩
  have : IsProbabilityMeasure ρ :=
    ⟨by
      rw [← Set.preimage_univ (f := i), ← Measure.map_apply hi_emb.measurable MeasurableSet.univ,
        hi_mp.map_eq, measure_univ]⟩
  let S : Set (Y × Y) := Set.range f
  have hS_meas : MeasurableSet S := hf_emb.measurableSet_range
  let Wset : Set W := f ⁻¹' (Prod.swap ⁻¹' S)
  have hWset_meas : MeasurableSet Wset := hS_meas.preimage measurable_swap |>.preimage hf_emb.measurable
  have hS_measure : (μ.prod μ) S = 1 := by
    rw [← hf_mp.measure_preimage hS_meas.nullMeasurableSet]
    have hpre : f ⁻¹' S = Set.univ := Set.ext fun w => by simp [S]
    rw [hpre, measure_univ]
  have hswapS_measure : (μ.prod μ) (Prod.swap ⁻¹' S) = 1 := by
    rw [Measure.measurePreserving_swap.measure_preimage hS_meas.nullMeasurableSet, hS_measure]
  have hWset_compl : ρ (Wsetᶜ) = 0 := by
    change ρ ((f ⁻¹' (Prod.swap ⁻¹' S))ᶜ) = 0
    rw [← Set.preimage_compl,
      hf_mp.measure_preimage (hS_meas.preimage measurable_swap).compl.nullMeasurableSet]
    have hcomp := measure_compl (hS_meas.preimage measurable_swap) (measure_ne_top (μ.prod μ) _)
    rw [hswapS_measure, measure_univ] at hcomp
    simpa using hcomp
  have hswap_smul : ∀ (g : G) (p : Y × Y), (g • p).swap = g • p.swap := fun _ _ => rfl
  let hWset_sub : SubMulAction G W :=
    { carrier := Wset
      smul_mem' := fun g w hw => by
        rcases hw with ⟨w', hw'⟩
        refine ⟨g • w', ?_⟩
        rw [hf_eqv g w', hw', ← hswap_smul g (f w), ← hf_eqv g w] }
  let W' : Type u := hWset_sub
  let mW' : MeasurableSpace W' := Subtype.instMeasurableSpace
  let aW' : MulAction G W' := hWset_sub.mulAction
  let ρ' : Measure W' := ρ.comap Subtype.val
  have hsub_emb : MeasurableEmbedding (Subtype.val : W' → W) :=
    MeasurableEmbedding.subtype_coe hWset_meas
  have hsub_mp : MeasurePreserving (Subtype.val : W' → W) ρ' ρ := by
    refine ⟨measurable_subtype_coe, ?_⟩
    dsimp only [ρ']
    rw [hsub_emb.map_comap]
    have hrange : Set.range (Subtype.val : W' → W) = Wset := by
      ext w
      exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
    rw [hrange]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hWset_compl)
  let i' : W' → X := i ∘ Subtype.val
  have hi' : IsConullChart (G := G) ρ' ν i' :=
    ⟨hi_emb.comp hsub_emb, hi_mp.comp hsub_mp, fun g w => hi_eqv g w.1⟩
  let f' : W' → Y × Y := f ∘ Subtype.val
  have hf'_emb : MeasurableEmbedding f' := hf_emb.comp hsub_emb
  have hf'_mp : MeasurePreserving f' ρ' (μ.prod μ) := hf_mp.comp hsub_mp
  have hf'_eqv : ∀ (g : G) (w : W'), f' (g • w) = g • f' w := fun g w => hf_eqv g w.1
  let s : W' → W' := fun w =>
    ⟨Classical.choose w.2, by
      refine ⟨w.1, ?_⟩
      rw [Classical.choose_spec w.2, Prod.swap_swap]⟩
  have hfs : ∀ w : W', f' (s w) = (f' w).swap := fun w => Classical.choose_spec w.2
  have hs_inv : Function.Involutive s := by
    intro w
    apply hf'_emb.injective
    rw [hfs (s w), hfs w, Prod.swap_swap]
  have hs_eqv : ∀ (g : G) (w : W'), s (g • w) = g • s w := by
    intro g w
    apply hf'_emb.injective
    rw [hfs (g • w), hf'_eqv g w, hswap_smul g (f' w), ← hfs w, ← hf'_eqv g (s w)]
  have hs_meas : Measurable s := by
    rw [← hf'_emb.measurable_comp_iff]
    have hcomp : f' ∘ s = Prod.swap ∘ f' := funext hfs
    rw [hcomp]
    exact measurable_swap.comp hf'_emb.measurable
  have hs_mp : MeasurePreserving s ρ' ρ' := by
    refine ⟨hs_meas, ?_⟩
    ext A hA
    rw [Measure.map_apply hs_meas hA]
    have hfA : MeasurableSet (f' '' A) := hf'_emb.measurableSet_image' hA
    have hpre : s ⁻¹' A = f' ⁻¹' (Prod.swap ⁻¹' (f' '' A)) := by
      ext w
      simp only [Set.mem_preimage]
      rw [← hfs w, hf'_emb.injective.mem_set_image]
    rw [hpre, hf'_mp.measure_preimage (hfA.preimage measurable_swap).nullMeasurableSet,
      Measure.measurePreserving_swap.measure_preimage hfA.nullMeasurableSet,
      ← hf'_mp.measure_preimage hfA.nullMeasurableSet, hf'_emb.injective.preimage_image]
  let r : Setoid W' :=
    { r := fun w₁ w₂ => (f' w₁).1 = (f' w₂).1
      iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ }
  have hr : ∀ (g : G) ⦃x y : W'⦄, r x y → r (g • x) (g • y) := by
    intro g x y hxy
    change (f' (g • x)).1 = (f' (g • y)).1
    rw [hf'_eqv g x, hf'_eqv g y]
    exact congrArg (g • ·) hxy
  let qbar : Quotient r → Y := Quotient.lift (fun w => (f' w).1) (fun _ _ h => h)
  have hqbar_inj : Function.Injective qbar := by
    intro a b hab
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y => exact Quotient.sound hab
  let mQ : MeasurableSpace (Quotient r) := MeasurableSpace.comap qbar mY
  let _ := mQ
  let q : W' → Quotient r := Quotient.mk r
  have hqbar_meas : Measurable qbar := measurable_iff_comap_le.mpr le_rfl
  have hq_meas : Measurable q := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_comp]
    exact (measurable_fst.comp hf'_emb.measurable).comap_le
  have hqt_meas : ∀ g : G, Measurable (quotientTranslate r hr g) := by
    intro g
    rw [measurable_iff_comap_le]
    intro A hA
    change MeasurableSet[MeasurableSpace.comap qbar mY] A
    rw [MeasurableSpace.measurableSet_comap]
    rcases (MeasurableSpace.measurableSet_comap.mp hA) with ⟨B, hB, rfl⟩
    change MeasurableSet[MeasurableSpace.comap qbar mY] B at hB
    rcases (MeasurableSpace.measurableSet_comap.mp hB) with ⟨S', hS', rfl⟩
    refine ⟨(fun y : Y => g • y) ⁻¹' S', hS'.preimage (hμ_pres g).measurable, ?_⟩
    ext a
    induction a using Quotient.inductionOn with
    | h x =>
      simp only [Set.mem_preimage]
      change g • (f' x).1 ∈ S' ↔ (f' (g • x)).1 ∈ S'
      rw [hf'_eqv g x]
      rfl
  have hindep : IndepFun q (q ∘ s) ρ' := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    rw [MeasurableSpace.measurableSet_comap] at hA hB
    rcases hA with ⟨SA, hSA, rfl⟩
    rcases hB with ⟨SB, hSB, rfl⟩
    have hpreA : q ⁻¹' (qbar ⁻¹' SA) = f' ⁻¹' (SA ×ˢ Set.univ) := by
      ext w; simp [q, qbar]
    have hpreB : (q ∘ s) ⁻¹' (qbar ⁻¹' SB) = f' ⁻¹' (Set.univ ×ˢ SB) := by
      ext w; simp [q, qbar, hfs w]
    have hinter : q ⁻¹' (qbar ⁻¹' SA) ∩ (q ∘ s) ⁻¹' (qbar ⁻¹' SB) = f' ⁻¹' (SA ×ˢ SB) := by
      rw [hpreA, hpreB, ← Set.preimage_inter, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
    rw [hinter, hpreA, hpreB,
      hf'_mp.measure_preimage (hSA.prod MeasurableSet.univ).nullMeasurableSet,
      hf'_mp.measure_preimage (MeasurableSet.univ.prod hSB).nullMeasurableSet,
      hf'_mp.measure_preimage (hSA.prod hSB).nullMeasurableSet,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one, one_mul]
  have hpair_emb : MeasurableEmbedding (fun x : W' => (q x, q (s x))) := by
    have hpair_meas : Measurable (fun x : W' => (q x, q (s x))) :=
      hq_meas.prodMk (hq_meas.comp hs_meas)
    have hpair_inj : Function.Injective (fun x : W' => (q x, q (s x))) := by
      intro x y hxy
      apply hf'_emb.injective
      apply Prod.ext
      · exact congrArg qbar (congrArg Prod.fst hxy)
      · have h2 := congrArg qbar (congrArg Prod.snd hxy)
        change (f' (s x)).1 = (f' (s y)).1 at h2
        rwa [hfs x, hfs y] at h2
    refine ⟨hpair_inj, hpair_meas, ?_⟩
    intro A hA
    have hfA : MeasurableSet (f' '' A) := hf'_emb.measurableSet_image' hA
    have himg : (fun x : W' => (q x, q (s x))) '' A =
        (Prod.map qbar qbar) ⁻¹' (f' '' A) := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨x, hxA, hax⟩
        refine ⟨x, hxA, ?_⟩
        rw [← hax]
        apply Prod.ext <;> simp [q, qbar, hfs x]
      · rintro ⟨x, hxA, hfx⟩
        refine ⟨x, hxA, ?_⟩
        apply Prod.ext
        · apply hqbar_inj
          change (f' x).1 = qbar a
          exact congrArg Prod.fst hfx
        · apply hqbar_inj
          change (f' (s x)).1 = qbar b
          rw [hfs x]
          exact congrArg Prod.snd hfx
    rw [himg]
    exact hfA.preimage (hqbar_meas.prodMap hqbar_meas)
  exact ⟨W', mW', aW', ρ', i', hi', s, hs_inv, hs_mp, hs_eqv, r, hr, mQ,
    hq_meas, hqt_meas, hindep, hpair_emb⟩

private lemma mp_backward_imp {G : Type v} [Group G] {X : Type u} [MeasurableSpace X]
    [MulAction G X] (ν : Measure X) [IsProbabilityMeasure ν] (hν : PreservesMeasure (G := G) ν)
    (hflip : HasIndependentFlip (G := G) ν) :
    HasCartesianRoot (G := G) ν := by
  rcases hflip with ⟨W, mW, aW, ρ, i, hi, s, hs_inv, hs_mp, hs_eqv, r, hr, mQ,
    hq_meas, hqt_meas, hindep, hpair_emb⟩
  have : IsProbabilityMeasure ρ :=
    ⟨by
      rw [← Set.preimage_univ (f := i), ← Measure.map_apply hi.1.measurable MeasurableSet.univ,
        hi.2.1.map_eq, measure_univ]⟩
  have hρ_pres : PreservesMeasure (G := G) ρ := preservesMeasure_chart hi hν
  let q : W → Quotient r := Quotient.mk r
  let aQ : MulAction G (Quotient r) :=
    { smul := quotientTranslate r hr
      one_smul := fun x => by
        induction x using Quotient.inductionOn with
        | h w => exact Quotient.sound (by dsimp; rw [one_smul])
      mul_smul := fun g₁ g₂ x => by
        induction x using Quotient.inductionOn with
        | h w => exact Quotient.sound (by dsimp; rw [mul_smul]) }
  let _ := aQ
  let μ : Measure (Quotient r) := ρ.map q
  have hμ_prob : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hq_meas.aemeasurable
  have hμ_pres : PreservesMeasure (G := G) μ := by
    intro g
    refine ⟨hqt_meas g, ?_⟩
    change Measure.map (quotientTranslate r hr g) (Measure.map q ρ) = Measure.map q ρ
    rw [Measure.map_map (hqt_meas g) hq_meas]
    have hcomm : quotientTranslate r hr g ∘ q = q ∘ (fun w : W => g • w) := rfl
    rw [hcomm, ← Measure.map_map hq_meas (hρ_pres g).measurable, (hρ_pres g).map_eq]
  let f : W → Quotient r × Quotient r := fun w => (q w, q (s w))
  have hf_mp : MeasurePreserving f ρ (μ.prod μ) := by
    refine ⟨hpair_emb.measurable, ?_⟩
    have hmap_qs : ρ.map (q ∘ s) = μ := by
      rw [← Measure.map_map hq_meas hs_mp.measurable, hs_mp.map_eq]
    have hprod :=
      hindep.map_prod_eq_prod_map_map hq_meas.aemeasurable
        (hq_meas.comp hs_mp.measurable).aemeasurable
    rw [hmap_qs] at hprod
    exact hprod
  have hf_eqv : ∀ (g : G) (w : W), f (g • w) = g • f w := by
    intro g w
    apply Prod.ext
    · rfl
    · change q (s (g • w)) = quotientTranslate r hr g (q (s w))
      rw [hs_eqv g w]
      rfl
  exact ⟨Quotient r, mQ, aQ, μ, hμ_prob, hμ_pres, W, mW, aW, ρ, i, f, hi,
    ⟨hpair_emb, hf_mp, hf_eqv⟩⟩

end OMA.P_mo_224397

theorem OMA.solution : type_of% @OMA.S_mo_224397.main := by
  intro G _ _ X _ _ ν _ hν
  exact ⟨OMA.P_mo_224397.mp_forward_imp ν hν, OMA.P_mo_224397.mp_backward_imp ν hν⟩
