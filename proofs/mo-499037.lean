import OMAStatements.S_mo_499037

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal Classical

namespace OMA.P_mo_499037

private noncomputable def g₀ (x : ℝ) : ℝ≥0∞ :=
  if 0 < x then exponentialPDF 1 x else 0

private noncomputable def G₀ : Measure ℝ := volume.withDensity g₀

private lemma measurable_g₀ : Measurable g₀ :=
  Measurable.ite measurableSet_Ioi (measurable_exponentialPDFReal 1).ennreal_ofReal measurable_const

private lemma G₀_eq_exp : G₀ = expMeasure 1 := by
  rw [G₀, expMeasure, gammaMeasure]
  refine withDensity_congr_ae (ae_iff.mpr (measure_mono_null (fun x hx => ?_)
    (by simp : volume ({0} : Set ℝ) = 0)))
  by_contra h0
  rcases lt_or_gt_of_ne h0 with h | h
  · apply hx; simp [g₀, not_lt.mpr h.le, gammaPDF_of_neg h]
  · apply hx; simp only [g₀, h, ↓reduceIte]; rfl

private lemma G₀_Ioo_ge (δ : ℝ) (hδ : 0 < δ) :
    ENNReal.ofReal (1 - Real.exp (-(δ / 2))) ≤ G₀ (Set.Ioo 0 δ) := by
  refine le_trans ?_ (measure_mono fun x (hx : x ∈ Set.Ioc 0 (δ / 2)) => ⟨hx.1, hx.2.trans_lt (half_lt_self hδ)⟩)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [G₀_eq_exp]
  have h0 : expMeasure 1 (Set.Iic 0) = 0 := by
    have hc := cdf_expMeasure_eq zero_lt_one 0
    simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero, sub_self, cdf_eq_real,
      measureReal_def, ENNReal.toReal_eq_zero_iff] at hc
    exact hc.resolve_right (measure_ne_top _ _)
  have hdiff : Set.Iic (δ / 2) \ Set.Iic 0 = Set.Ioc 0 (δ / 2) := by ext x; simp [Set.mem_Ioc]
  rw [← hdiff, measure_sdiff (Set.Iic_subset_Iic.mpr (by positivity))
    measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _), h0, tsub_zero]
  have hc := cdf_expMeasure_eq zero_lt_one (δ / 2)
  rw [if_pos (by positivity), one_mul, cdf_eq_real, measureReal_def] at hc
  rw [← hc, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private noncomputable def L₀ : Measure ℕ :=
  Measure.sum fun m : ℕ => (2⁻¹ : ℝ≥0∞) ^ (m + 1) • Measure.dirac (8 ^ (m + 1))

private lemma isProb_L₀ : IsProbabilityMeasure L₀ := by
  refine ⟨?_⟩
  rw [L₀, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one]
  calc ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + 1)
      = ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ m := by congr 1 with m; rw [pow_succ']
    _ = (2⁻¹ : ℝ≥0∞) * (1 - 2⁻¹)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = 1 := by rw [show (1 - 2⁻¹ : ℝ≥0∞) = 2⁻¹ by norm_num, inv_inv]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma L₀_tail_tendsto :
    Tendsto (fun j : ℕ => (L₀ (Set.Ioi j)).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  refine ⟨8 ^ k, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have hfin : ∀ N : ℕ, ∑ m ∈ Finset.Ico k N, (2⁻¹ : ℝ≥0∞) ^ (m + 1) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro N
    have hsum : ∑ m ∈ Finset.Ico k N, (2⁻¹ : ℝ≥0∞) ^ (m + 1) ≤
        ∑ m ∈ Finset.range N, (2⁻¹ : ℝ≥0∞) ^ (k + m + 1) := by
      rcases le_or_gt N k with hNk | hkN
      · simp [Finset.Ico_eq_empty_of_le hNk]
      · rw [Finset.sum_Ico_eq_sum_range]
        refine (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le N k))).trans' ?_
        exact Finset.sum_le_sum fun m _ => le_rfl
    refine hsum.trans ?_
    calc ∑ m ∈ Finset.range N, (2⁻¹ : ℝ≥0∞) ^ (k + m + 1)
        = (2⁻¹ : ℝ≥0∞) ^ k * ∑ m ∈ Finset.range N, (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; rw [pow_add, pow_add, pow_one]; ring
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ k * ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ m := by gcongr; exact ENNReal.sum_le_tsum _
      _ = (2⁻¹ : ℝ≥0∞) ^ k := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, show (1 - 2⁻¹ : ℝ≥0∞) = 2⁻¹ by norm_num, inv_inv,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hle : L₀ (Set.Ioi j) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    rw [L₀, Measure.sum_apply _ measurableSet_Ioi, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    let N := (s.sup id) + k + 1
    have hs_sub : ∀ m ∈ s, j < 8 ^ (m + 1) → m ∈ Finset.Ico k N := fun m hm hlt => by
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · by_contra hmk; push Not at hmk
        exact absurd (hlt.trans_le ((Nat.pow_le_pow_right (by norm_num) hmk).trans hj)) (lt_irrefl _)
      · have := Finset.le_sup (f := id) hm; dsimp at this; omega
    calc ∑ m ∈ s, ((2⁻¹ : ℝ≥0∞) ^ (m + 1) • Measure.dirac (8 ^ (m + 1))) (Set.Ioi j)
        ≤ ∑ m ∈ s.filter (fun m => j < 8 ^ (m + 1)), (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
          rw [Finset.sum_filter]; refine Finset.sum_le_sum fun m _ => ?_
          by_cases hm : j < 8 ^ (m + 1) <;> simp [hm]
      _ ≤ ∑ m ∈ Finset.Ico k N, (2⁻¹ : ℝ≥0∞) ^ (m + 1) :=
          Finset.sum_le_sum_of_subset fun m hm => by rw [Finset.mem_filter] at hm; exact hs_sub m hm.1 hm.2
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ k := hfin N
  have hhk : (((2⁻¹ : ℝ≥0∞) ^ k)).toReal < ε := by simpa using hk
  exact (ENNReal.toReal_mono (ENNReal.pow_ne_top (by norm_num)) hle).trans_lt hhk

private noncomputable def stepSet (m : ℕ) : Set (ℝ × ℕ) :=
  Set.Ioo (0 : ℝ) (1 / 2 ^ (m + 2)) ×ˢ Set.Ici (8 ^ (m + 1))

private lemma measurableSet_stepSet (m : ℕ) : MeasurableSet (stepSet m) :=
  measurableSet_Ioo.prod measurableSet_Ici

private noncomputable def finNodes : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => (finNodes m).biUnion fun v => (Finset.range (8 ^ (m + 1))).image fun i => i :: v

private lemma mem_finNodes_length : ∀ {m : ℕ} {v : List ℕ}, v ∈ finNodes m → v.length = m
  | 0, v, hv => by simp [finNodes] at hv; simp [hv]
  | m + 1, v, hv => by
    simp only [finNodes, mem_biUnion, mem_image, mem_range] at hv
    rcases hv with ⟨u, hu, i, _, rfl⟩; simp [mem_finNodes_length hu]

private noncomputable def treeUpTo (m : ℕ) : Finset (List ℕ) :=
  (Finset.range (m + 1)).biUnion finNodes

private lemma disjoint_treeUpTo {m : ℕ} {v : List ℕ} (hv : v ∈ finNodes m) :
    Disjoint (treeUpTo m) ((Finset.range (8 ^ (m + 1))).image fun i => i :: v) := by
  rw [Finset.disjoint_left]; intro u hu1 hu2
  simp only [treeUpTo, mem_biUnion, mem_range] at hu1
  rcases hu1 with ⟨r, hr, hur⟩
  simp only [mem_image, mem_range] at hu2
  rcases hu2 with ⟨i, _, rfl⟩
  have h1 := mem_finNodes_length hur; have h2 := mem_finNodes_length hv
  simp only [List.length_cons] at h1; omega

private noncomputable def winNode (ω : List ℕ → ℝ × ℕ) : ℕ → Option (List ℕ)
  | 0 => if ω [] ∈ stepSet 0 then some [] else none
  | m + 1 => match winNode ω m with
    | none => none
    | some v => if h : ∃ i < 8 ^ (m + 1), ω (i :: v) ∈ stepSet (m + 1) then some (Nat.find h :: v) else none

private lemma winNode_props (ω : List ℕ → ℝ × ℕ) : ∀ m v, winNode ω m = some v →
    v ∈ finNodes m ∧ OMA.S_mo_499037.isAlive ω v ∧
      OMA.S_mo_499037.birthTime ω v ≤ ∑ r ∈ Finset.range m, (1 / 2 ^ (r + 2) : ℝ) ∧
      ω v ∈ stepSet m := by
  intro m; induction m with
  | zero =>
    intro v hv; dsimp only [winNode] at hv; split_ifs at hv with h; cases hv
    simp [finNodes, OMA.S_mo_499037.isAlive, OMA.S_mo_499037.birthTime, h]
  | succ m ih =>
    intro v hv; dsimp only [winNode] at hv
    cases hw : winNode ω m with
    | none => simp [hw] at hv
    | some u =>
      rw [hw] at hv; dsimp only [] at hv; split_ifs at hv with h; cases hv
      obtain ⟨hu_fin, hu_alive, hu_time, hu_step⟩ := ih u hw
      refine ⟨?_, ⟨hu_alive, (Nat.find_spec h).1.trans_le hu_step.2⟩, ?_, (Nat.find_spec h).2⟩
      · simp only [finNodes, mem_biUnion, mem_image, mem_range]
        exact ⟨u, hu_fin, Nat.find h, (Nat.find_spec h).1, rfl⟩
      · rw [OMA.S_mo_499037.birthTime, Finset.sum_range_succ]; linarith [hu_step.1.2]

private lemma sum_geom_lt_half (m : ℕ) :
    ∑ r ∈ Finset.range m, (1 / 2 ^ (r + 2) : ℝ) ≤ 1 / 2 := by
  calc ∑ r ∈ Finset.range m, (1 / 2 ^ (r + 2) : ℝ)
      = (1 / 4 : ℝ) * ∑ r ∈ Finset.range m, (1 / 2 : ℝ) ^ r := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_add, one_div_pow, show (2 ^ 2 : ℝ) = 4 by norm_num]; ring
    _ = (1 / 4 : ℝ) * ((1 - (1 / 2 : ℝ) ^ m) / (1 - 1 / 2)) := by rw [geom_sum_eq (by norm_num)]; ring
    _ ≤ (1 / 4 : ℝ) * (1 / (1 - 1 / 2)) := by gcongr; simp
    _ = 1 / 2 := by norm_num

private lemma measurableSet_winNode (m : ℕ) (v : List ℕ) :
    MeasurableSet {ω : List ℕ → ℝ × ℕ | winNode ω m = some v} := by
  induction m generalizing v with
  | zero =>
    by_cases hv : v = []
    · subst hv
      have : {ω : List ℕ → ℝ × ℕ | winNode ω 0 = some []} = (fun ω => ω []) ⁻¹' stepSet 0 := by
        ext ω; by_cases h : ω [] ∈ stepSet 0 <;> simp [winNode, h]
      rw [this]; exact (measurableSet_stepSet 0).preimage (measurable_pi_apply [])
    · have : {ω : List ℕ → ℝ × ℕ | winNode ω 0 = some v} = ∅ := by
        ext ω; by_cases h : ω [] ∈ stepSet 0 <;> simp [winNode, h, hv]
      rw [this]; exact MeasurableSet.empty
  | succ m ih =>
    by_cases hv : v = []
    · subst hv
      have : {ω : List ℕ → ℝ × ℕ | winNode ω (m + 1) = some []} = ∅ := by
        ext ω; cases hw : winNode ω m <;> simp [winNode, hw]
      rw [this]; exact MeasurableSet.empty
    · obtain ⟨i, u, rfl⟩ := List.exists_cons_of_ne_nil hv
      by_cases hi : i < 8 ^ (m + 1)
      · have heq : {ω : List ℕ → ℝ × ℕ | winNode ω (m + 1) = some (i :: u)} =
            {ω | winNode ω m = some u} ∩ ((fun ω => ω (i :: u)) ⁻¹' stepSet (m + 1)) ∩
            ⋂ k < i, ((fun ω => ω (k :: u)) ⁻¹' (stepSet (m + 1))ᶜ) := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter,
            Set.mem_compl_iff]
          constructor
          · intro hω; dsimp only [winNode] at hω
            cases hw : winNode ω m with
            | none => simp [hw] at hω
            | some w =>
              rw [hw] at hω; dsimp only [] at hω; split_ifs at hω with h
              rcases List.cons.inj (Option.some.inj hω) with ⟨hi_eq, rfl⟩
              refine ⟨⟨rfl, by rw [← hi_eq]; exact (Nat.find_spec h).2⟩, fun k hk => ?_⟩
              exact fun hmem => Nat.find_min h (by rw [hi_eq]; exact hk) ⟨hk.trans hi, hmem⟩
          · rintro ⟨⟨hw, hmem⟩, hless⟩
            have hex : ∃ k < 8 ^ (m + 1), ω (k :: u) ∈ stepSet (m + 1) := ⟨i, hi, hmem⟩
            simp only [winNode, hw, dif_pos hex, Option.some.injEq, List.cons.injEq, and_true]
            exact le_antisymm (Nat.find_min' hex ⟨hi, hmem⟩)
              (by by_contra hlt; push Not at hlt; exact hless _ hlt (Nat.find_spec hex).2)
        rw [heq]
        refine ((ih u).inter ((measurableSet_stepSet _).preimage (measurable_pi_apply _))).inter ?_
        exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
          (measurableSet_stepSet _).compl.preimage (measurable_pi_apply _)
      · have : {ω : List ℕ → ℝ × ℕ | winNode ω (m + 1) = some (i :: u)} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          cases hw : winNode ω m with
          | none => simp [winNode, hw]
          | some w =>
            dsimp only [winNode]; rw [hw]; dsimp only []
            split_ifs with h
            · simp only [Option.some.injEq, List.cons.injEq, not_and]
              intro h1; rw [← h1] at hi; exact absurd (Nat.find_spec h).1 hi
            · simp
        rw [this]; exact MeasurableSet.empty

private lemma mem_finNodes_treeUpTo {m : ℕ} {v : List ℕ} (hv : v ∈ finNodes m) : v ∈ treeUpTo m :=
  Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), hv⟩

private lemma winNode_depends : ∀ m (ω₁ ω₂ : List ℕ → ℝ × ℕ),
    (∀ u ∈ treeUpTo m, ω₁ u = ω₂ u) → winNode ω₁ m = winNode ω₂ m
  | 0, ω₁, ω₂, h => by
    have h0 : ω₁ [] = ω₂ [] := h [] (mem_finNodes_treeUpTo (by simp [finNodes]))
    dsimp only [winNode]; rw [h0]
  | m + 1, ω₁, ω₂, h => by
    have hm : winNode ω₁ m = winNode ω₂ m := winNode_depends m ω₁ ω₂ fun u hu =>
      h u (Finset.mem_biUnion.mpr (let ⟨r, hr, hur⟩ := Finset.mem_biUnion.mp hu
        ⟨r, Finset.mem_range.mpr ((Finset.mem_range.mp hr).trans (Nat.lt_succ_self _)), hur⟩))
    dsimp only [winNode]; rw [hm]
    cases hw : winNode ω₂ m with
    | none => rfl
    | some v =>
      dsimp only []
      have hv_fin : v ∈ finNodes m := (winNode_props ω₂ m v hw).1
      have hch : ∀ i < 8 ^ (m + 1), ω₁ (i :: v) = ω₂ (i :: v) := fun i hi =>
        h (i :: v) (mem_finNodes_treeUpTo (Finset.mem_biUnion.mpr ⟨v, hv_fin, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)⟩))
      by_cases h1 : ∃ i < 8 ^ (m + 1), ω₁ (i :: v) ∈ stepSet (m + 1) <;>
        by_cases h2 : ∃ i < 8 ^ (m + 1), ω₂ (i :: v) ∈ stepSet (m + 1)
      · rw [dif_pos h1, dif_pos h2]; congr 2
        refine le_antisymm
          (Nat.find_min' h1 ⟨(Nat.find_spec h2).1, by rw [hch _ (Nat.find_spec h2).1]; exact (Nat.find_spec h2).2⟩)
          (Nat.find_min' h2 ⟨(Nat.find_spec h1).1, by rw [← hch _ (Nat.find_spec h1).1]; exact (Nat.find_spec h1).2⟩)
      · exact absurd (let ⟨i, hi, hm⟩ := h1; ⟨i, hi, by rw [← hch i hi]; exact hm⟩) h2
      · exact absurd (let ⟨i, hi, hm⟩ := h2; ⟨i, hi, by rw [hch i hi]; exact hm⟩) h1
      · rw [dif_neg h1, dif_neg h2]

private lemma stepSet_prob_lower (m : ℕ) :
    (1 / 2 ^ (2 * m + 5) : ℝ) ≤ ((G₀.prod L₀) (stepSet m)).toReal := by
  have : IsProbabilityMeasure G₀ := by rw [G₀_eq_exp]; exact isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure L₀ := isProb_L₀
  rw [stepSet, Measure.prod_prod, ENNReal.toReal_mul]
  have hG : (1 / 2 ^ (m + 4) : ℝ) ≤ (G₀ (Set.Ioo 0 (1 / 2 ^ (m + 2)))).toReal := by
    have h1 := ENNReal.toReal_mono (measure_ne_top G₀ _) (G₀_Ioo_ge (1 / 2 ^ (m + 2)) (by positivity))
    have hexp : Real.exp (-(1 / 2 ^ (m + 3))) ≤ (1 + 1 / 2 ^ (m + 3))⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / 2 ^ (m + 3) : ℝ)])
    have ha : (1 / 2 ^ (m + 4) : ℝ) ≤ 1 / 16 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      exact_mod_cast (show 16 ≤ 2 ^ (m + 4) from
        (show 16 ≤ 2 ^ 4 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 4 m)))
    have hpow : (1 / 2 ^ (m + 3) : ℝ) = 2 * (1 / 2 ^ (m + 4)) := by rw [pow_succ]; ring
    have hmul : (1 : ℝ) ≤ (1 - 1 / 2 ^ (m + 4)) * (1 + 1 / 2 ^ (m + 3)) := by
      rw [hpow]; nlinarith [show (0 : ℝ) ≤ 1 / 2 ^ (m + 4) by positivity]
    have h3 : (1 + 1 / 2 ^ (m + 3) : ℝ)⁻¹ ≤ 1 - 1 / 2 ^ (m + 4) := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    have hdiv : (1 / 2 ^ (m + 2) : ℝ) / 2 = 1 / 2 ^ (m + 3) := by rw [pow_succ]; ring
    have heq : (ENNReal.ofReal (1 - Real.exp (-(1 / 2 ^ (m + 3))))).toReal =
        1 - Real.exp (-(1 / 2 ^ (m + 3))) :=
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    rw [hdiv] at h1; linarith
  have hL : (1 / 2 ^ (m + 1) : ℝ) ≤ (L₀ (Set.Ici (8 ^ (m + 1)))).toReal := by
    have hmem : (2⁻¹ : ℝ≥0∞) ^ (m + 1) ≤ L₀ (Set.Ici (8 ^ (m + 1))) := by
      refine le_trans ?_ (measure_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)))
      rw [L₀, Measure.sum_apply _ (measurableSet_singleton _)]
      exact le_trans (by simp) (ENNReal.le_tsum m)
    simpa [one_div] using ENNReal.toReal_mono (measure_ne_top L₀ _) hmem
  calc (1 / 2 ^ (2 * m + 5) : ℝ)
      = (1 / 2 ^ (m + 4)) * (1 / 2 ^ (m + 1)) := by rw [← mul_div_mul_comm, one_mul, ← pow_add]; congr 2; omega
    _ ≤ (G₀ (Set.Ioo 0 (1 / 2 ^ (m + 2)))).toReal * (L₀ (Set.Ici (8 ^ (m + 1)))).toReal :=
        mul_le_mul hG hL (by positivity) ENNReal.toReal_nonneg

private lemma E_succ_prob (m : ℕ) :
    let μ₀ := G₀.prod L₀
    let P₀ := Measure.infinitePi (fun _ : List ℕ => μ₀)
    P₀ {ω | (winNode ω (m + 1)).isSome} =
      P₀ {ω | (winNode ω m).isSome} * (1 - (1 - μ₀ (stepSet (m + 1))) ^ (8 ^ (m + 1))) := by
  intro μ₀ P₀
  have : IsProbabilityMeasure G₀ := by rw [G₀_eq_exp]; exact isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure L₀ := isProb_L₀
  let trunc : (S : Finset (List ℕ)) → (Π u : S, ℝ × ℕ) → List ℕ → ℝ × ℕ :=
    fun S x u => if h : u ∈ S then x ⟨u, h⟩ else (0, 0)
  have htrunc_meas : ∀ S, Measurable (trunc S) := fun S =>
    measurable_pi_lambda _ fun u => by
      by_cases h : u ∈ S <;> simp only [trunc, h, ↓reduceDIte]
      · exact measurable_pi_apply _
      · exact measurable_const
  have hIndep := iIndepFun_infinitePi (P := fun _ : List ℕ => μ₀) (X := fun _ (x : ℝ × ℕ) => x)
    (fun _ => measurable_id)
  have hB_meas : ∀ v : List ℕ, MeasurableSet {ω : List ℕ → ℝ × ℕ | ∃ i < 8 ^ (m + 1), ω (i :: v) ∈ stepSet (m + 1)} :=
    fun v => by
      have : {ω : List ℕ → ℝ × ℕ | ∃ i < 8 ^ (m + 1), ω (i :: v) ∈ stepSet (m + 1)} =
          ⋃ i, ⋃ (_ : i < 8 ^ (m + 1)), (fun ω : List ℕ → ℝ × ℕ => ω (i :: v)) ⁻¹' stepSet (m + 1) := by ext ω; simp
      rw [this]; exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
        (measurableSet_stepSet _).preimage (measurable_pi_apply _)
  have hEm : {ω : List ℕ → ℝ × ℕ | (winNode ω m).isSome} =
      ⋃ v ∈ finNodes m, {ω | winNode ω m = some v} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Option.isSome_iff_exists]
    exact ⟨fun ⟨v, hv⟩ => ⟨v, (winNode_props ω m v hv).1, hv⟩, fun ⟨v, _, hv⟩ => ⟨v, hv⟩⟩
  have hEm1 : {ω : List ℕ → ℝ × ℕ | (winNode ω (m + 1)).isSome} =
      ⋃ v ∈ finNodes m, ({ω | winNode ω m = some v} ∩
        {ω | ∃ i < 8 ^ (m + 1), ω (i :: v) ∈ stepSet (m + 1)}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Option.isSome_iff_exists]
    constructor
    · rintro ⟨w, hw⟩; dsimp only [winNode] at hw
      cases hwm : winNode ω m with
      | none => simp [hwm] at hw
      | some v =>
        rw [hwm] at hw; dsimp only [] at hw; split_ifs at hw with hex
        exact ⟨v, (winNode_props ω m v hwm).1, rfl, hex⟩
    · rintro ⟨v, _, hwm, hex⟩
      exact ⟨Nat.find hex :: v, by simp only [winNode, hwm, dif_pos hex]⟩
  have hdisjA : (finNodes m : Set (List ℕ)).PairwiseDisjoint fun v => {ω : List ℕ → ℝ × ℕ | winNode ω m = some v} := by
    intro v₁ _ v₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hne (Option.some.inj (h1.symm.trans h2))
  have hdisjAB : (finNodes m : Set (List ℕ)).PairwiseDisjoint fun v =>
      {ω : List ℕ → ℝ × ℕ | winNode ω m = some v} ∩ {ω | ∃ i < 8 ^ (m + 1), ω (i :: v) ∈ stepSet (m + 1)} :=
    fun v₁ hv₁ v₂ hv₂ hne => (hdisjA hv₁ hv₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [hEm1, measure_biUnion_finset hdisjAB (fun v _ => (measurableSet_winNode m v).inter (hB_meas v)),
    hEm, measure_biUnion_finset hdisjA (fun v _ => measurableSet_winNode m v), Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  let T_v := (Finset.range (8 ^ (m + 1))).image fun i => i :: v
  have hA_pre : {ω : List ℕ → ℝ × ℕ | winNode ω m = some v} =
      (fun ω (u : treeUpTo m) => ω u.1) ⁻¹' (trunc (treeUpTo m) ⁻¹' {ω' | winNode ω' m = some v}) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [winNode_depends m ω (trunc (treeUpTo m) fun u => ω u.1) fun u hu => by simp [trunc, hu]]
  have hB_pre : {ω : List ℕ → ℝ × ℕ | ∃ i < 8 ^ (m + 1), ω (i :: v) ∈ stepSet (m + 1)} =
      (fun ω (u : T_v) => ω u.1) ⁻¹'
        ⋃ (i : ℕ) (hi : i ∈ Finset.range (8 ^ (m + 1))),
          (fun x : Π u : T_v, ℝ × ℕ => x ⟨i :: v, Finset.mem_image_of_mem _ hi⟩) ⁻¹' stepSet (m + 1) := by
    ext ω; simp [T_v]
  have hIndepPair := hIndep.indepFun_finset (treeUpTo m) T_v (disjoint_treeUpTo hv) (fun u => measurable_pi_apply u)
  have hSB : MeasurableSet (⋃ (i : ℕ) (hi : i ∈ Finset.range (8 ^ (m + 1))),
      (fun x : Π u : T_v, ℝ × ℕ => x ⟨i :: v, Finset.mem_image_of_mem _ hi⟩) ⁻¹' stepSet (m + 1)) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
      (measurableSet_stepSet _).preimage (measurable_pi_apply _)
  rw [hA_pre, hB_pre, hIndepPair.measure_inter_preimage_eq_mul _ _
    ((measurableSet_winNode m v).preimage (htrunc_meas _)) hSB, ← hA_pre, ← hB_pre]
  congr 1
  have hBc_pi : {ω : List ℕ → ℝ × ℕ | ∃ i < 8 ^ (m + 1), ω (i :: v) ∈ stepSet (m + 1)}ᶜ =
      (T_v : Set (List ℕ)).pi (fun _ => (stepSet (m + 1))ᶜ) := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, Set.mem_pi,
      Finset.mem_coe, T_v, Finset.mem_image, Finset.mem_range, forall_exists_index, and_imp]
    exact ⟨fun h _ i hi hEq => hEq ▸ h i hi, fun h i hi => h (i :: v) i hi rfl⟩
  rw [← compl_compl {ω : List ℕ → ℝ × ℕ | ∃ i < 8 ^ (m + 1), ω (i :: v) ∈ stepSet (m + 1)},
    prob_compl_eq_one_sub (hB_meas v).compl, hBc_pi,
    Measure.infinitePi_pi _ (fun _ _ => (measurableSet_stepSet _).compl),
    Finset.prod_const, Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1),
    Finset.card_range, prob_compl_eq_one_sub (measurableSet_stepSet _)]

end OMA.P_mo_499037

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499037.main) := by
  intro hmain
  have : IsProbabilityMeasure OMA.P_mo_499037.G₀ := by
    rw [OMA.P_mo_499037.G₀_eq_exp]; exact isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure OMA.P_mo_499037.L₀ := OMA.P_mo_499037.isProb_L₀
  have hG : ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ x ≤ 0, g x = 0) ∧ OMA.P_mo_499037.G₀ = volume.withDensity g :=
    ⟨OMA.P_mo_499037.g₀, OMA.P_mo_499037.measurable_g₀,
      fun x hx => by simp [OMA.P_mo_499037.g₀, not_lt.mpr hx], rfl⟩
  have hL : Tendsto (fun j : ℕ => limsup (fun _ : ℕ => (OMA.P_mo_499037.L₀ (Set.Ioi j)).toReal) atTop)
      atTop (𝓝 0) := by simpa only [limsup_const] using OMA.P_mo_499037.L₀_tail_tendsto
  have hT := hmain OMA.P_mo_499037.G₀ hG (fun _ => OMA.P_mo_499037.L₀) hL 1 one_pos
  simp only [limsup_const] at hT
  let μ₀ := OMA.P_mo_499037.G₀.prod OMA.P_mo_499037.L₀
  let P₀ := Measure.infinitePi (fun _ : List ℕ => μ₀)
  let p : ℕ → ℝ := fun m => (P₀ {ω | (OMA.P_mo_499037.winNode ω m).isSome}).toReal
  have hp_succ : ∀ m, p (m + 1) = p m * (1 - (1 - (μ₀ (OMA.P_mo_499037.stepSet (m + 1))).toReal) ^ (8 ^ (m + 1))) := fun m => by
    have hle1 : μ₀ (OMA.P_mo_499037.stepSet (m + 1)) ≤ 1 := prob_le_one
    have hpow : (1 - μ₀ (OMA.P_mo_499037.stepSet (m + 1))) ^ (8 ^ (m + 1)) ≤ 1 := pow_le_one₀ (by simp) tsub_le_self
    dsimp [p]; rw [OMA.P_mo_499037.E_succ_prob m, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le hpow ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one]
  have hp_pos : ∀ m, 0 < p m := fun m => by
    induction m with
    | zero =>
      have h0 : {ω : List ℕ → ℝ × ℕ | (OMA.P_mo_499037.winNode ω 0).isSome} =
          (fun ω => ω []) ⁻¹' OMA.P_mo_499037.stepSet 0 := by
        ext ω; by_cases h : ω [] ∈ OMA.P_mo_499037.stepSet 0 <;> simp [OMA.P_mo_499037.winNode, h]
      have hp0 : p 0 = (μ₀ (OMA.P_mo_499037.stepSet 0)).toReal := by
        dsimp [p]; rw [h0, ← Measure.map_apply (measurable_pi_apply []) (OMA.P_mo_499037.measurableSet_stepSet 0),
          Measure.infinitePi_map_eval]
      linarith [OMA.P_mo_499037.stepSet_prob_lower 0, show (0 : ℝ) < 1 / 2 ^ (2 * 0 + 5) by positivity]
    | succ m ih =>
      rw [hp_succ]
      have hq : 0 < (μ₀ (OMA.P_mo_499037.stepSet (m + 1))).toReal :=
        lt_of_lt_of_le (by positivity) (OMA.P_mo_499037.stepSet_prob_lower (m + 1))
      have hq1 : (μ₀ (OMA.P_mo_499037.stepSet (m + 1))).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      exact mul_pos ih (sub_pos.mpr (pow_lt_one₀ (by linarith) (by linarith) (by positivity)))
  have hr_bound : ∀ m ≥ 9, (1 - (μ₀ (OMA.P_mo_499037.stepSet (m + 1))).toReal) ^ (8 ^ (m + 1)) ≤ (1 / 2 : ℝ) ^ (m + 9) := by
    intro m hm
    have h2m : (32 * (m + 9 : ℝ)) ≤ 2 ^ (m + 1) := by
      clear hT hmain hp_succ hp_pos
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk32 : (32 : ℝ) ≤ 32 * (k + 9 : ℝ) := by linarith [show (0 : ℝ) ≤ k by positivity]
        calc 32 * (((k + 1 : ℕ) : ℝ) + 9) = 32 * (k + 9) + 32 := by push_cast; ring
          _ ≤ 2 * (32 * (k + 9)) := by linarith
          _ ≤ 2 * 2 ^ (k + 1) := by gcongr
          _ = 2 ^ (k + 1 + 1) := (pow_succ' 2 (k + 1)).symm
    let q := (μ₀ (OMA.P_mo_499037.stepSet (m + 1))).toReal
    have hq_lo : (1 / 2 ^ (2 * (m + 1) + 5) : ℝ) ≤ q := OMA.P_mo_499037.stepSet_prob_lower (m + 1)
    have hq1 : q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hpow : (1 - q) ^ (8 ^ (m + 1)) ≤ Real.exp (-(q * (8 ^ (m + 1) : ℕ))) := by
      calc (1 - q) ^ (8 ^ (m + 1)) ≤ (Real.exp (-q)) ^ (8 ^ (m + 1)) :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) _
        _ = Real.exp (-(q * (8 ^ (m + 1) : ℕ))) := by rw [← Real.exp_nat_mul]; ring_nf
    have h8 : ((8 ^ (m + 1) : ℕ) : ℝ) / 2 ^ (2 * (m + 1) + 5) = 2 ^ (m + 1) / 32 := by
      push_cast; rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, show (32 : ℝ) = 2 ^ 5 by norm_num]
      rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add, ← pow_add]; congr 1; omega
    have hprod : (m + 9 : ℝ) ≤ q * (8 ^ (m + 1) : ℕ) := by
      calc (m + 9 : ℝ) ≤ 2 ^ (m + 1) / 32 := by linarith
        _ = (1 / 2 ^ (2 * (m + 1) + 5)) * ((8 ^ (m + 1) : ℕ) : ℝ) := by rw [← h8]; ring
        _ ≤ q * ((8 ^ (m + 1) : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hq_lo (by positivity)
    have he1 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    calc (1 - q) ^ (8 ^ (m + 1)) ≤ Real.exp (-(q * (8 ^ (m + 1) : ℕ))) := hpow
      _ ≤ Real.exp (-(m + 9 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-1)) ^ (m + 9) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ (1 / 2 : ℝ) ^ (m + 9) := pow_le_pow_left₀ (by positivity) he1 _
  have hp_lower : ∀ k : ℕ, p 9 * (1 - ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ (r + 10)) ≤ p (k + 9) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hS1 : 1 - (1 / 2 : ℝ) ^ (k + 18) ≤ 1 - (1 - (μ₀ (OMA.P_mo_499037.stepSet (k + 10))).toReal) ^ (8 ^ (k + 10)) := by
        linarith [hr_bound (k + 9) (by omega)]
      have h1S : 0 ≤ 1 - ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ (r + 10) := by
        have : ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ (r + 10) ≤ 1 / 512 := by
          calc ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ (r + 10)
              = (1 / 256 : ℝ) * ∑ r ∈ Finset.range k, (1 / 2 ^ (r + 2) : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
                rw [pow_add, pow_add, one_div_pow]; norm_num; ring
            _ ≤ (1 / 256 : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left (OMA.P_mo_499037.sum_geom_lt_half k) (by positivity)
            _ = 1 / 512 := by norm_num
        linarith
      have hpow18 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (k + 18) := by
        linarith [show (1 / 2 : ℝ) ^ (k + 18) ≤ 1 from pow_le_one₀ (by positivity) (by norm_num)]
      let S : ℝ := ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ (r + 10)
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
      rw [show k + 1 + 9 = k + 9 + 1 by omega, Finset.sum_range_succ]
      calc p 9 * (1 - (S + (1 / 2 : ℝ) ^ (k + 10)))
          ≤ p 9 * ((1 - S) * (1 - (1 / 2 : ℝ) ^ (k + 18))) := by
            refine mul_le_mul_of_nonneg_left ?_ (hp_pos 9).le
            nlinarith [show (1 / 2 : ℝ) ^ (k + 18) ≤ (1 / 2 : ℝ) ^ (k + 10) from
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega),
              show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 18) by positivity]
        _ = (p 9 * (1 - S)) * (1 - (1 / 2 : ℝ) ^ (k + 18)) := by ring
        _ ≤ p (k + 9) * (1 - (1 - (μ₀ (OMA.P_mo_499037.stepSet (k + 10))).toReal) ^ (8 ^ (k + 10))) :=
            mul_le_mul ih hS1 hpow18 (hp_pos (k + 9)).le
        _ = p (k + 9 + 1) := (hp_succ (k + 9)).symm
  have hp_half : ∀ j : ℕ, p 9 / 2 ≤ (P₀ {ω | (j : ℕ∞) <
      Set.encard {v : List ℕ | OMA.S_mo_499037.isAlive ω v ∧ OMA.S_mo_499037.birthTime ω v < 1}}).toReal := by
    intro j
    have hsub : {ω : List ℕ → ℝ × ℕ | (OMA.P_mo_499037.winNode ω (j + 9)).isSome} ⊆
        {ω | (j : ℕ∞) < Set.encard {v : List ℕ | OMA.S_mo_499037.isAlive ω v ∧ OMA.S_mo_499037.birthTime ω v < 1}} := by
      intro ω hω
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hω
      obtain ⟨_, hu_alive, hu_time, hu_step⟩ := OMA.P_mo_499037.winNode_props ω (j + 9) u hu
      let C : Finset (List ℕ) := (Finset.range (8 ^ (j + 10))).image fun i => i :: u
      have hC_sub : (C : Set (List ℕ)) ⊆ {v : List ℕ | OMA.S_mo_499037.isAlive ω v ∧ OMA.S_mo_499037.birthTime ω v < 1} := by
        intro w hw; simp only [C, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hw
        rcases hw with ⟨i, hi, rfl⟩; refine ⟨⟨hu_alive, hi.trans_le hu_step.2⟩, ?_⟩
        rw [OMA.S_mo_499037.birthTime]
        have hlt2 : (1 / 2 ^ (j + 9 + 2) : ℝ) < 1 / 2 := by
          rw [one_div_lt_one_div (by positivity) (by positivity)]
          exact_mod_cast (show 2 < 2 ^ (j + 9 + 2) from
            lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega)))
        linarith [OMA.P_mo_499037.sum_geom_lt_half (j + 9), hu_step.1.2]
      have hgt : j < C.card := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1), Finset.card_range]
        exact (Nat.lt_pow_self (by norm_num : 1 < 8)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      calc (j : ℕ∞) < (C.card : ℕ∞) := Nat.cast_lt.mpr hgt
        _ = (C : Set (List ℕ)).encard := by simp
        _ ≤ _ := Set.encard_le_encard hC_sub
    have hS : ∑ r ∈ Finset.range j, (1 / 2 : ℝ) ^ (r + 10) ≤ 1 / 2 := by
      calc ∑ r ∈ Finset.range j, (1 / 2 : ℝ) ^ (r + 10)
          = (1 / 256 : ℝ) * ∑ r ∈ Finset.range j, (1 / 2 ^ (r + 2) : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
            rw [pow_add, pow_add, one_div_pow]; norm_num; ring
        _ ≤ (1 / 256 : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left (OMA.P_mo_499037.sum_geom_lt_half j) (by positivity)
        _ ≤ 1 / 2 := by norm_num
    calc p 9 / 2 ≤ p 9 * (1 - ∑ r ∈ Finset.range j, (1 / 2 : ℝ) ^ (r + 10)) := by nlinarith [(hp_pos 9).le]
      _ ≤ p (j + 9) := hp_lower j
      _ ≤ _ := ENNReal.toReal_mono (measure_ne_top P₀ _) (measure_mono hsub)
  have hle0 : p 9 / 2 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hT (Eventually.of_forall hp_half)
  linarith [hp_pos 9]
