import OMAStatements.S_mo_485791

open MeasureTheory Topology
open scoped ENNReal

section
private lemma unitAddCircle_prob : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩

private lemma volume_ball_unitAddCircle (x : UnitAddCircle) (ε : ℝ) :
    volume (Metric.ball x ε) = ENNReal.ofReal (min 1 (2 * ε)) := by
  rw [measure_congr (AddCircle.closedBall_ae_eq_ball (T := 1)).symm,
    AddCircle.volume_closedBall]

private lemma volume_ball_compl_unitAddCircle (x : UnitAddCircle) {ε : ℝ} (hε : 0 ≤ ε) :
    volume (Metric.ball x ε)ᶜ = ENNReal.ofReal (1 - min 1 (2 * ε)) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := unitAddCircle_prob
  rw [measure_compl measurableSet_ball (measure_ne_top _ _),
    volume_ball_unitAddCircle, measure_univ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub]
  exact le_min zero_le_one (by linarith)

private lemma unitAddCircle_exists_rep_norm (u : UnitAddCircle) :
    ∃ δ : ℝ, (δ : UnitAddCircle) = u ∧ |δ| = ‖u‖ := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ⟨y - round y, ?_, ?_⟩
  · rw [AddCircle.coe_sub]
    have h0 : ((round y : ℝ) : UnitAddCircle) = 0 := by
      rw [(AddCircle.coe_eq_zero_iff 1).mpr ⟨round y, by simp⟩]
    rw [h0, sub_zero]
  · rw [UnitAddCircle.norm_eq]

private lemma unitAddCircle_norm_coe_le_abs (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le x 0

private lemma unitAddCircle_norm_eq_iff {u : UnitAddCircle} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ‖u‖ = r ↔ u = (r : UnitAddCircle) ∨ u = ((-r : ℝ) : UnitAddCircle) := by
  constructor
  · intro hu
    obtain ⟨δ, rfl, hδ⟩ := unitAddCircle_exists_rep_norm u
    rw [← hδ] at hu
    rcases abs_eq hr0 |>.mp hu with rfl | hneg
    · exact Or.inl rfl
    · exact Or.inr (by rw [hneg])
  · rintro (rfl | rfl)
    · rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
        (by simpa [one_div, abs_of_nonneg hr0] using hr), abs_of_nonneg hr0]
    · rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
        (by simpa [one_div, abs_neg, abs_of_nonneg hr0] using hr), abs_neg, abs_of_nonneg hr0]

private lemma boundary_hit {n₀ n : ℕ} (hn₀ : 2 ≤ n₀) (x : ℕ → UnitAddCircle) (p : UnitAddCircle)
    {r : ℝ} (_hr : 0 < r)
    (hp : p ∉ (⋃ k ∈ Finset.Ico n₀ n, Metric.ball (x k) (1 / (k : ℝ)))ᶜ)
    (ht : (Metric.ball p r ∩ (⋃ k ∈ Finset.Ico n₀ n, Metric.ball (x k) (1 / (k : ℝ)))ᶜ).Nonempty) :
    ∃ k ∈ Finset.Ico n₀ n, ∃ s : Bool,
      let c : UnitAddCircle := ((if s then (1 / (k : ℝ)) else -(1 / (k : ℝ))) : ℝ)
      x k + c ∈ (⋃ k ∈ Finset.Ico n₀ n, Metric.ball (x k) (1 / (k : ℝ)))ᶜ ∧
      p ∈ Metric.ball (x k + c) r := by
  let U : Set UnitAddCircle := (⋃ k ∈ Finset.Ico n₀ n, Metric.ball (x k) (1 / (k : ℝ)))ᶜ
  change p ∉ U at hp
  obtain ⟨t, htp, htU⟩ := ht
  obtain ⟨δ, hδ_eq, hδ_norm⟩ := unitAddCircle_exists_rep_norm (t - p)
  have hδ_lt : |δ| < r := by
    rw [hδ_norm, ← dist_eq_norm]
    exact Metric.mem_ball.mp htp
  let g : ℝ → UnitAddCircle := fun a => p + ((a * δ : ℝ) : UnitAddCircle)
  have hg_cont : Continuous g :=
    continuous_const.add ((AddCircle.continuous_mk' 1).comp (continuous_mul_const δ))
  have hU_closed : IsClosed U :=
    isClosed_compl_iff.mpr (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  let S : Set ℝ := Set.Icc 0 1 ∩ g ⁻¹' U
  have hS_closed : IsClosed S := isClosed_Icc.inter (hU_closed.preimage hg_cont)
  have hS_bdd : BddBelow S := ⟨0, fun _ ha => ha.1.1⟩
  have h1S : (1 : ℝ) ∈ S := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    show g 1 ∈ U
    have hg1 : g 1 = t := by simp [g, hδ_eq]
    rw [hg1]
    exact htU
  have hS_ne : S.Nonempty := ⟨1, h1S⟩
  let a₀ := sInf S
  have ha₀ : a₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ha₀_pos : 0 < a₀ := by
    refine lt_of_le_of_ne ha₀.1.1 ?_
    rintro h0
    have h0S : (0 : ℝ) ∈ S := h0 ▸ ha₀
    apply hp
    simpa [g] using h0S.2
  have hIco_sub : Set.Ico 0 a₀ ⊆ ⋃ k ∈ Finset.Ico n₀ n, g ⁻¹' Metric.ball (x k) (1 / (k : ℝ)) := by
    intro a ha
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.le.trans ha₀.1.2⟩
    have ha_not_S : a ∉ S := fun h => not_lt.mpr (csInf_le hS_bdd h) ha.2
    have hga : g a ∉ U := fun h => ha_not_S ⟨ha_mem, h⟩
    have hga' : g a ∈ ⋃ k ∈ Finset.Ico n₀ n, Metric.ball (x k) (1 / (k : ℝ)) :=
      not_not.mp hga
    rw [Set.mem_iUnion₂] at hga' ⊢
    exact hga'
  have ha₀_cl : a₀ ∈ closure (Set.Ico (0 : ℝ) a₀) := by
    rw [closure_Ico ha₀_pos.ne]
    exact ⟨ha₀_pos.le, le_rfl⟩
  have ha₀_cl_uni : a₀ ∈ ⋃ k ∈ Finset.Ico n₀ n, closure (g ⁻¹' Metric.ball (x k) (1 / (k : ℝ))) := by
    rw [← Finset.closure_biUnion]
    exact closure_mono hIco_sub ha₀_cl
  simp only [Set.mem_iUnion, exists_prop] at ha₀_cl_uni
  obtain ⟨k, hk, hka₀⟩ := ha₀_cl_uni
  have h_closedBall : g a₀ ∈ Metric.closedBall (x k) (1 / (k : ℝ)) := by
    have hsub : closure (g ⁻¹' Metric.ball (x k) (1 / (k : ℝ))) ⊆
        g ⁻¹' Metric.closedBall (x k) (1 / (k : ℝ)) :=
      closure_minimal (Set.preimage_mono Metric.ball_subset_closedBall)
        (Metric.isClosed_closedBall.preimage hg_cont)
    exact hsub hka₀
  have h_not_ball : g a₀ ∉ Metric.ball (x k) (1 / (k : ℝ)) := by
    have hga₀U : g a₀ ∈ U := ha₀.2
    intro hmem
    apply hga₀U
    exact Set.mem_biUnion hk hmem
  have h_dist : dist (g a₀) (x k) = 1 / (k : ℝ) :=
    le_antisymm (Metric.mem_closedBall.mp h_closedBall)
      (not_lt.mp (Metric.mem_ball.not.mp h_not_ball))
  have hk2 : 2 ≤ k := hn₀.trans (Finset.mem_Ico.mp hk).1
  have hk_pos : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hk_le : 1 / (k : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div (by positivity) (by positivity)]
    exact_mod_cast hk2
  rw [dist_eq_norm, unitAddCircle_norm_eq_iff hk_pos hk_le] at h_dist
  have hga₀_ball : p ∈ Metric.ball (g a₀) r := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    simp only [g, add_sub_cancel_left]
    calc ‖((a₀ * δ : ℝ) : UnitAddCircle)‖
        ≤ |a₀ * δ| := unitAddCircle_norm_coe_le_abs _
      _ = a₀ * |δ| := by rw [abs_mul, abs_of_nonneg ha₀.1.1]
      _ ≤ 1 * |δ| := mul_le_mul_of_nonneg_right ha₀.1.2 (abs_nonneg _)
      _ < r := by simpa using hδ_lt
  have hga₀U : g a₀ ∈ (⋃ k ∈ Finset.Ico n₀ n, Metric.ball (x k) (1 / (k : ℝ)))ᶜ := ha₀.2
  rcases h_dist with h_pos | h_neg
  · refine ⟨k, hk, true, ?_, ?_⟩
    · simp only [↓reduceIte]; rwa [← eq_add_of_sub_eq' h_pos]
    · simp only [↓reduceIte]; rwa [← eq_add_of_sub_eq' h_pos]
  · refine ⟨k, hk, false, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; rwa [← eq_add_of_sub_eq' h_neg]
    · simp only [Bool.false_eq_true, ↓reduceIte]; rwa [← eq_add_of_sub_eq' h_neg]

private lemma lintegral_infinitePi_eq_lmarginal {s : Finset ℕ}
    {f : (ℕ → UnitAddCircle) → ℝ≥0∞} (hf : Measurable f)
    (hdep : ∀ x y : ℕ → UnitAddCircle, (∀ i ∈ s, x i = y i) → f x = f y) :
    ∫⁻ x, f x ∂(Measure.infinitePi (fun _ : ℕ => (volume : Measure UnitAddCircle))) =
      (∫⋯∫⁻_s, f ∂(fun _ : ℕ => (volume : Measure UnitAddCircle))) (fun _ => 0) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := unitAddCircle_prob
  let x₀ : ℕ → UnitAddCircle := fun _ => 0
  let f₀ : (Π _ : s, UnitAddCircle) → ℝ≥0∞ := fun y => f (Function.updateFinset x₀ s y)
  have hf₀ : Measurable f₀ :=
    hf.comp (measurable_updateFinset'.comp (measurable_const.prodMk measurable_id))
  have heq : f = fun x => f₀ (s.restrict x) := by
    ext x
    apply hdep
    intro i hi
    simp [Function.updateFinset, hi]
  rw [heq, lintegral_restrict_infinitePi _ hf₀]
  simp only [lmarginal, f₀]
  congr 1 with y
  apply hdep
  intro i hi
  simp [Function.updateFinset, hi]

private noncomputable def indP (s : Finset ℕ) (p : UnitAddCircle) : (ℕ → UnitAddCircle) → ℝ≥0∞ :=
  {x : ℕ → UnitAddCircle | ∀ j ∈ s, p ∉ Metric.ball (x j) (1 / (j : ℝ))}.indicator 1

private lemma indP_eq_one {s : Finset ℕ} {p : UnitAddCircle} {x : ℕ → UnitAddCircle}
    (h : ∀ j ∈ s, p ∉ Metric.ball (x j) (1 / (j : ℝ))) : indP s p x = 1 :=
  Set.indicator_of_mem
    (s := {x : ℕ → UnitAddCircle | ∀ j ∈ s, p ∉ Metric.ball (x j) (1 / (j : ℝ))}) h _

private lemma indP_eq_zero {s : Finset ℕ} {p : UnitAddCircle} {x : ℕ → UnitAddCircle}
    (h : ¬ ∀ j ∈ s, p ∉ Metric.ball (x j) (1 / (j : ℝ))) : indP s p x = 0 :=
  Set.indicator_of_notMem
    (s := {x : ℕ → UnitAddCircle | ∀ j ∈ s, p ∉ Metric.ball (x j) (1 / (j : ℝ))}) h _

private lemma indP_congr {s₁ s₂ : Finset ℕ} {p q : UnitAddCircle} {x y : ℕ → UnitAddCircle}
    (h : (∀ j ∈ s₁, p ∉ Metric.ball (x j) (1 / (j : ℝ))) ↔
         (∀ j ∈ s₂, q ∉ Metric.ball (y j) (1 / (j : ℝ)))) :
    indP s₁ p x = indP s₂ q y := by
  by_cases hx : ∀ j ∈ s₁, p ∉ Metric.ball (x j) (1 / (j : ℝ))
  · rw [indP_eq_one hx, indP_eq_one (h.mp hx)]
  · rw [indP_eq_zero hx, indP_eq_zero (mt h.mpr hx)]

private lemma measurableSet_indP (s : Finset ℕ) {f : (ℕ → UnitAddCircle) → UnitAddCircle}
    (hf : Measurable f) :
    MeasurableSet {x : ℕ → UnitAddCircle | ∀ j ∈ s, f x ∉ Metric.ball (x j) (1 / (j : ℝ))} := by
  have : {x : ℕ → UnitAddCircle | ∀ j ∈ s, f x ∉ Metric.ball (x j) (1 / (j : ℝ))} =
      ⋂ j ∈ s, {x : ℕ → UnitAddCircle | 1 / (j : ℝ) ≤ dist (f x) (x j)} := by
    ext x; simp [Metric.mem_ball]
  rw [this]
  exact Finset.measurableSet_biInter s fun j _ =>
    measurableSet_le measurable_const (hf.dist (measurable_pi_apply j))

private lemma measurable_indP (s : Finset ℕ) (p : UnitAddCircle) : Measurable (indP s p) :=
  measurable_const.indicator (measurableSet_indP s measurable_const)

private lemma measurable_indP_fun (s : Finset ℕ) {f : (ℕ → UnitAddCircle) → UnitAddCircle}
    (hf : Measurable f) :
    Measurable (fun x => indP s (f x) x) := by
  have hS := measurableSet_indP s hf
  have : (fun x => indP s (f x) x) =
      {x : ℕ → UnitAddCircle | ∀ j ∈ s, f x ∉ Metric.ball (x j) (1 / (j : ℝ))}.indicator 1 := by
    ext x
    by_cases h : ∀ j ∈ s, f x ∉ Metric.ball (x j) (1 / (j : ℝ))
    · have h' : x ∈ {x : ℕ → UnitAddCircle | ∀ j ∈ s, f x ∉ Metric.ball (x j) (1 / (j : ℝ))} := h
      rw [indP_eq_one h, Set.indicator_of_mem h', Pi.one_apply]
    · have h' : x ∉ {x : ℕ → UnitAddCircle | ∀ j ∈ s, f x ∉ Metric.ball (x j) (1 / (j : ℝ))} := h
      rw [indP_eq_zero h, Set.indicator_of_notMem h']
  rw [this]
  exact measurable_const.indicator hS

private lemma lmarginal_indP (s : Finset ℕ) (p : UnitAddCircle) (x₀ : ℕ → UnitAddCircle) :
    (∫⋯∫⁻_s, indP s p ∂(fun _ : ℕ => (volume : Measure UnitAddCircle))) x₀ =
      ∏ j ∈ s, ENNReal.ofReal (1 - min 1 (2 / (j : ℝ))) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := unitAddCircle_prob
  induction s using Finset.induction generalizing x₀ with
  | empty => simp [indP]
  | insert j s hj ih =>
    rw [MeasureTheory.lmarginal_insert _ (measurable_indP _ p) hj,
      Finset.prod_insert hj]
    have h_inner : ∀ a : UnitAddCircle,
        (∫⋯∫⁻_s, indP (insert j s) p ∂(fun _ : ℕ => (volume : Measure UnitAddCircle)))
          (Function.update x₀ j a) =
        ((Metric.ball p (1 / (j : ℝ)))ᶜ.indicator 1 a) *
          ∏ k ∈ s, ENNReal.ofReal (1 - min 1 (2 / (k : ℝ))) := by
      intro a
      have h_eq : (∫⋯∫⁻_s, indP (insert j s) p ∂(fun _ : ℕ => (volume : Measure UnitAddCircle)))
          (Function.update x₀ j a) =
          (∫⋯∫⁻_s, (fun x => ((Metric.ball p (1 / (j : ℝ)))ᶜ.indicator 1 a) * indP s p x)
            ∂(fun _ : ℕ => (volume : Measure UnitAddCircle))) x₀ := by
        simp only [lmarginal]
        congr 1 with y
        have hupd : Function.updateFinset (Function.update x₀ j a) s y =
            Function.update (Function.updateFinset x₀ s y) j a := by
          ext k
          by_cases hk : k ∈ s
          · have hkj : k ≠ j := fun h => hj (h ▸ hk)
            simp [Function.updateFinset, hk, hkj]
          · by_cases hkj : k = j
            · subst hkj; simp [Function.updateFinset, hj]
            · simp [Function.updateFinset, hk, hkj]
        rw [hupd]
        by_cases hmem : a ∈ (Metric.ball p (1 / (j : ℝ)))ᶜ
        · have hmem' : p ∉ Metric.ball a (1 / (j : ℝ)) := by
            rwa [Set.mem_compl_iff, Metric.mem_ball_comm] at hmem
          rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
          refine indP_congr ⟨fun h k hk => ?_, fun h k hk => ?_⟩
          · have hkj : k ≠ j := fun h' => hj (h' ▸ hk)
            simpa [Function.update_of_ne hkj] using h k (Finset.mem_insert_of_mem hk)
          · rcases Finset.mem_insert.mp hk with rfl | hk'
            · simpa using hmem'
            · have hkj : k ≠ j := fun h' => hj (h' ▸ hk')
              simpa [Function.update_of_ne hkj] using h k hk'
        · have hmem' : p ∈ Metric.ball a (1 / (j : ℝ)) := by
            rw [Set.mem_compl_iff, not_not, Metric.mem_ball_comm] at hmem
            exact hmem
          have h_nins : ¬ ∀ k ∈ insert j s,
              p ∉ Metric.ball (Function.update (Function.updateFinset x₀ s y) j a k) (1 / (k : ℝ)) := by
            intro h
            exact (h j (Finset.mem_insert_self j s)) (by simpa using hmem')
          rw [Set.indicator_of_notMem hmem, zero_mul, indP_eq_zero h_nins]
      rw [h_eq]
      simp only [lmarginal, ← ih x₀]
      have hne : ((Metric.ball p (1 / (j : ℝ)))ᶜ.indicator (1 : UnitAddCircle → ℝ≥0∞) a) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (Set.indicator_apply_le fun _ => le_rfl)
      exact lintegral_const_mul' _ _ hne
    simp_rw [h_inner]
    rw [lintegral_mul_const' _ _ (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)]
    rw [lintegral_indicator_one measurableSet_ball.compl,
      volume_ball_compl_unitAddCircle p (by positivity), mul_one_div]

private lemma prob_uncovered_point (n₀ n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => (volume : Measure UnitAddCircle)))
      {x | x n ∈ (⋃ k ∈ Finset.Ico n₀ n, Metric.ball (x k) (1 / (k : ℝ)))ᶜ} =
      ∏ j ∈ Finset.Ico n₀ n, ENNReal.ofReal (1 - min 1 (2 / (j : ℝ))) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := unitAddCircle_prob
  let s := Finset.Ico n₀ n
  have hns : n ∉ s := by simp [s]
  let f : (ℕ → UnitAddCircle) → ℝ≥0∞ := fun x => indP s (x n) x
  have hf : Measurable f := measurable_indP_fun s (measurable_pi_apply n)
  have hset : {x : ℕ → UnitAddCircle | x n ∈ (⋃ k ∈ s, Metric.ball (x k) (1 / (k : ℝ)))ᶜ} =
      {x : ℕ → UnitAddCircle | ∀ j ∈ s, x n ∉ Metric.ball (x j) (1 / (j : ℝ))} := by
    ext x; simp [s]
  have hf_eq : f = {x : ℕ → UnitAddCircle | x n ∈ (⋃ k ∈ s, Metric.ball (x k) (1 / (k : ℝ)))ᶜ}.indicator 1 := by
    rw [hset]
    ext x
    by_cases h : ∀ j ∈ s, x n ∉ Metric.ball (x j) (1 / (j : ℝ))
    · have h' : x ∈ {x : ℕ → UnitAddCircle | ∀ j ∈ s, x n ∉ Metric.ball (x j) (1 / (j : ℝ))} := h
      change indP s (x n) x = _
      rw [indP_eq_one h, Set.indicator_of_mem h', Pi.one_apply]
    · have h' : x ∉ {x : ℕ → UnitAddCircle | ∀ j ∈ s, x n ∉ Metric.ball (x j) (1 / (j : ℝ))} := h
      change indP s (x n) x = _
      rw [indP_eq_zero h, Set.indicator_of_notMem h']
  have hmeas_set : MeasurableSet {x : ℕ → UnitAddCircle | x n ∈ (⋃ k ∈ s, Metric.ball (x k) (1 / (k : ℝ)))ᶜ} := by
    rw [hset]
    exact measurableSet_indP s (measurable_pi_apply n)
  rw [← lintegral_indicator_one hmeas_set, ← hf_eq]
  have hdep : ∀ x y : ℕ → UnitAddCircle, (∀ i ∈ insert n s, x i = y i) → f x = f y := by
    intro x y hxy
    refine indP_congr ?_
    have hxn : x n = y n := hxy n (Finset.mem_insert_self n s)
    exact forall₂_congr fun j hj => by rw [hxn, hxy j (Finset.mem_insert_of_mem hj)]
  rw [lintegral_infinitePi_eq_lmarginal hf hdep, MeasureTheory.lmarginal_insert _ hf hns]
  have h_inner : ∀ a : UnitAddCircle,
      (∫⋯∫⁻_s, f ∂(fun _ : ℕ => (volume : Measure UnitAddCircle))) (Function.update (fun _ => 0) n a) =
        ∏ j ∈ s, ENNReal.ofReal (1 - min 1 (2 / (j : ℝ))) := by
    intro a
    rw [← lmarginal_indP s a (fun _ => 0)]
    simp only [lmarginal]
    congr 1 with y
    refine indP_congr ?_
    have hupd : Function.updateFinset (Function.update (fun _ : ℕ => (0 : UnitAddCircle)) n a) s y n = a := by
      simp [Function.updateFinset, hns]
    rw [hupd]
    exact forall₂_congr fun j hj => by simp [Function.updateFinset, hj]
  simp_rw [h_inner, lintegral_const, measure_univ, mul_one]
  rfl

private noncomputable def indPB (s' : Finset ℕ) (k n : ℕ) (c : UnitAddCircle) (r : ℝ) :
    (ℕ → UnitAddCircle) → ℝ≥0∞ :=
  {x : ℕ → UnitAddCircle | (∀ j ∈ s', x k + c ∉ Metric.ball (x j) (1 / (j : ℝ))) ∧
    x n ∈ Metric.ball (x k + c) r}.indicator 1

private lemma measurableSet_indPB (s' : Finset ℕ) (k n : ℕ) (c : UnitAddCircle) (r : ℝ) :
    MeasurableSet {x : ℕ → UnitAddCircle |
      (∀ j ∈ s', x k + c ∉ Metric.ball (x j) (1 / (j : ℝ))) ∧
      x n ∈ Metric.ball (x k + c) r} := by
  have hk_add : Measurable (fun x : ℕ → UnitAddCircle => x k + c) :=
    (measurable_pi_apply k).add measurable_const
  have h1 : MeasurableSet {x : ℕ → UnitAddCircle | ∀ j ∈ s', x k + c ∉ Metric.ball (x j) (1 / (j : ℝ))} :=
    measurableSet_indP s' hk_add
  have h2 : MeasurableSet {x : ℕ → UnitAddCircle | x n ∈ Metric.ball (x k + c) r} :=
    measurableSet_lt ((measurable_pi_apply n).dist hk_add) measurable_const
  rw [Set.ofPred_and]
  exact h1.inter h2

private lemma measurable_indPB (s' : Finset ℕ) (k n : ℕ) (c : UnitAddCircle) (r : ℝ) :
    Measurable (indPB s' k n c r) :=
  measurable_const.indicator (measurableSet_indPB s' k n c r)

private lemma indPB_congr {s' : Finset ℕ} {k n : ℕ} {c : UnitAddCircle} {r : ℝ} {x y : ℕ → UnitAddCircle}
    (h : ((∀ j ∈ s', x k + c ∉ Metric.ball (x j) (1 / (j : ℝ))) ∧ x n ∈ Metric.ball (x k + c) r) ↔
         ((∀ j ∈ s', y k + c ∉ Metric.ball (y j) (1 / (j : ℝ))) ∧ y n ∈ Metric.ball (y k + c) r)) :
    indPB s' k n c r x = indPB s' k n c r y := by
  unfold indPB
  by_cases hx : (∀ j ∈ s', x k + c ∉ Metric.ball (x j) (1 / (j : ℝ))) ∧ x n ∈ Metric.ball (x k + c) r
  · have hx' : x ∈ {x : ℕ → UnitAddCircle | (∀ j ∈ s', x k + c ∉ Metric.ball (x j) (1 / (j : ℝ))) ∧
        x n ∈ Metric.ball (x k + c) r} := hx
    have hy' : y ∈ {x : ℕ → UnitAddCircle | (∀ j ∈ s', x k + c ∉ Metric.ball (x j) (1 / (j : ℝ))) ∧
        x n ∈ Metric.ball (x k + c) r} := h.mp hx
    rw [Set.indicator_of_mem hx', Set.indicator_of_mem hy', Pi.one_apply, Pi.one_apply]
  · have hx' : x ∉ {x : ℕ → UnitAddCircle | (∀ j ∈ s', x k + c ∉ Metric.ball (x j) (1 / (j : ℝ))) ∧
        x n ∈ Metric.ball (x k + c) r} := hx
    have hy' : y ∉ {x : ℕ → UnitAddCircle | (∀ j ∈ s', x k + c ∉ Metric.ball (x j) (1 / (j : ℝ))) ∧
        x n ∈ Metric.ball (x k + c) r} := mt h.mpr hx
    rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hy']

private lemma prob_indP_ball_aux (s' : Finset ℕ) {k n : ℕ} (hk_not_s' : k ∉ s')
    (hkn : k ≠ n) (hn_not_s' : n ∉ s') (c : UnitAddCircle) (r : ℝ) :
    (Measure.infinitePi (fun _ : ℕ => (volume : Measure UnitAddCircle)))
      {x | (∀ j ∈ s', x k + c ∉ Metric.ball (x j) (1 / (j : ℝ))) ∧
           x n ∈ Metric.ball (x k + c) r} =
      ENNReal.ofReal (min 1 (2 * r)) *
        ∏ j ∈ s', ENNReal.ofReal (1 - min 1 (2 / (j : ℝ))) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := unitAddCircle_prob
  have hn_not_ins : n ∉ insert k s' := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hkn.symm, hn_not_s'⟩
  have hA_meas := measurableSet_indPB s' k n c r
  have hf := measurable_indPB s' k n c r
  rw [← lintegral_indicator_one hA_meas]
  change ∫⁻ x, indPB s' k n c r x ∂(Measure.infinitePi (fun _ : ℕ => (volume : Measure UnitAddCircle))) = _
  have hdep : ∀ x y : ℕ → UnitAddCircle, (∀ i ∈ insert n (insert k s'), x i = y i) →
      indPB s' k n c r x = indPB s' k n c r y := by
    intro x y hxy
    refine indPB_congr ?_
    have hxk : x k = y k := hxy k (Finset.mem_insert_of_mem (Finset.mem_insert_self k s'))
    have hxn : x n = y n := hxy n (Finset.mem_insert_self n _)
    rw [hxk, hxn]
    exact and_congr (forall₂_congr fun j hj => by
      rw [hxy j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))]) Iff.rfl
  rw [lintegral_infinitePi_eq_lmarginal hf hdep,
    MeasureTheory.lmarginal_insert' _ hf hn_not_ins]
  have h_n_step :
      (fun x : ℕ → UnitAddCircle => ∫⁻ a : UnitAddCircle, indPB s' k n c r (Function.update x n a) ∂volume) =
      fun x => ENNReal.ofReal (min 1 (2 * r)) * indP s' (x k + c) x := by
    ext x
    by_cases hs' : ∀ j ∈ s', x k + c ∉ Metric.ball (x j) (1 / (j : ℝ))
    · have hfn : (fun a : UnitAddCircle => indPB s' k n c r (Function.update x n a)) =
          (Metric.ball (x k + c) r).indicator 1 := by
        ext a
        have hupd : ∀ j ∈ s', Function.update x n a j = x j := by
          intro j hj
          have hjn : j ≠ n := fun h => hn_not_s' (by subst h; exact hj)
          exact Function.update_of_ne hjn a x
        have hmem_eq :
            ((∀ j ∈ s', Function.update x n a k + c ∉ Metric.ball (Function.update x n a j) (1 / (j : ℝ))) ∧
              Function.update x n a n ∈ Metric.ball (Function.update x n a k + c) r) ↔
            a ∈ Metric.ball (x k + c) r := by
          rw [Function.update_of_ne hkn, Function.update_self]
          exact ⟨fun h => h.2, fun h => ⟨fun j hj => by rw [hupd j hj]; exact hs' j hj, h⟩⟩
        by_cases ha : a ∈ Metric.ball (x k + c) r
        · have h1 : Function.update x n a ∈ {x : ℕ → UnitAddCircle |
              (∀ j ∈ s', x k + c ∉ Metric.ball (x j) (1 / (j : ℝ))) ∧ x n ∈ Metric.ball (x k + c) r} :=
            hmem_eq.mpr ha
          rw [indPB, Set.indicator_of_mem h1, Set.indicator_of_mem ha, Pi.one_apply, Pi.one_apply]
        · have h1 : Function.update x n a ∉ {x : ℕ → UnitAddCircle |
              (∀ j ∈ s', x k + c ∉ Metric.ball (x j) (1 / (j : ℝ))) ∧ x n ∈ Metric.ball (x k + c) r} :=
            mt hmem_eq.mp ha
          rw [indPB, Set.indicator_of_notMem h1, Set.indicator_of_notMem ha]
      rw [hfn, lintegral_indicator_one measurableSet_ball,
        volume_ball_unitAddCircle, indP_eq_one hs', mul_one]
    · have hfn : (fun a : UnitAddCircle => indPB s' k n c r (Function.update x n a)) = fun _ => 0 := by
        ext a
        have hnot : Function.update x n a ∉ {x : ℕ → UnitAddCircle |
            (∀ j ∈ s', x k + c ∉ Metric.ball (x j) (1 / (j : ℝ))) ∧ x n ∈ Metric.ball (x k + c) r} := by
          intro h
          apply hs'
          intro j hj
          have hjn : j ≠ n := fun h' => hn_not_s' (by subst h'; exact hj)
          have h1 := h.1 j hj
          rw [Function.update_of_ne hkn, Function.update_of_ne hjn] at h1
          exact h1
        rw [indPB, Set.indicator_of_notMem hnot]
      rw [hfn, lintegral_zero, indP_eq_zero hs', mul_zero]
  rw [h_n_step]
  have hm_mul : Measurable (fun x : ℕ → UnitAddCircle => ENNReal.ofReal (min 1 (2 * r)) * indP s' (x k + c) x) :=
    Measurable.const_mul (measurable_indP_fun s' ((measurable_pi_apply k).add measurable_const)) _
  rw [MeasureTheory.lmarginal_insert _ hm_mul hk_not_s']
  have h_k_step : ∀ a : UnitAddCircle,
      (∫⋯∫⁻_s', (fun x => ENNReal.ofReal (min 1 (2 * r)) * indP s' (x k + c) x)
        ∂(fun _ : ℕ => (volume : Measure UnitAddCircle))) (Function.update (fun _ => 0) k a) =
      ENNReal.ofReal (min 1 (2 * r)) *
        ∏ j ∈ s', ENNReal.ofReal (1 - min 1 (2 / (j : ℝ))) := by
    intro a
    simp only [lmarginal]
    have hfn : (fun y : (Π _ : s', UnitAddCircle) =>
        ENNReal.ofReal (min 1 (2 * r)) *
          indP s' (Function.updateFinset (Function.update (fun _ : ℕ => (0 : UnitAddCircle)) k a) s' y k + c)
            (Function.updateFinset (Function.update (fun _ : ℕ => (0 : UnitAddCircle)) k a) s' y)) =
        fun y => ENNReal.ofReal (min 1 (2 * r)) * indP s' (a + c) (Function.updateFinset (fun _ => 0) s' y) := by
      ext y
      congr 1
      refine indP_congr ?_
      have hupd : Function.updateFinset (Function.update (fun _ : ℕ => (0 : UnitAddCircle)) k a) s' y k = a := by
        simp [Function.updateFinset, hk_not_s']
      rw [hupd]
      exact forall₂_congr fun j hj => by simp [Function.updateFinset, hj]
    rw [hfn, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact lmarginal_indP s' (a + c) (fun _ => 0)
  simp_rw [h_k_step, lintegral_const, measure_univ, mul_one]

private lemma prob_boundary_hit {n₀ n : ℕ} {k : ℕ} (hk : k ∈ Finset.Ico n₀ n)
    (c : UnitAddCircle) (r : ℝ) :
    (Measure.infinitePi (fun _ : ℕ => (volume : Measure UnitAddCircle)))
      {x | x k + c ∈ (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ ∧
           x n ∈ Metric.ball (x k + c) r} ≤
      ENNReal.ofReal (min 1 (2 * r)) *
        ∏ j ∈ (Finset.Ico n₀ n).erase k, ENNReal.ofReal (1 - min 1 (2 / (j : ℝ))) := by
  let s' := (Finset.Ico n₀ n).erase k
  have hk_not_s' : k ∉ s' := Finset.notMem_erase k _
  have hn_not_s' : n ∉ s' := fun h => by
    have := Finset.mem_Ico.mp (Finset.mem_of_mem_erase h)
    omega
  have hkn : k ≠ n := by have := Finset.mem_Ico.mp hk; omega
  have hsub : {x : ℕ → UnitAddCircle |
      x k + c ∈ (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ ∧
      x n ∈ Metric.ball (x k + c) r} ⊆
      {x | (∀ j ∈ s', x k + c ∉ Metric.ball (x j) (1 / (j : ℝ))) ∧
        x n ∈ Metric.ball (x k + c) r} := by
    rintro x ⟨hxU, hxn⟩
    refine ⟨fun j hj => ?_, hxn⟩
    intro hmem
    apply hxU
    exact Set.mem_biUnion (Finset.mem_of_mem_erase hj) hmem
  exact (measure_mono hsub).trans_eq (prob_indP_ball_aux s' hk_not_s' hkn hn_not_s' c r)

private lemma prod_Ico_telescoping {n₀ n : ℕ} (hn₀ : 3 ≤ n₀) (hn : n₀ + 2 ≤ n) :
    ∏ j ∈ Finset.Ico n₀ n, (1 - min 1 (2 / (j : ℝ))) =
      ((n₀ - 2 : ℝ) * (n₀ - 1)) / ((n - 2 : ℝ) * (n - 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show Finset.Ico n₀ (n₀ + 2) = {n₀, n₀ + 1} from by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega]
    rw [Finset.prod_pair (by omega)]
    have h0 : (3 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
    have h1 : min 1 (2 / (n₀ : ℝ)) = 2 / n₀ :=
      min_eq_right (by rw [div_le_one (by linarith)]; linarith)
    have h2 : min 1 (2 / ((n₀ + 1 : ℕ) : ℝ)) = 2 / (n₀ + 1) := by
      push_cast
      exact min_eq_right (by rw [div_le_one (by linarith)]; linarith)
    rw [h1, h2, show ((n₀ + 2 : ℕ) : ℝ) - 2 = n₀ from by push_cast; ring,
      show ((n₀ + 2 : ℕ) : ℝ) - 1 = n₀ + 1 from by push_cast; ring]
    have hn0 : (n₀ : ℝ) ≠ 0 := by linarith
    have hn1 : (n₀ : ℝ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  | succ m hm ih =>
    rw [Finset.prod_Ico_succ_top (by omega), ih]
    have h0 : (3 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
    have hm' : (5 : ℝ) ≤ m := by exact_mod_cast (by omega : 5 ≤ m)
    have hmin : min 1 (2 / (m : ℝ)) = 2 / m :=
      min_eq_right (by rw [div_le_one (by linarith)]; linarith)
    rw [hmin, show ((m + 1 : ℕ) : ℝ) - 2 = m - 1 from by push_cast; ring,
      show ((m + 1 : ℕ) : ℝ) - 1 = m from by push_cast; ring]
    have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    field_simp

private lemma prod_Ico_le {n₀ n : ℕ} (hn₀ : 2 ≤ n₀) (hn : n₀ + 2 ≤ n) :
    ∏ j ∈ Finset.Ico n₀ n, ENNReal.ofReal (1 - min 1 (2 / (j : ℝ))) ≤
      ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1))) := by
  rcases eq_or_lt_of_le hn₀ with rfl | hn₀3
  · have h2 : 2 ∈ Finset.Ico 2 n := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hz : ENNReal.ofReal (1 - min 1 (2 / ((2 : ℕ) : ℝ))) = 0 := by norm_num
    rw [Finset.prod_eq_zero h2 hz]
    exact zero_le
  · have hnn : ∀ j ∈ Finset.Ico n₀ n, 0 ≤ 1 - min 1 (2 / (j : ℝ)) := fun _ _ =>
      sub_nonneg.mpr (min_le_left _ _)
    rw [← ENNReal.ofReal_prod_of_nonneg hnn, prod_Ico_telescoping hn₀3 hn]
    apply ENNReal.ofReal_le_ofReal
    have h0 : (3 : ℝ) ≤ n₀ := by exact_mod_cast hn₀3
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
    have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith

private lemma prod_Ico_erase_le {n₀ n : ℕ} (hn₀ : 2 ≤ n₀) (hn : n₀ + 2 ≤ n)
    {k : ℕ} (hk : k ∈ Finset.Ico n₀ n) :
    ∏ j ∈ (Finset.Ico n₀ n).erase k, ENNReal.ofReal (1 - min 1 (2 / (j : ℝ))) ≤
      3 * ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1))) := by
  rcases eq_or_lt_of_le hn₀ with rfl | hn₀3
  · rcases eq_or_ne k 2 with rfl | hk2
    · have her : (Finset.Ico 2 n).erase 2 = Finset.Ico 3 n := by
        ext j; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
      rw [her]
      rcases eq_or_lt_of_le hn with rfl | hn5
      · rw [show Finset.Ico 3 (2 + 2) = {3} from by
          ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega]
        simp only [Finset.prod_singleton]
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 from by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num
      · refine (prod_Ico_le (by omega) hn5).trans ?_
        have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn5
        have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
        have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 from by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_div_assoc']
        apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · have h2 : 2 ∈ (Finset.Ico 2 n).erase k :=
        Finset.mem_erase.mpr ⟨hk2.symm, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      have hz : ENNReal.ofReal (1 - min 1 (2 / ((2 : ℕ) : ℝ))) = 0 := by norm_num
      rw [Finset.prod_eq_zero h2 hz]
      exact zero_le
  · have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (by have := Finset.mem_Ico.mp hk; omega : 3 ≤ k)
    have hfac : 1 ≤ 3 * ENNReal.ofReal (1 - min 1 (2 / (k : ℝ))) := by
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by norm_num,
        show (3 : ℝ≥0∞) = ENNReal.ofReal 3 from by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      rw [min_eq_right (by rw [div_le_one (by linarith)]; linarith)]
      have hdiv : 2 / (k : ℝ) ≤ 2 / 3 := by
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk3
      linarith
    calc ∏ j ∈ (Finset.Ico n₀ n).erase k, ENNReal.ofReal (1 - min 1 (2 / (j : ℝ)))
        = 1 * ∏ j ∈ (Finset.Ico n₀ n).erase k, ENNReal.ofReal (1 - min 1 (2 / (j : ℝ))) := (one_mul _).symm
      _ ≤ (3 * ENNReal.ofReal (1 - min 1 (2 / (k : ℝ)))) *
            ∏ j ∈ (Finset.Ico n₀ n).erase k, ENNReal.ofReal (1 - min 1 (2 / (j : ℝ))) :=
          mul_le_mul_of_nonneg_right hfac zero_le
      _ = 3 * (ENNReal.ofReal (1 - min 1 (2 / (k : ℝ))) *
            ∏ j ∈ (Finset.Ico n₀ n).erase k, ENNReal.ofReal (1 - min 1 (2 / (j : ℝ)))) := mul_assoc _ _ _
      _ = 3 * ∏ j ∈ Finset.Ico n₀ n, ENNReal.ofReal (1 - min 1 (2 / (j : ℝ))) := by
          rw [Finset.mul_prod_erase (Finset.Ico n₀ n) (fun j => ENNReal.ofReal (1 - min 1 (2 / (j : ℝ)))) hk]
      _ ≤ 3 * ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1))) :=
          mul_le_mul_of_nonneg_left (prod_Ico_le hn₀ hn) (by positivity)

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, (f m - f (m + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

private lemma tsum_inv_sub_succ_le {n₀ : ℕ} (hn₀ : 2 ≤ n₀) :
    (∑' n : ℕ, if n₀ + 2 ≤ n then ENNReal.ofReal (1 / ((n - 2 : ℝ) * (n - 1))) else 0) ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  have hsum : ∑ i ∈ Finset.range N,
      (if n₀ + 2 ≤ i then ENNReal.ofReal (1 / ((i - 2 : ℝ) * (i - 1))) else 0) =
      ENNReal.ofReal (∑ i ∈ Finset.range N,
        if n₀ + 2 ≤ i then 1 / ((i - 2 : ℝ) * (i - 1)) else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · congr 1 with i
      split_ifs <;> simp
    · intro i _
      split_ifs with h
      · have hi : (4 : ℝ) ≤ i := by exact_mod_cast (by omega : 4 ≤ i)
        have h2 : (0 : ℝ) < (i : ℝ) - 2 := by linarith
        have h1 : (0 : ℝ) < (i : ℝ) - 1 := by linarith
        positivity
      · exact le_rfl
  rw [hsum, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rcases le_or_gt N (n₀ + 2) with hN | hN
  · have hzero : ∀ i ∈ Finset.range N, (if n₀ + 2 ≤ i then (1 / ((i - 2 : ℝ) * (i - 1))) else 0) = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      simp [show ¬ (n₀ + 2 ≤ i) by omega]
    rw [Finset.sum_eq_zero hzero]
    exact zero_le_one
  · have hfilter : Finset.filter (fun i => n₀ + 2 ≤ i) (Finset.range N) = Finset.Ico (n₀ + 2) N := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← Finset.sum_filter, hfilter]
    have hshift : ∑ i ∈ Finset.Ico (n₀ + 2) N, 1 / ((i - 2 : ℝ) * (i - 1)) =
        ∑ m ∈ Finset.Ico n₀ (N - 2), (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun i _ => i - 2) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
      · intro m hm
        refine ⟨m + 2, by simp only [Finset.mem_Ico] at hm ⊢; omega, by omega⟩
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        have hi4 : (4 : ℝ) ≤ i := by exact_mod_cast (by omega : 4 ≤ i)
        have hm_eq1 : ((i - 2 : ℕ) : ℝ) = (i : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        have hm_eq2 : ((i - 2 + 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
          rw [show i - 2 + 1 = i - 1 by omega, Nat.cast_sub (by omega)]; norm_num
        rw [hm_eq1, hm_eq2]
        have h2 : (i : ℝ) - 2 ≠ 0 := by linarith
        have h1 : (i : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring
    rw [hshift, sum_Ico_sub_succ (fun m => 1 / (m : ℝ)) (by omega)]
    have hn₀' : (2 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
    have hsub1 : (1 : ℝ) / (n₀ : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hsub2 : (0 : ℝ) ≤ 1 / ((N - 2 : ℕ) : ℝ) := by positivity
    linarith
end

theorem OMA.solution : type_of% @OMA.S_mo_485791.main := by
  classical
  intro n₀ hn₀
  have hn₀2 : 2 ≤ n₀ := hn₀
  let μ : Measure (ℕ → UnitAddCircle) :=
    Measure.infinitePi (fun _ : ℕ => (volume : Measure UnitAddCircle))
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := unitAddCircle_prob
  have : IsProbabilityMeasure μ := inferInstance
  let F : ℕ → Set (ℕ → UnitAddCircle) := fun n =>
    ⋃ k ∈ Finset.Ico n₀ n,
      ({x | x k + ((1 / (k : ℝ) : ℝ) : UnitAddCircle) ∈
          (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ} ∪
       {x | x k + ((-(1 / (k : ℝ)) : ℝ) : UnitAddCircle) ∈
          (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ})
  have hF_meas : ∀ n, MeasurableSet (F n) := fun n => by
    refine Finset.measurableSet_biUnion _ fun k _ => MeasurableSet.union ?_ ?_
    · have : {x : ℕ → UnitAddCircle | x k + ((1 / (k : ℝ) : ℝ) : UnitAddCircle) ∈
          (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ} =
          {x | ∀ j ∈ Finset.Ico n₀ n, x k + ((1 / (k : ℝ) : ℝ) : UnitAddCircle) ∉
            Metric.ball (x j) (1 / (j : ℝ))} := by ext x; simp
      rw [this]
      exact measurableSet_indP _ ((measurable_pi_apply k).add measurable_const)
    · have : {x : ℕ → UnitAddCircle | x k + ((-(1 / (k : ℝ)) : ℝ) : UnitAddCircle) ∈
          (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ} =
          {x | ∀ j ∈ Finset.Ico n₀ n, x k + ((-(1 / (k : ℝ)) : ℝ) : UnitAddCircle) ∉
            Metric.ball (x j) (1 / (j : ℝ))} := by ext x; simp
      rw [this]
      exact measurableSet_indP _ ((measurable_pi_apply k).add measurable_const)
  have hF_cov : ∀ n, n₀ + 1 ≤ n → ∀ x, x ∉ F n →
      ∀ t : UnitAddCircle, ∃ j ∈ Finset.Ico n₀ n, t ∈ Metric.ball (x j) (1 / (j : ℝ)) := by
    intro n hn x hxF t
    by_contra hnot
    push Not at hnot
    have htU : t ∈ (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ := by
      simpa using hnot
    have hp : x n₀ ∉ (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ := by
      simp only [Set.mem_compl_iff, not_not, Set.mem_iUnion, exists_prop]
      refine ⟨n₀, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, Metric.mem_ball_self (by positivity)⟩
    have hball : t ∈ Metric.ball (x n₀) 1 := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hle := AddCircle.norm_le_half_period 1 one_ne_zero (x := t - x n₀)
      norm_num at hle
      linarith
    obtain ⟨k, hk, s, hsU, _⟩ := boundary_hit hn₀2 x (x n₀) zero_lt_one hp ⟨t, hball, htU⟩
    apply hxF
    refine Set.mem_biUnion hk ?_
    cases s
    · exact Or.inr hsU
    · exact Or.inl hsU
  have hF_null : μ (⋂ n ≥ n₀ + 2, F n) = 0 := by
    have hle : ∀ n, n₀ + 2 ≤ n →
        μ (F n) ≤ ENNReal.ofReal (6 * (n₀ : ℝ) ^ 2 * n / ((n - 2 : ℝ) * (n - 1))) := by
      intro n hn
      have hunion : μ (F n) ≤ ∑ k ∈ Finset.Ico n₀ n,
          (μ {x | x k + ((1 / (k : ℝ) : ℝ) : UnitAddCircle) ∈
              (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ} +
           μ {x | x k + ((-(1 / (k : ℝ)) : ℝ) : UnitAddCircle) ∈
              (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ}) := by
        refine (measure_biUnion_finset_le _ _).trans ?_
        exact Finset.sum_le_sum fun k _ => measure_union_le _ _
      have hterm : ∀ k ∈ Finset.Ico n₀ n, ∀ c : UnitAddCircle,
          μ {x | x k + c ∈ (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ} ≤
            3 * ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1))) := by
        intro k hk c
        have hball : ∀ x : ℕ → UnitAddCircle, x n ∈ Metric.ball (x k + c) 1 := fun x => by
          rw [Metric.mem_ball, dist_eq_norm]
          have hle' := AddCircle.norm_le_half_period 1 one_ne_zero (x := x n - (x k + c))
          norm_num at hle'
          linarith
        have hsub : {x : ℕ → UnitAddCircle | x k + c ∈ (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ} =
            {x | x k + c ∈ (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ ∧
              x n ∈ Metric.ball (x k + c) 1} := by
          ext x; exact ⟨fun h => ⟨h, hball x⟩, fun h => h.1⟩
        rw [hsub]
        refine (prob_boundary_hit hk c 1).trans ?_
        rw [show min (1 : ℝ) (2 * 1) = 1 from by norm_num, ENNReal.ofReal_one, one_mul]
        exact prod_Ico_erase_le hn₀2 hn hk
      calc μ (F n)
          ≤ ∑ _k ∈ Finset.Ico n₀ n,
              (3 * ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1))) +
               3 * ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1)))) :=
            hunion.trans (Finset.sum_le_sum fun k hk => add_le_add (hterm k hk _) (hterm k hk _))
        _ = (Finset.Ico n₀ n).card •
              (6 * ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1)))) := by
            rw [Finset.sum_const]; ring_nf
        _ ≤ (n : ℝ≥0∞) * (6 * ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1)))) := by
            rw [nsmul_eq_mul, Nat.card_Ico]
            gcongr
            exact_mod_cast Nat.sub_le n n₀
        _ = ENNReal.ofReal (6 * (n₀ : ℝ) ^ 2 * n / ((n - 2 : ℝ) * (n - 1))) := by
            rw [show (n : ℝ≥0∞) = ENNReal.ofReal n from by simp,
              show (6 : ℝ≥0∞) = ENNReal.ofReal 6 from by norm_num,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have htend : Filter.Tendsto
        (fun n : ℕ => ENNReal.ofReal (6 * (n₀ : ℝ) ^ 2 * n / ((n - 2 : ℝ) * (n - 1))))
        Filter.atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds (x := 24 * (n₀ : ℝ) ^ 2) |>.div_atTop tendsto_natCast_atTop_atTop) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 4] with n hn4
        have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
        have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        positivity
      · filter_upwards [Filter.eventually_ge_atTop 4] with n hn4
        have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
        have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        have hn2_le : (n : ℝ) ≤ 2 * ((n : ℝ) - 2) := by linarith
        have hn1_le : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by linarith
        have hnn : (n : ℝ) * (n : ℝ) ≤ 4 * (((n : ℝ) - 2) * ((n : ℝ) - 1)) := by nlinarith
        nlinarith [sq_nonneg (n₀ : ℝ), hnn]
    refine le_antisymm ?_ (by positivity)
    refine ge_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop (n₀ + 2)] with n hn
    exact (measure_mono (Set.biInter_subset_of_mem hn)).trans (hle n hn)
  let E : ℕ → Set (ℕ → UnitAddCircle) := fun n =>
    {x | x n ∈ (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ} ∪
    ⋃ k ∈ Finset.Ico n₀ n,
      ({x | x k + ((1 / (k : ℝ) : ℝ) : UnitAddCircle) ∈
          (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ ∧
          x n ∈ Metric.ball (x k + ((1 / (k : ℝ) : ℝ) : UnitAddCircle)) (1 / (n : ℝ))} ∪
       {x | x k + ((-(1 / (k : ℝ)) : ℝ) : UnitAddCircle) ∈
          (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ ∧
          x n ∈ Metric.ball (x k + ((-(1 / (k : ℝ)) : ℝ) : UnitAddCircle)) (1 / (n : ℝ))})
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n => by
    refine MeasurableSet.union ?_ (Finset.measurableSet_biUnion _ fun k _ => MeasurableSet.union ?_ ?_)
    · have : {x : ℕ → UnitAddCircle | x n ∈ (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ} =
          {x | ∀ j ∈ Finset.Ico n₀ n, x n ∉ Metric.ball (x j) (1 / (j : ℝ))} := by ext x; simp
      rw [this]
      exact measurableSet_indP _ (measurable_pi_apply n)
    · have : {x : ℕ → UnitAddCircle |
          x k + ((1 / (k : ℝ) : ℝ) : UnitAddCircle) ∈
            (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ ∧
          x n ∈ Metric.ball (x k + ((1 / (k : ℝ) : ℝ) : UnitAddCircle)) (1 / (n : ℝ))} =
          {x | (∀ j ∈ Finset.Ico n₀ n, x k + ((1 / (k : ℝ) : ℝ) : UnitAddCircle) ∉
            Metric.ball (x j) (1 / (j : ℝ))) ∧
            x n ∈ Metric.ball (x k + ((1 / (k : ℝ) : ℝ) : UnitAddCircle)) (1 / (n : ℝ))} := by
        ext x; simp
      rw [this]
      exact measurableSet_indPB _ k n _ _
    · have : {x : ℕ → UnitAddCircle |
          x k + ((-(1 / (k : ℝ)) : ℝ) : UnitAddCircle) ∈
            (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ ∧
          x n ∈ Metric.ball (x k + ((-(1 / (k : ℝ)) : ℝ) : UnitAddCircle)) (1 / (n : ℝ))} =
          {x | (∀ j ∈ Finset.Ico n₀ n, x k + ((-(1 / (k : ℝ)) : ℝ) : UnitAddCircle) ∉
            Metric.ball (x j) (1 / (j : ℝ))) ∧
            x n ∈ Metric.ball (x k + ((-(1 / (k : ℝ)) : ℝ) : UnitAddCircle)) (1 / (n : ℝ))} := by
        ext x; simp
      rw [this]
      exact measurableSet_indPB _ k n _ _
  have hE_le : ∀ n, n₀ + 2 ≤ n →
      μ (E n) ≤ ENNReal.ofReal (13 * (n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1))) := by
    intro n hn
    have h1 : μ {x | x n ∈ (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ} ≤
        ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1))) := by
      rw [prob_uncovered_point]
      exact prod_Ico_le hn₀2 hn
    have h2 : μ (⋃ k ∈ Finset.Ico n₀ n,
        ({x | x k + ((1 / (k : ℝ) : ℝ) : UnitAddCircle) ∈
            (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ ∧
            x n ∈ Metric.ball (x k + ((1 / (k : ℝ) : ℝ) : UnitAddCircle)) (1 / (n : ℝ))} ∪
         {x | x k + ((-(1 / (k : ℝ)) : ℝ) : UnitAddCircle) ∈
            (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ ∧
            x n ∈ Metric.ball (x k + ((-(1 / (k : ℝ)) : ℝ) : UnitAddCircle)) (1 / (n : ℝ))})) ≤
        12 * ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1))) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.Ico n₀ n, ∀ c : UnitAddCircle,
          μ {x | x k + c ∈ (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ ∧
              x n ∈ Metric.ball (x k + c) (1 / (n : ℝ))} ≤
            ENNReal.ofReal (2 / (n : ℝ)) * (3 * ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1)))) := by
        intro k hk c
        refine (prob_boundary_hit hk c (1 / (n : ℝ))).trans ?_
        refine mul_le_mul' ?_ (prod_Ico_erase_le hn₀2 hn hk)
        apply ENNReal.ofReal_le_ofReal
        rw [mul_one_div]
        exact min_le_right _ _
      calc ∑ k ∈ Finset.Ico n₀ n, μ ({x | x k + ((1 / (k : ℝ) : ℝ) : UnitAddCircle) ∈
              (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ ∧
              x n ∈ Metric.ball (x k + ((1 / (k : ℝ) : ℝ) : UnitAddCircle)) (1 / (n : ℝ))} ∪
             {x | x k + ((-(1 / (k : ℝ)) : ℝ) : UnitAddCircle) ∈
              (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ ∧
              x n ∈ Metric.ball (x k + ((-(1 / (k : ℝ)) : ℝ) : UnitAddCircle)) (1 / (n : ℝ))})
          ≤ ∑ k ∈ Finset.Ico n₀ n,
              (ENNReal.ofReal (2 / (n : ℝ)) * (3 * ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1)))) +
               ENNReal.ofReal (2 / (n : ℝ)) * (3 * ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1))))) := by
            refine Finset.sum_le_sum fun k hk => (measure_union_le _ _).trans (add_le_add (hterm k hk _) (hterm k hk _))
        _ = (Finset.Ico n₀ n).card •
              (6 * ENNReal.ofReal (2 / (n : ℝ)) * ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1)))) := by
            rw [Finset.sum_const]; ring_nf
        _ ≤ (n : ℝ≥0∞) * (6 * ENNReal.ofReal (2 / (n : ℝ)) * ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1)))) := by
            rw [nsmul_eq_mul, Nat.card_Ico]
            gcongr
            exact_mod_cast Nat.sub_le n n₀
        _ = 12 * ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1))) := by
            have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            have hn_pos : (0 : ℝ) ≤ n := by positivity
            have h62 : ENNReal.ofReal 6 * ENNReal.ofReal (2 / (n : ℝ)) * ENNReal.ofReal (n : ℝ) =
                ENNReal.ofReal 12 := by
              rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp; ring
            calc (n : ℝ≥0∞) * (6 * ENNReal.ofReal (2 / (n : ℝ)) *
                    ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1))))
                = (ENNReal.ofReal 6 * ENNReal.ofReal (2 / (n : ℝ)) * ENNReal.ofReal (n : ℝ)) *
                    ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1))) := by
                    rw [show (n : ℝ≥0∞) = ENNReal.ofReal n from by simp,
                      show (6 : ℝ≥0∞) = ENNReal.ofReal 6 from by norm_num]; ring
              _ = 12 * ENNReal.ofReal ((n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1))) := by
                    rw [h62, show (12 : ℝ≥0∞) = ENNReal.ofReal 12 from by norm_num]
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add h1 h2).trans_eq ?_
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
    have hsub2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have hsub1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    rw [show (12 : ℝ≥0∞) = ENNReal.ofReal 12 from by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have h_compl : ∀ᵐ x ∂μ, x ∉ ⋂ n ≥ n₀ + 2, F n := by
    rw [ae_iff]
    convert hF_null using 2
    ext x; simp
  refine (lintegral_mono_ae (g := fun x => 2 + ∑' n : ℕ, if n₀ + 2 ≤ n then (E n).indicator (1 : (ℕ → UnitAddCircle) → ℝ≥0∞) x else 0) ?_).trans_lt ?_
  · filter_upwards [h_compl] with x hx
    simp only [Set.mem_iInter, not_forall] at hx
    obtain ⟨N, hN, hxN⟩ := hx
    have hcov := hF_cov N (by omega) x hxN
    let s := (Finset.Ico n₀ N).filter
      (fun n => (Metric.ball (x n) (1 / (n : ℝ)) ∩
        (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ).Nonempty)
    have hs_cov : ∀ t : UnitAddCircle, ∃ n ∈ s, t ∈ Metric.ball (x n) (1 / (n : ℝ)) := by
      intro t
      have hne : {n ∈ Finset.Ico n₀ N | t ∈ Metric.ball (x n) (1 / (n : ℝ))}.Nonempty := by
        obtain ⟨n, hn, htn⟩ := hcov t
        exact ⟨n, Finset.mem_filter.mpr ⟨hn, htn⟩⟩
      let n := ({n ∈ Finset.Ico n₀ N | t ∈ Metric.ball (x n) (1 / (n : ℝ))}).min' hne
      have hn_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      refine ⟨n, Finset.mem_filter.mpr ⟨hn_mem.1, ⟨t, hn_mem.2, ?_⟩⟩, hn_mem.2⟩
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro j hj htj
      have hj_mem : j ∈ {n ∈ Finset.Ico n₀ N | t ∈ Metric.ball (x n) (1 / (n : ℝ))} := by
        simp only [Finset.mem_filter, Finset.mem_Ico] at hn_mem hj ⊢
        exact ⟨⟨hj.1, hj.2.trans hn_mem.1.2⟩, htj⟩
      have hle' := Finset.min'_le _ j hj_mem
      have hj' := (Finset.mem_Ico.mp hj).2
      omega
    have hs_ge : ∀ n ∈ s, n₀ ≤ n := fun n hn => (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
    have hsub_le : sInf {k : ℝ≥0∞ | ∃ s' : Finset ℕ, k = s'.card ∧ (∀ n ∈ s', n₀ ≤ n) ∧
        ∀ t : UnitAddCircle, ∃ n ∈ s', t ∈ Metric.ball (x n) (1 / (n : ℝ))} ≤ s.card :=
      sInf_le ⟨s, rfl, hs_ge, hs_cov⟩
    have h_bound : sInf {k : ℝ≥0∞ | ∃ s' : Finset ℕ, k = s'.card ∧ (∀ n ∈ s', n₀ ≤ n) ∧
        ∀ t : UnitAddCircle, ∃ n ∈ s', t ∈ Metric.ball (x n) (1 / (n : ℝ))} ≤
        2 + ∑' n : ℕ, if n₀ + 2 ≤ n then (E n).indicator (1 : (ℕ → UnitAddCircle) → ℝ≥0∞) x else 0 := by
      refine hsub_le.trans ?_
      have hsplit : s.card = (s.filter (· < n₀ + 2)).card + (s.filter (n₀ + 2 ≤ ·)).card := by
        rw [← Finset.card_filter_add_card_filter_not (p := (· < n₀ + 2))]
        congr 2; ext n; simp [not_lt]
      have hcard1 : ((s.filter (· < n₀ + 2)).card : ℝ≥0∞) ≤ 2 := by
        have : s.filter (· < n₀ + 2) ⊆ Finset.Ico n₀ (n₀ + 2) := fun n hn => by
          simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
          exact ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hn.1).1).1, hn.2⟩
        exact_mod_cast (Finset.card_le_card this).trans (by simp [Nat.card_Ico])
      have hcard2 : ((s.filter (n₀ + 2 ≤ ·)).card : ℝ≥0∞) ≤
          ∑' n : ℕ, if n₀ + 2 ≤ n then (E n).indicator (1 : (ℕ → UnitAddCircle) → ℝ≥0∞) x else 0 := by
        have hinE : ∀ n ∈ s.filter (n₀ + 2 ≤ ·), x ∈ E n := fun n hn => by
          have hn' := Finset.mem_filter.mp hn
          have hns := Finset.mem_filter.mp hn'.1
          have hn_ge : 2 ≤ n := by omega
          by_cases hxn : x n ∈ (⋃ j ∈ Finset.Ico n₀ n, Metric.ball (x j) (1 / (j : ℝ)))ᶜ
          · exact Or.inl hxn
          · obtain ⟨k, hk, b, hkbU, hkbn⟩ := boundary_hit hn₀2 x (x n) (by positivity) hxn hns.2
            refine Or.inr (Set.mem_biUnion hk ?_)
            cases b
            · exact Or.inr ⟨hkbU, hkbn⟩
            · exact Or.inl ⟨hkbU, hkbn⟩
        calc ((s.filter (n₀ + 2 ≤ ·)).card : ℝ≥0∞)
            = ∑ _n ∈ s.filter (n₀ + 2 ≤ ·), (1 : ℝ≥0∞) := by simp
          _ = ∑ n ∈ s.filter (n₀ + 2 ≤ ·),
                (if n₀ + 2 ≤ n then (E n).indicator (1 : (ℕ → UnitAddCircle) → ℝ≥0∞) x else 0) := by
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [if_pos (Finset.mem_filter.mp hn).2, Set.indicator_of_mem (hinE n hn), Pi.one_apply]
          _ ≤ ∑' n : ℕ, (if n₀ + 2 ≤ n then (E n).indicator (1 : (ℕ → UnitAddCircle) → ℝ≥0∞) x else 0) :=
              ENNReal.sum_le_tsum _
      rw [hsplit, Nat.cast_add]
      exact add_le_add hcard1 hcard2
    exact h_bound
  have hmeas_term : ∀ n : ℕ, AEMeasurable (fun x : ℕ → UnitAddCircle =>
      if n₀ + 2 ≤ n then (E n).indicator (1 : (ℕ → UnitAddCircle) → ℝ≥0∞) x else 0) μ := fun n => by
    by_cases hn : n₀ + 2 ≤ n
    · simp only [hn, ↓reduceIte]
      exact (measurable_const.indicator (hE_meas n)).aemeasurable
    · simp only [hn, ↓reduceIte]
      exact aemeasurable_const
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum hmeas_term]
  refine ENNReal.add_lt_top.mpr ⟨by norm_num, ?_⟩
  have hterm_le : ∀ n : ℕ,
      (∫⁻ x, (if n₀ + 2 ≤ n then (E n).indicator (1 : (ℕ → UnitAddCircle) → ℝ≥0∞) x else 0) ∂μ) ≤
        if n₀ + 2 ≤ n then ENNReal.ofReal (13 * (n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1))) else 0 := by
    intro n
    by_cases hn : n₀ + 2 ≤ n
    · simp only [hn, ↓reduceIte]
      rw [lintegral_indicator_one (hE_meas n)]
      exact hE_le n hn
    · simp [hn]
  refine (ENNReal.tsum_le_tsum hterm_le).trans_lt ?_
  have hmul : (∑' n : ℕ, if n₀ + 2 ≤ n then ENNReal.ofReal (13 * (n₀ : ℝ) ^ 2 / ((n - 2 : ℝ) * (n - 1))) else 0) =
      ENNReal.ofReal (13 * (n₀ : ℝ) ^ 2) *
        ∑' n : ℕ, if n₀ + 2 ≤ n then ENNReal.ofReal (1 / ((n - 2 : ℝ) * (n - 1))) else 0 := by
    rw [← ENNReal.tsum_mul_left]
    congr 1 with n
    by_cases hn : n₀ + 2 ≤ n
    · simp only [hn, ↓reduceIte, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 13 * (n₀ : ℝ) ^ 2)]
      congr 1; ring
    · simp [hn]
  rw [hmul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (tsum_inv_sub_succ_le hn₀2) ENNReal.one_lt_top)
