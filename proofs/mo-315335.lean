import OMAStatements.S_mo_315335
import Mathlib.Topology.UrysohnsBounded

open OMA.S_mo_315335 ZeroAtInfty Filter Topology

private lemma urysohn_c0 {K : Type} [TopologicalSpace K] [LocallyCompactSpace K] [T2Space K]
    (x : K) {W : Set K} (hW : IsOpen W) (hx : x ∈ W) :
    ∃ f : C₀(K, ℝ), f x = 1 ∧ (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ y ∉ W, f y = 0) := by
  obtain ⟨C, hC_comp, hxC, hCW⟩ := exists_compact_subset hW hx
  obtain ⟨g, hg0, hg1, hg_icc⟩ := exists_continuous_zero_one_of_isCompact
    (isCompact_singleton (x := x)) isOpen_interior.isClosed_compl
    (Set.disjoint_singleton_left.mpr (Set.notMem_compl_iff.mpr hxC))
  let f_cont : C(K, ℝ) := ContinuousMap.const K 1 - g
  have hf_zero_outside : ∀ y ∉ C, f_cont y = 0 := by
    intro y hyC
    have hy_not_int : y ∈ (interior C)ᶜ := fun h => hyC (interior_subset h)
    simp [f_cont, hg1 hy_not_int]
  have hf_cocompact : Tendsto f_cont (cocompact K) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    refine Eventually.mono (mem_cocompact.mpr ⟨C, hC_comp, Set.Subset.rfl⟩) ?_
    intro y hy
    exact (hf_zero_outside y hy).symm
  refine ⟨⟨f_cont, hf_cocompact⟩, ?_, ?_, ?_⟩
  · have hgx : g x = 0 := hg0 (Set.mem_singleton x)
    change 1 - g x = 1
    linarith
  · intro y
    obtain ⟨h0, h1⟩ := hg_icc y
    change 1 - g y ∈ Set.Icc 0 1
    exact ⟨by linarith, by linarith⟩
  · intro y hyW
    exact hf_zero_outside y fun hyC => hyW (hCW hyC)

private lemma c0_norm_le {K : Type} [TopologicalSpace K] (f : C₀(K, ℝ)) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x, |f x| ≤ M) : ‖f‖ ≤ M := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hM).mpr fun x => by
    simpa [Real.norm_eq_abs] using h x

private lemma c0_abs_le_norm {K : Type} [TopologicalSpace K] (f : C₀(K, ℝ)) (x : K) :
    |f x| ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm f.toBCF x

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315335.main) := by
  rintro ⟨K, _, hLC, hT2, hConn, E, ⟨_, F, hEF, hmax⟩, hE_ne_bot, hE_ne_top⟩
  have hF_ne_bot : F ≠ ⊥ := by
    intro hF
    apply hE_ne_top
    have h_eq : E ⊔ F = ⊤ := hEF.codisjoint.eq_top
    simpa [hF] using h_eq
  let P : C₀(K, ℝ) →ₗ[ℝ] C₀(K, ℝ) := E.subtype.comp (E.projectionOnto F hEF)
  have hP_mem : ∀ f : C₀(K, ℝ), P f ∈ E := fun f => (E.projectionOnto F hEF f).2
  have hP_left : ∀ u ∈ E, P u = u := by
    intro u hu
    change ((E.projectionOnto F hEF u : E) : C₀(K, ℝ)) = u
    rw [Submodule.projectionOnto_apply_left hEF ⟨u, hu⟩]
  have hP_right : ∀ v ∈ F, P v = 0 := by
    intro v hv
    change ((E.projectionOnto F hEF v : E) : C₀(K, ℝ)) = 0
    rw [Submodule.projectionOnto_apply_right hEF ⟨v, hv⟩]
    rfl
  have hQ_mem : ∀ f : C₀(K, ℝ), f - P f ∈ F := by
    intro f
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hEF.codisjoint.eq_top ▸ Submodule.mem_top (x := f))
    have hPf : P f = u := by
      rw [← huv, map_add, hP_left u hu, hP_right v hv, add_zero]
    rw [hPf, ← huv, add_sub_cancel_left]
    exact hv
  have hPQ_norm : ∀ f : C₀(K, ℝ), ‖P f‖ ≤ ‖f‖ ∧ ‖f - P f‖ ≤ ‖f‖ := by
    intro f
    have h := hmax (P f) (hP_mem f) (f - P f) (hQ_mem f)
    rw [add_sub_cancel] at h
    rw [h]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  let α : K → ℝ := fun x => sSup {r : ℝ | ∃ u ∈ E, ‖u‖ ≤ 1 ∧ u x = r}
  let β : K → ℝ := fun x => sSup {r : ℝ | ∃ v ∈ F, ‖v‖ ≤ 1 ∧ v x = r}
  have hα_bdd : ∀ x, BddAbove {r : ℝ | ∃ u ∈ E, ‖u‖ ≤ 1 ∧ u x = r} := fun x =>
    ⟨1, by rintro _ ⟨u, _, hu1, rfl⟩; exact (le_abs_self _).trans ((c0_abs_le_norm u x).trans hu1)⟩
  have hβ_bdd : ∀ x, BddAbove {r : ℝ | ∃ v ∈ F, ‖v‖ ≤ 1 ∧ v x = r} := fun x =>
    ⟨1, by rintro _ ⟨v, _, hv1, rfl⟩; exact (le_abs_self _).trans ((c0_abs_le_norm v x).trans hv1)⟩
  have hα_ne : ∀ x, {r : ℝ | ∃ u ∈ E, ‖u‖ ≤ 1 ∧ u x = r}.Nonempty := fun x =>
    ⟨0, 0, E.zero_mem, by simp, rfl⟩
  have hβ_ne : ∀ x, {r : ℝ | ∃ v ∈ F, ‖v‖ ≤ 1 ∧ v x = r}.Nonempty := fun x =>
    ⟨0, 0, F.zero_mem, by simp, rfl⟩
  have hα_nonneg : ∀ x, 0 ≤ α x := fun x => le_csSup (hα_bdd x) ⟨0, E.zero_mem, by simp, rfl⟩
  have hβ_nonneg : ∀ x, 0 ≤ β x := fun x => le_csSup (hβ_bdd x) ⟨0, F.zero_mem, by simp, rfl⟩
  have hα_abs : ∀ x (u : C₀(K, ℝ)), u ∈ E → |u x| ≤ α x * ‖u‖ := by
    intro x u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have h1 : ‖‖u‖⁻¹ • u‖ ≤ 1 := by simp [norm_smul, inv_mul_cancel₀ hnorm.ne']
      have h2 : ‖-(‖u‖⁻¹ • u)‖ ≤ 1 := by simpa using h1
      have hpos : (‖u‖⁻¹ • u) x ≤ α x :=
        le_csSup (hα_bdd x) ⟨‖u‖⁻¹ • u, E.smul_mem _ hu, h1, rfl⟩
      have hneg : (-(‖u‖⁻¹ • u)) x ≤ α x :=
        le_csSup (hα_bdd x) ⟨-(‖u‖⁻¹ • u), E.neg_mem (E.smul_mem _ hu), h2, rfl⟩
      have habs : |‖u‖⁻¹ * u x| ≤ α x := by
        rw [abs_le]
        exact ⟨by simpa using neg_le_neg hneg, by simpa using hpos⟩
      rw [abs_mul, abs_of_pos (inv_pos.mpr hnorm)] at habs
      exact ((inv_mul_le_iff₀ hnorm).mp habs).trans_eq (mul_comm _ _)
  have hβ_abs : ∀ x (v : C₀(K, ℝ)), v ∈ F → |v x| ≤ β x * ‖v‖ := by
    intro x v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have h1 : ‖‖v‖⁻¹ • v‖ ≤ 1 := by simp [norm_smul, inv_mul_cancel₀ hnorm.ne']
      have h2 : ‖-(‖v‖⁻¹ • v)‖ ≤ 1 := by simpa using h1
      have hpos : (‖v‖⁻¹ • v) x ≤ β x :=
        le_csSup (hβ_bdd x) ⟨‖v‖⁻¹ • v, F.smul_mem _ hv, h1, rfl⟩
      have hneg : (-(‖v‖⁻¹ • v)) x ≤ β x :=
        le_csSup (hβ_bdd x) ⟨-(‖v‖⁻¹ • v), F.neg_mem (F.smul_mem _ hv), h2, rfl⟩
      have habs : |‖v‖⁻¹ * v x| ≤ β x := by
        rw [abs_le]
        exact ⟨by simpa using neg_le_neg hneg, by simpa using hpos⟩
      rw [abs_mul, abs_of_pos (inv_pos.mpr hnorm)] at habs
      exact ((inv_mul_le_iff₀ hnorm).mp habs).trans_eq (mul_comm _ _)
  have h_sum_eq : ∀ x, α x + β x = 1 := by
    intro x
    apply le_antisymm
    · rw [← le_sub_iff_add_le]
      refine csSup_le (hα_ne x) ?_
      rintro r ⟨u, hu, hu1, rfl⟩
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
      refine csSup_le (hβ_ne x) ?_
      rintro s ⟨v, hv, hv1, rfl⟩
      have h_uv : ‖u + v‖ ≤ 1 := by rw [hmax u hu v hv]; exact max_le hu1 hv1
      have h_le : u x + v x ≤ 1 := (le_abs_self _).trans ((c0_abs_le_norm (u + v) x).trans h_uv)
      linarith
    · obtain ⟨f, hfx, hf_icc, -⟩ := urysohn_c0 x isOpen_univ trivial
      have hf1 : ‖f‖ ≤ 1 := c0_norm_le f zero_le_one fun y =>
        abs_le.mpr ⟨by linarith [(hf_icc y).1], (hf_icc y).2⟩
      have hP1 : (P f) x ≤ α x :=
        le_csSup (hα_bdd x) ⟨P f, hP_mem f, (hPQ_norm f).1.trans hf1, rfl⟩
      have hQ1 : (f - P f) x ≤ β x :=
        le_csSup (hβ_bdd x) ⟨f - P f, hQ_mem f, (hPQ_norm f).2.trans hf1, rfl⟩
      have hsum : (P f) x + (f - P f) x = 1 := by simp [hfx]
      linarith
  have h_dichotomy : ∀ x, α x = 0 ∨ β x = 0 := by
    intro x
    by_contra h_both
    push Not at h_both
    have hα_pos : 0 < α x := lt_of_le_of_ne (hα_nonneg x) (Ne.symm h_both.1)
    have hβ_pos : 0 < β x := lt_of_le_of_ne (hβ_nonneg x) (Ne.symm h_both.2)
    let φ₁ : C₀(K, ℝ) → ℝ := fun h => (P h) x / α x
    let φ₂ : C₀(K, ℝ) → ℝ := fun h => (h - P h) x / β x
    have hφ₁_bound : ∀ h, |φ₁ h| ≤ ‖h‖ := by
      intro h
      rw [abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos]
      calc |(P h) x| ≤ α x * ‖P h‖ := hα_abs x (P h) (hP_mem h)
        _ ≤ α x * ‖h‖ := by gcongr; exact (hPQ_norm h).1
        _ = ‖h‖ * α x := mul_comm _ _
    have hφ₂_bound : ∀ h, |φ₂ h| ≤ ‖h‖ := by
      intro h
      rw [abs_div, abs_of_pos hβ_pos, div_le_iff₀ hβ_pos]
      calc |(h - P h) x| ≤ β x * ‖h - P h‖ := hβ_abs x (h - P h) (hQ_mem h)
        _ ≤ β x * ‖h‖ := by gcongr; exact (hPQ_norm h).2
        _ = ‖h‖ * β x := mul_comm _ _
    have hφ₁_one : ∀ f : C₀(K, ℝ), f x = 1 → ‖f‖ ≤ 1 → φ₁ f = 1 := by
      intro f hfx hf1
      have h1 : φ₁ f ≤ 1 := (le_abs_self _).trans ((hφ₁_bound f).trans hf1)
      have h2 : φ₂ f ≤ 1 := (le_abs_self _).trans ((hφ₂_bound f).trans hf1)
      have hcomb : α x * φ₁ f + β x * φ₂ f = 1 := by
        simp [φ₁, φ₂, mul_div_cancel₀ _ hα_pos.ne', mul_div_cancel₀ _ hβ_pos.ne', hfx]
      nlinarith [h_sum_eq x]
    have hv_ex : ∃ v ∈ F, v x ≠ 0 := by
      by_contra h_all
      push Not at h_all
      have hβ0 : β x ≤ 0 := csSup_le (hβ_ne x) (by rintro _ ⟨v, hv, _, rfl⟩; simp [h_all v hv])
      linarith
    obtain ⟨v, hvF, hvx⟩ := hv_ex
    obtain ⟨f₀, hf₀x, hf₀_icc, -⟩ := urysohn_c0 x isOpen_univ trivial
    have hf₀1 : ‖f₀‖ ≤ 1 := c0_norm_le f₀ zero_le_one fun y =>
      abs_le.mpr ⟨by linarith [(hf₀_icc y).1], (hf₀_icc y).2⟩
    let g : C₀(K, ℝ) := v - (v x) • f₀
    have hgx : g x = 0 := by simp [g, hf₀x]
    let c : ℝ := (‖g‖ + 1)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (by positivity)
    let g₁ : C₀(K, ℝ) := c • g
    have hg₁_x : g₁ x = 0 := by simp [g₁, hgx]
    have hg₁_norm : ‖g₁‖ ≤ 1 := by
      simp only [g₁, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, c]
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    have hφ₁_g₁ : φ₁ g₁ = 0 := by
      rw [← abs_eq_zero]
      apply le_antisymm _ (abs_nonneg _)
      apply le_of_forall_pos_le_add
      intro ε hε
      rw [zero_add]
      let W : Set K := {y | |g₁ y| < ε}
      have hW_open : IsOpen W := isOpen_lt (map_continuous g₁).abs continuous_const
      have hxW : x ∈ W := by simp [W, hg₁_x, hε]
      obtain ⟨fε, hfεx, hfε_icc, hfε_out⟩ := urysohn_c0 x hW_open hxW
      have hfε1 : ‖fε‖ ≤ 1 := c0_norm_le fε zero_le_one fun y =>
        abs_le.mpr ⟨by linarith [(hfε_icc y).1], (hfε_icc y).2⟩
      have h_plus : ‖fε + g₁‖ ≤ 1 + ε := by
        apply c0_norm_le _ (by linarith)
        intro y
        by_cases hy : y ∈ W
        · have h1 : |fε y| ≤ 1 := abs_le.mpr ⟨by linarith [(hfε_icc y).1], (hfε_icc y).2⟩
          have h2 : |g₁ y| ≤ ε := le_of_lt hy
          exact (abs_add_le _ _).trans (add_le_add h1 h2)
        · have hfy : fε y = 0 := hfε_out y hy
          simp only [ZeroAtInftyContinuousMap.add_apply, hfy, zero_add]
          exact (c0_abs_le_norm g₁ y).trans (by linarith)
      have h_minus : ‖fε - g₁‖ ≤ 1 + ε := by
        apply c0_norm_le _ (by linarith)
        intro y
        by_cases hy : y ∈ W
        · have h1 : |fε y| ≤ 1 := abs_le.mpr ⟨by linarith [(hfε_icc y).1], (hfε_icc y).2⟩
          have h2 : |g₁ y| ≤ ε := le_of_lt hy
          exact (abs_sub _ _).trans (add_le_add h1 h2)
        · have hfy : fε y = 0 := hfε_out y hy
          simp only [ZeroAtInftyContinuousMap.sub_apply, hfy, zero_sub, abs_neg]
          exact (c0_abs_le_norm g₁ y).trans (by linarith)
      have hφ_fε : φ₁ fε = 1 := hφ₁_one fε hfεx hfε1
      have hφ_plus : φ₁ (fε + g₁) = 1 + φ₁ g₁ := by
        simp [φ₁, map_add, add_div, hφ_fε]
      have hφ_minus : φ₁ (fε - g₁) = 1 - φ₁ g₁ := by
        simp [φ₁, map_sub, sub_div, hφ_fε]
      have hb1 : 1 + φ₁ g₁ ≤ 1 + ε := hφ_plus ▸ (le_abs_self _).trans ((hφ₁_bound _).trans h_plus)
      have hb2 : 1 - φ₁ g₁ ≤ 1 + ε := hφ_minus ▸ (le_abs_self _).trans ((hφ₁_bound _).trans h_minus)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hφ₁_g : φ₁ g = 0 := by
      have : φ₁ g₁ = c * φ₁ g := by simp [φ₁, g₁, map_smul, mul_div_assoc]
      rw [hφ₁_g₁] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hc_pos.ne'
    have hφ₁_calc : φ₁ g = - v x := by
      have hPv : P v = 0 := hP_right v hvF
      have hφ_f₀ : φ₁ f₀ = 1 := hφ₁_one f₀ hf₀x hf₀1
      simp only [φ₁, g, map_sub, map_smul, hPv, zero_sub]
      change (-(v x • P f₀)) x / α x = -v x
      rw [ZeroAtInftyContinuousMap.neg_apply, ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply,
        smul_eq_mul, neg_div, mul_div_assoc]
      have : (P f₀) x / α x = 1 := hφ_f₀
      rw [this, mul_one]
    exact hvx (by linarith)
  let A : Set K := {x | α x = 1}
  let B : Set K := {x | β x = 1}
  have hA_eq : A = ⋃ u ∈ E, {x | u x ≠ 0} := by
    ext x
    simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hα
      by_contra h_all
      push Not at h_all
      have hα0 : α x ≤ 0 := csSup_le (hα_ne x) (by rintro _ ⟨u, hu, _, rfl⟩; simp [h_all u hu])
      linarith
    · rintro ⟨u, hu, hux⟩
      rcases h_dichotomy x with hα0 | hβ0
      · exfalso
        have : |u x| ≤ 0 := by simpa [hα0] using hα_abs x u hu
        exact hux (abs_nonpos_iff.mp this)
      · linarith [h_sum_eq x]
  have hB_eq : B = ⋃ v ∈ F, {x | v x ≠ 0} := by
    ext x
    simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hβ
      by_contra h_all
      push Not at h_all
      have hβ0 : β x ≤ 0 := csSup_le (hβ_ne x) (by rintro _ ⟨v, hv, _, rfl⟩; simp [h_all v hv])
      linarith
    · rintro ⟨v, hv, hvx⟩
      rcases h_dichotomy x with hα0 | hβ0
      · linarith [h_sum_eq x]
      · exfalso
        have : |v x| ≤ 0 := by simpa [hβ0] using hβ_abs x v hv
        exact hvx (abs_nonpos_iff.mp this)
  have hA_open : IsOpen A := by
    rw [hA_eq]
    exact isOpen_biUnion fun u _ => isOpen_ne.preimage (map_continuous u)
  have hB_open : IsOpen B := by
    rw [hB_eq]
    exact isOpen_biUnion fun v _ => isOpen_ne.preimage (map_continuous v)
  have hAB_univ : Set.univ ⊆ A ∪ B := by
    intro x _
    rcases h_dichotomy x with hα0 | hβ0
    · right; simp [B]; linarith [h_sum_eq x]
    · left; simp [A]; linarith [h_sum_eq x]
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hA hB
    simp only [A, B, Set.mem_ofPred_eq] at hA hB
    linarith [h_sum_eq x]
  have hA_ne : (Set.univ ∩ A).Nonempty := by
    obtain ⟨u, huE, hu0⟩ : ∃ u ∈ E, u ≠ 0 := by
      by_contra h
      push Not at h
      exact hE_ne_bot (Submodule.eq_bot_iff E |>.mpr h)
    have ⟨x, hux⟩ : ∃ x, u x ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (ZeroAtInftyContinuousMap.ext h)
    exact ⟨x, trivial, hA_eq ▸ Set.mem_biUnion huE hux⟩
  have hB_ne : (Set.univ ∩ B).Nonempty := by
    obtain ⟨v, hvF, hv0⟩ : ∃ v ∈ F, v ≠ 0 := by
      by_contra h
      push Not at h
      exact hF_ne_bot (Submodule.eq_bot_iff F |>.mpr h)
    have ⟨x, hvx⟩ : ∃ x, v x ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (ZeroAtInftyContinuousMap.ext h)
    exact ⟨x, trivial, hB_eq ▸ Set.mem_biUnion hvF hvx⟩
  exact (isPreconnected_univ.subset_or_subset hA_open hB_open hAB_disj hAB_univ).elim
    (fun h => hB_ne.ne_empty (Set.eq_empty_of_subset_empty fun x hx =>
      hAB_disj.le_bot ⟨h hx.1, hx.2⟩))
    (fun h => hA_ne.ne_empty (Set.eq_empty_of_subset_empty fun x hx =>
      hAB_disj.le_bot ⟨hx.2, h hx.1⟩))
