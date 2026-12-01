import OMAStatements.S_mo_363116

namespace OMA.D_mo_363116

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable def μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

instance : IsFiniteMeasure μ₀ := by
  dsimp [μ₀]
  exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

def subInterval (n : ℕ) : Set ℝ := Set.Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))

lemma measurableSet_subInterval (n : ℕ) : MeasurableSet (subInterval n) :=
  measurableSet_Ioc

lemma subInterval_subset_Icc (n : ℕ) : subInterval n ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have h1 : 1 / ((n : ℝ) + 1) ≤ (1 : ℝ) := div_le_one_of_le₀ (by linarith) (by positivity)
  exact ⟨le_trans h0.le hx.1.le, le_trans hx.2 h1⟩

lemma subInterval_pairwiseDisjoint : Pairwise (fun m n => Disjoint (subInterval m) (subInterval n)) := by
  intro m n hne
  wlog hmn : m < n
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hmn) hne.symm)).symm
  rw [Set.disjoint_iff]
  intro x ⟨hm, hn⟩
  have h1 : (n : ℝ) + 1 ≥ (m : ℝ) + 2 := by exact_mod_cast (by omega : m + 2 ≤ n + 1)
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) h1
  linarith [hm.1, hn.2]

lemma μ₀_subInterval_pos (n : ℕ) : 0 < μ₀ (subInterval n) := by
  rw [μ₀, Measure.restrict_apply (measurableSet_subInterval n),
    Set.inter_eq_left.mpr (subInterval_subset_Icc n), subInterval, Real.volume_Ioc]
  rw [ENNReal.ofReal_pos, sub_pos]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

lemma μ₀_subInterval_ne_top (n : ℕ) : μ₀ (subInterval n) ≠ ⊤ :=
  measure_ne_top μ₀ _

lemma μ₀_subInterval_ne_zero (n : ℕ) : μ₀ (subInterval n) ≠ 0 :=
  (μ₀_subInterval_pos n).ne'

lemma ae_mem_iUnion_subInterval : ∀ᵐ x ∂μ₀, x ∈ ⋃ n : ℕ, subInterval n := by
  have hU : (⋃ n : ℕ, subInterval n) = Set.Ioc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_iUnion, subInterval, Set.mem_Ioc]
    constructor
    · rintro ⟨n, h1, h2⟩
      have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hle : 1 / ((n : ℝ) + 1) ≤ (1 : ℝ) := div_le_one_of_le₀ (by linarith) (by positivity)
      exact ⟨lt_trans h0 h1, le_trans h2 hle⟩
    · rintro ⟨hx0, hx1⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx0
      have h1 : 1 / ((n : ℝ) + 1) < x := by
        refine lt_of_le_of_lt ?_ hn
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      let S := {m : ℕ | 1 / ((m : ℝ) + 1) < x}
      have hSne : S.Nonempty := ⟨n, h1⟩
      let m := Nat.find hSne
      have hm : 1 / ((m : ℝ) + 1) < x := Nat.find_spec hSne
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · exfalso
        rw [hm0] at hm
        simp only [Nat.cast_zero, zero_add, div_one] at hm
        linarith
      · let k := m - 1
        have hkm : m = k + 1 := (Nat.sub_add_cancel hmpos).symm
        have hk : ¬ (1 / ((k : ℝ) + 1) < x) := Nat.find_min hSne (by omega)
        refine ⟨k, ?_, not_lt.mp hk⟩
        rw [hkm] at hm
        have hcast : ((k : ℝ) + 2) = (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
        rw [hcast]
        exact hm
  rw [hU, ae_iff, μ₀, Measure.restrict_apply' measurableSet_Icc]
  have hdiff : {a | a ∉ Set.Ioc (0 : ℝ) 1} ∩ Set.Icc (0 : ℝ) 1 = {0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Icc,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hnot, h0, h1⟩
      by_contra hne
      exact hnot ⟨lt_of_le_of_ne h0 (Ne.symm hne), h1⟩
    · rintro rfl
      simp
  rw [hdiff, Real.volume_singleton]

def constOnIntervalsSubmodule (p : ℝ≥0∞) : Submodule ℝ (Lp ℝ p μ₀) where
  carrier := {f : Lp ℝ p μ₀ | ∀ n : ℕ, ∃ c : ℝ, ∀ᵐ x ∂μ₀, x ∈ subInterval n → f x = c}
  add_mem' {f g} hf hg n := by
    obtain ⟨cf, hcf⟩ := hf n
    obtain ⟨cg, hcg⟩ := hg n
    refine ⟨cf + cg, ?_⟩
    filter_upwards [Lp.coeFn_add f g, hcf, hcg] with x hadd hfx hgx hx
    rw [hadd, Pi.add_apply, hfx hx, hgx hx]
  zero_mem' n := by
    refine ⟨0, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ p μ₀] with x hx _
    exact hx
  smul_mem' r f hf n := by
    obtain ⟨cf, hcf⟩ := hf n
    refine ⟨r * cf, ?_⟩
    filter_upwards [Lp.coeFn_smul r f, hcf] with x hsmul hfx hx
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hfx hx]

lemma ae_exists_on_subInterval {P : ℝ → Prop} (n : ℕ) (hP : ∀ᵐ x ∂μ₀, P x) :
    ∃ x ∈ subInterval n, P x := by
  by_contra h
  push Not at h
  have hsub : subInterval n ⊆ {x | ¬ P x} := h
  have h0 : μ₀ (subInterval n) = 0 :=
    measure_mono_null hsub (ae_iff.mp hP)
  exact μ₀_subInterval_ne_zero n h0

lemma isClosed_constOnIntervalsSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (constOnIntervalsSubmodule p : Set (Lp ℝ p μ₀)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f g hf hg
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  intro n
  have hc : ∀ k, ∃ c : ℝ, ∀ᵐ x ∂μ₀, x ∈ subInterval n → f (φ k) x = c := fun k => hf (φ k) n
  choose c hc using hc
  have hae : ∀ᵐ x ∂μ₀,
      Tendsto (fun k => f (φ k) x) atTop (𝓝 (g x)) ∧
      ∀ k, x ∈ subInterval n → f (φ k) x = c k :=
    hφ.and (ae_all_iff.mpr hc)
  obtain ⟨x₀, hx₀I, hx₀lim, hx₀val⟩ := ae_exists_on_subInterval n hae
  refine ⟨g x₀, ?_⟩
  filter_upwards [hae] with x ⟨hxlim, hxval⟩ hxI
  have hc_lim : Tendsto c atTop (𝓝 (g x₀)) := by
    simpa [fun k => hx₀val k hx₀I] using hx₀lim
  have hxc_lim : Tendsto c atTop (𝓝 (g x)) := by
    simpa [fun k => hxval k hxI] using hxlim
  exact tendsto_nhds_unique hxc_lim hc_lim

lemma coeFn_finset_sum {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} (s : Finset ι)
    (v : ι → Lp ℝ p μ₀) :
    ∀ᵐ x ∂μ₀, (∑ n ∈ s, v n) x = ∑ n ∈ s, v n x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ p μ₀] with x hx
    simpa using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (v a) (∑ n ∈ s, v n), ih] with x hadd hih
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hih, Finset.sum_insert ha]

lemma not_finiteDimensional_constOnIntervalsSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ FiniteDimensional ℝ (constOnIntervalsSubmodule p) := by
  let u : ℕ → constOnIntervalsSubmodule p := fun n =>
    ⟨indicatorConstLp p (measurableSet_subInterval n) (μ₀_subInterval_ne_top n) (1 : ℝ), by
      intro m
      by_cases hmn : m = n
      · subst hmn
        refine ⟨1, ?_⟩
        exact indicatorConstLp_coeFn_mem
      · refine ⟨0, ?_⟩
        filter_upwards [indicatorConstLp_coeFn_notMem (p := p) (μ := μ₀)
          (hs := measurableSet_subInterval n) (hμs := μ₀_subInterval_ne_top n) (c := (1 : ℝ))]
          with x hx hxm
        exact hx fun hxn => (subInterval_pairwiseDisjoint hmn).notMem_of_mem_left hxm hxn⟩
  have hlin : LinearIndependent ℝ u := by
    refine linearIndependent_iff.mpr fun l hl => ?_
    ext m
    rw [Finsupp.coe_zero, Pi.zero_apply]
    have hsum_Lp : (∑ n ∈ l.support, l n • (u n : Lp ℝ p μ₀)) = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
      have := congr_arg Subtype.val hl
      simpa using this
    have hzero_ae : ∀ᵐ x ∂μ₀, (∑ n ∈ l.support, l n • (u n : Lp ℝ p μ₀)) x = 0 := by
      filter_upwards [Lp.coeFn_zero ℝ p μ₀] with x hx
      rw [hsum_Lp]
      exact hx
    have hsmul_ae : ∀ᵐ x ∂μ₀, ∀ n ∈ l.support,
        (l n • (u n : Lp ℝ p μ₀)) x = l n * (u n : Lp ℝ p μ₀) x := by
      rw [ae_all_iff]
      intro n
      filter_upwards [Lp.coeFn_smul (l n) (u n : Lp ℝ p μ₀)] with x hx _
      rw [hx, Pi.smul_apply, smul_eq_mul]
    have hu_ae : ∀ᵐ x ∂μ₀, ∀ n ∈ l.support,
        x ∈ subInterval m → (u n : Lp ℝ p μ₀) x = if n = m then 1 else 0 := by
      rw [ae_all_iff]
      intro n
      by_cases hnm : n = m
      · subst hnm
        filter_upwards [indicatorConstLp_coeFn_mem (p := p) (μ := μ₀)
          (hs := measurableSet_subInterval n) (hμs := μ₀_subInterval_ne_top n) (c := (1 : ℝ))]
          with x hx _ hxm
        simpa [u] using hx hxm
      · filter_upwards [indicatorConstLp_coeFn_notMem (p := p) (μ := μ₀)
          (hs := measurableSet_subInterval n) (hμs := μ₀_subInterval_ne_top n) (c := (1 : ℝ))]
          with x hx _ hxm
        simp only [if_neg hnm]
        exact hx fun hxn => (subInterval_pairwiseDisjoint hnm).notMem_of_mem_right hxm hxn
    have hall : ∀ᵐ x ∂μ₀,
        (∑ n ∈ l.support, l n • (u n : Lp ℝ p μ₀)) x =
          ∑ n ∈ l.support, (l n • (u n : Lp ℝ p μ₀)) x ∧
        (∑ n ∈ l.support, l n • (u n : Lp ℝ p μ₀)) x = 0 ∧
        (∀ n ∈ l.support, (l n • (u n : Lp ℝ p μ₀)) x = l n * (u n : Lp ℝ p μ₀) x) ∧
        (∀ n ∈ l.support, x ∈ subInterval m → (u n : Lp ℝ p μ₀) x = if n = m then 1 else 0) :=
      (coeFn_finset_sum l.support _).and (hzero_ae.and (hsmul_ae.and hu_ae))
    obtain ⟨x₀, hx₀m, hsum0, hz0, hsm0, hu0⟩ := ae_exists_on_subInterval m hall
    have hcalc : (0 : ℝ) = ∑ n ∈ l.support, l n * (if n = m then (1 : ℝ) else 0) := by
      conv_lhs => rw [← hz0, hsum0]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hsm0 n hn, hu0 n hn hx₀m]
    by_cases hm : m ∈ l.support
    · have : (∑ n ∈ l.support, l n * (if n = m then (1 : ℝ) else 0)) = l m := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro n _ hnm; simp [hnm]
        · intro h; exact absurd hm h
      rw [this] at hcalc
      exact hcalc.symm
    · exact Finsupp.notMem_support_iff.mp hm
  intro hfd
  let d := Module.finrank ℝ (constOnIntervalsSubmodule p)
  have hlin' : LinearIndependent ℝ (fun i : Fin (d + 1) => u i.val) :=
    hlin.comp Fin.val Fin.val_injective
  have hle := hlin'.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

lemma compact_ball_constOnIntervalsSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hptop : p ≠ ⊤)
    (f : ℕ → Lp ℝ p μ₀) (hf : ∀ k, f k ∈ constOnIntervalsSubmodule p ∧ ‖f k‖ ≤ 1) :
    ∃ g ∈ constOnIntervalsSubmodule p, ‖g‖ ≤ 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoInMeasure μ₀ (fun k => ⇑(f (φ k))) atTop ⇑g := by
  classical
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp1).ne'
  choose c hc using fun k n => (hf k).1 n
  let B : ℕ → ℝ := fun n => (μ₀.real (subInterval n)) ^ (-(1 / p.toReal))
  have hμ_pos : ∀ n, 0 < μ₀.real (subInterval n) := fun n =>
    ENNReal.toReal_pos (μ₀_subInterval_ne_zero n) (μ₀_subInterval_ne_top n)
  have hbound : ∀ k n, |c k n| ≤ B n := by
    intro k n
    let ind := indicatorConstLp p (measurableSet_subInterval n) (μ₀_subInterval_ne_top n) (c k n)
    have hmono : ∀ᵐ x ∂μ₀, ‖ind x‖ ≤ ‖f k x‖ := by
      filter_upwards [indicatorConstLp_coeFn_mem (p := p) (μ := μ₀)
          (hs := measurableSet_subInterval n) (hμs := μ₀_subInterval_ne_top n) (c := c k n),
        indicatorConstLp_coeFn_notMem (p := p) (μ := μ₀)
          (hs := measurableSet_subInterval n) (hμs := μ₀_subInterval_ne_top n) (c := c k n),
        hc k n]
        with x hmem hnotmem hck
      by_cases hxn : x ∈ subInterval n
      · simp only [ind]
        rw [hmem hxn, hck hxn]
      · simp only [ind]
        rw [hnotmem hxn]
        simp
    have heLp : eLpNorm ind p μ₀ ≤ eLpNorm (f k) p μ₀ := eLpNorm_mono_ae hmono
    have hnorm_le : ‖ind‖ ≤ ‖f k‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (f k)) heLp
    have h1 : ‖ind‖ ≤ 1 := hnorm_le.trans (hf k).2
    rw [norm_indicatorConstLp hp0 hptop, Real.norm_eq_abs] at h1
    have hpow_pos : 0 < μ₀.real (subInterval n) ^ (1 / p.toReal) :=
      Real.rpow_pos_of_pos (hμ_pos n) _
    calc
      |c k n| ≤ 1 / μ₀.real (subInterval n) ^ (1 / p.toReal) := (le_div_iff₀ hpow_pos).mpr h1
      _ = B n := by rw [one_div, ← Real.rpow_neg (hμ_pos n).le]
  let seq : ℕ → Π n : ℕ, Set.Icc (-B n) (B n) := fun k n =>
    ⟨c k n, abs_le.mp (hbound k n)⟩
  have : ∀ n : ℕ, CompactSpace (Set.Icc (-B n) (B n)) := fun n =>
    isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨d, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.isSeqCompact (fun k => Set.mem_univ (seq k))
  have hlim_n : ∀ n : ℕ, Tendsto (fun k => c (φ k) n) atTop (𝓝 (d n : ℝ)) := by
    intro n
    have hn := (tendsto_pi_nhds.mp hφ_lim) n
    exact continuous_subtype_val.continuousAt.tendsto.comp hn
  let g0 : ℝ → ℝ := fun x =>
    if h : ∃ n : ℕ, x ∈ subInterval n then (d h.choose : ℝ) else 0
  have hg0_eq : ∀ n : ℕ, ∀ x ∈ subInterval n, g0 x = (d n : ℝ) := by
    intro n x hx
    have hex : ∃ m : ℕ, x ∈ subInterval m := ⟨n, hx⟩
    dsimp [g0]
    rw [dif_pos hex]
    have hchoose := hex.choose_spec
    have huniq : hex.choose = n := by
      by_contra hne
      exact (subInterval_pairwiseDisjoint hne).notMem_of_mem_left hchoose hx
    rw [huniq]
  have hae_tendsto : ∀ᵐ x ∂μ₀, Tendsto (fun k => f (φ k) x) atTop (𝓝 (g0 x)) := by
    have hae_all : ∀ᵐ x ∂μ₀, ∀ n k : ℕ, x ∈ subInterval n → f (φ k) x = c (φ k) n := by
      rw [ae_all_iff]
      intro n
      rw [ae_all_iff]
      intro k
      exact hc (φ k) n
    filter_upwards [ae_mem_iUnion_subInterval, hae_all] with x hxU hxval
    rw [Set.mem_iUnion] at hxU
    rcases hxU with ⟨n, hxn⟩
    rw [hg0_eq n x hxn]
    have heq : (fun k => f (φ k) x) = fun k => c (φ k) n :=
      funext fun k => hxval n k hxn
    rw [heq]
    exact hlim_n n
  have hg0_sm : AEStronglyMeasurable g0 μ₀ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => Lp.aestronglyMeasurable _) hae_tendsto
  have heLp_bound : ∀ k : ℕ, eLpNorm (⇑(f (φ k))) p μ₀ ≤ 1 := by
    intro k
    have hfk : ‖f (φ k)‖ ≤ 1 := (hf (φ k)).2
    rw [Lp.norm_def] at hfk
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (f (φ k)))]
    exact ENNReal.ofReal_le_one.mpr hfk
  have hg0_eLp : eLpNorm g0 p μ₀ ≤ 1 :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall heLp_bound)
      (fun k => Lp.aestronglyMeasurable _) hae_tendsto
  have hg0_mem : MemLp g0 p μ₀ := ⟨hg0_sm, hg0_eLp.trans_lt ENNReal.one_lt_top⟩
  let g : Lp ℝ p μ₀ := hg0_mem.toLp g0
  have hg_memV : g ∈ constOnIntervalsSubmodule p := by
    intro n
    refine ⟨(d n : ℝ), ?_⟩
    filter_upwards [hg0_mem.coeFn_toLp] with x hx hxn
    rw [hx, hg0_eq n x hxn]
  have hg_norm : ‖g‖ ≤ 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hg0_mem.coeFn_toLp]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg0_eLp)
  have hg_meas : TendstoInMeasure μ₀ (fun k => ⇑(f (φ k))) atTop ⇑g :=
    (tendstoInMeasure_of_tendsto_ae (fun k => Lp.aestronglyMeasurable _) hae_tendsto).congr_right
      hg0_mem.coeFn_toLp.symm
  exact ⟨g, hg_memV, hg_norm, φ, hφ_mono, hg_meas⟩

end OMA.D_mo_363116

theorem OMA.solution : type_of% @OMA.S_mo_363116.main := by
  intro p hp hp1 hptop
  exact ⟨OMA.D_mo_363116.constOnIntervalsSubmodule p,
    OMA.D_mo_363116.isClosed_constOnIntervalsSubmodule p,
    OMA.D_mo_363116.not_finiteDimensional_constOnIntervalsSubmodule p,
    OMA.D_mo_363116.compact_ball_constOnIntervalsSubmodule p hp1 hptop⟩
