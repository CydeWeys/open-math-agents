import OMAStatements.S_mo_332716

open MeasureTheory
open OMA.S_mo_332716

namespace OMA.P_mo_332716

noncomputable section

abbrev R4 := Fin 4 → ℝ

lemma hasDerivAt_insertNth (μ : Fin 4) (y : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (μ.insertNth s y : R4)) (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) t := by
  have heq : (fun s : ℝ => (μ.insertNth s y : R4)) =
      fun s : ℝ => (μ.insertNth 0 y : R4) + s • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ) := by
    ext s k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hk : k = μ
    · subst hk; simp
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      simp [Fin.succAbove_ne]
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ => s • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))
      ((1 : ℝ) • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) t :=
    (hasDerivAt_id t).smul_const (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))
  have h2 := (hasDerivAt_const t (μ.insertNth 0 y : R4)).add h1
  exact h2.congr_deriv (by simp)

lemma partialDeriv_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R4 → E} (hf : ContDiff ℝ 1 f) (μ : Fin 4) :
    Continuous (partialDeriv μ f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma partialDeriv_hasCompactSupport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R4 → E} (hcs : HasCompactSupport f) (μ : Fin 4) :
    HasCompactSupport (partialDeriv μ f) := by
  refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => ?_
  by_contra hnot
  have hmem : x ∈ (tsupport f)ᶜ := hnot
  have hopen : IsOpen (tsupport f)ᶜ := isClosed_tsupport f |>.isOpen_compl
  have hzero : f =ᶠ[nhds x] 0 := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hfd : fderiv ℝ f x = 0 := by
    rw [hzero.fderiv_eq]; exact fderiv_const_apply (0 : E)
  exact hx (by simp [partialDeriv, hfd])

lemma integral_partialDeriv_eq_zero {F : R4 → ℝ} (hF : ContDiff ℝ 1 F)
    (hcs : HasCompactSupport F) (μ : Fin 4) :
    ∫ x : R4, partialDeriv μ F x = 0 := by
  have hint : Integrable (partialDeriv μ F) volume :=
    (partialDeriv_continuous hF μ).integrable_of_hasCompactSupport (partialDeriv_hasCompactSupport hcs μ)
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : R4)
  let R' : ℝ := max R 0 + 1
  have hR'_pos : 0 < R' := by positivity
  have hF_zero : ∀ x : R4, R' ≤ ‖x‖ → F x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : R4) R := hR (subset_tsupport F hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith [le_max_left R 0]
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) μ)
      (volume : Measure R4) ((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ))) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) μ
  have hsymm : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) μ).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ))) (volume : Measure R4) :=
    hmp.symm
  have h1 : ∫ x : R4, partialDeriv μ F x =
      ∫ p : ℝ × (Fin 3 → ℝ), partialDeriv μ F (μ.insertNth p.1 p.2)
        ∂((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ))) :=
    (hsymm.integral_comp' (g := partialDeriv μ F)).symm
  have hint_prod : Integrable (fun p : ℝ × (Fin 3 → ℝ) => partialDeriv μ F (μ.insertNth p.1 p.2))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ))) :=
    (hsymm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) μ).symm.measurableEmbedding).2 hint
  rw [h1, MeasureTheory.integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  let g : ℝ → ℝ := fun t => F (μ.insertNth t y)
  have hgd : ∀ t : ℝ, HasDerivAt g (partialDeriv μ F (μ.insertNth t y)) t := fun t =>
    (hF.differentiable one_ne_zero (μ.insertNth t y)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_insertNth μ y t)
  have hnorm_ge : ∀ t : ℝ, |t| ≤ ‖(μ.insertNth t y : R4)‖ := fun t => by
    have h1 := norm_le_pi_norm (μ.insertNth t y : R4) μ
    simpa [Real.norm_eq_abs] using h1
  have hsupp : ∀ t : ℝ, t ∉ Set.Ioc (-R') R' → partialDeriv μ F (μ.insertNth t y) = 0 := by
    intro t ht
    have hgt : R' < |t| ∨ t = -R' := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with hle | hgt
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · right; rfl
        · left; rw [abs_of_neg (by linarith)]; linarith
      · left; rw [abs_of_pos (by linarith)]; exact hgt
    have hg0 : ∀ s : ℝ, R' ≤ |s| → g s = 0 := fun s hs =>
      hF_zero _ (le_trans hs (hnorm_ge s))
    have hderiv_zero : HasDerivAt g 0 t := by
      rcases hgt with hlt | rfl
      · have hopen : IsOpen {s : ℝ | R' < |s|} := isOpen_lt continuous_const continuous_abs
        have hev : g =ᶠ[nhds t] 0 := by
          filter_upwards [hopen.mem_nhds hlt] with s hs
          exact hg0 s hs.le
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      · have hev : ∀ s : ℝ, s < -R' → g s = 0 := fun s hs =>
          hg0 s (by rw [abs_of_neg (by linarith)]; linarith)
        have hcont_ins : Continuous (fun s : ℝ => (μ.insertNth s y : R4)) :=
          continuous_pi fun k => by
            by_cases hk : k = μ
            · subst hk; simp only [Fin.insertNth_apply_same]; exact continuous_id
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
              simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
        have hcont : Continuous (fun s => partialDeriv μ F (μ.insertNth s y)) :=
          (partialDeriv_continuous hF μ).comp hcont_ins
        have hlim0 : Filter.Tendsto (fun s => partialDeriv μ F (μ.insertNth s y))
            (nhdsWithin (-R') (Set.Iio (-R'))) (nhds 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : s < -R')
          have hopen : IsOpen (Set.Iio (-R')) := isOpen_Iio
          have hev' : g =ᶠ[nhds s] 0 := by
            filter_upwards [hopen.mem_nhds hs] with u hu
            exact hev u hu
          have h0 : HasDerivAt g 0 s := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev'
          exact (hgd s).unique h0 |>.symm
        have hlim1 : Filter.Tendsto (fun s => partialDeriv μ F (μ.insertNth s y))
            (nhdsWithin (-R') (Set.Iio (-R'))) (nhds (partialDeriv μ F (μ.insertNth (-R') y))) :=
          (hcont.tendsto (-R')).mono_left nhdsWithin_le_nhds
        have heq0 : partialDeriv μ F (μ.insertNth (-R') y) = 0 := tendsto_nhds_unique hlim1 hlim0
        rw [← heq0]; exact hgd (-R')
    exact (hgd t).unique hderiv_zero
  dsimp only
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by linarith : -R' ≤ R')]
  have hcont_ins : Continuous (fun s : ℝ => (μ.insertNth s y : R4)) :=
    continuous_pi fun k => by
      by_cases hk : k = μ
      · subst hk; simp only [Fin.insertNth_apply_same]; exact continuous_id
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
        simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
  have hint_g : IntervalIntegrable (fun t => partialDeriv μ F (μ.insertNth t y)) volume (-R') R' :=
    ((partialDeriv_continuous hF μ).comp hcont_ins).intervalIntegrable (-R') R'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hgd t) hint_g]
  have h1' : g R' = 0 := hF_zero _ (le_trans (le_abs_self R') (hnorm_ge R'))
  have h2' : g (-R') = 0 := hF_zero _ (le_trans (by rw [abs_neg, abs_of_pos hR'_pos]) (hnorm_ge (-R')))
  rw [h1', h2', sub_self]; rfl

lemma partialDeriv_inner {g : Type} [NormedAddCommGroup g] [InnerProductSpace ℝ g]
    {α β : R4 → g} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) (μ : Fin 4) (x : R4) :
    partialDeriv μ (fun y => inner ℝ (α y) (β y)) x =
      inner ℝ (partialDeriv μ α x) (β x) + inner ℝ (α x) (partialDeriv μ β x) := by
  have hd := (hα.differentiable one_ne_zero x).hasFDerivAt.inner ℝ (hβ.differentiable one_ne_zero x).hasFDerivAt
  unfold partialDeriv
  rw [hd.fderiv]
  simp [add_comm]

lemma partialDeriv_mul {u v : R4 → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (μ : Fin 4) (x : R4) :
    partialDeriv μ (fun y => u y * v y) x =
      partialDeriv μ u x * v x + u x * partialDeriv μ v x := by
  have hd := (hu.differentiable one_ne_zero x).hasFDerivAt.mul (hv.differentiable one_ne_zero x).hasFDerivAt
  unfold partialDeriv
  change fderiv ℝ (u * v) x (Pi.single μ (1 : ℝ)) = _
  rw [hd.fderiv]
  simp [mul_comm, add_comm]

lemma contDiff_partialDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R4 → E} {n : ℕ∞} (hf : ContDiff ℝ (n + 1) f) (μ : Fin 4) :
    ContDiff ℝ n (partialDeriv μ f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

lemma integral_laplacian_inner {g : Type} [NormedAddCommGroup g] [InnerProductSpace ℝ g]
    {α β : R4 → g} (hα : ContDiff ℝ 2 α) (_hαcs : HasCompactSupport α)
    (hβ : ContDiff ℝ 2 β) (hβcs : HasCompactSupport β) :
    ∫ x : R4, inner ℝ (- laplacian α x) (β x) =
      ∫ x : R4, ∑ μ : Fin 4, inner ℝ (partialDeriv μ α x) (partialDeriv μ β x) := by
  have hterm : ∀ μ : Fin 4,
      ∫ x : R4, (- inner ℝ (partialDeriv μ (partialDeriv μ α) x) (β x)) =
        ∫ x : R4, inner ℝ (partialDeriv μ α x) (partialDeriv μ β x) := by
    intro μ
    have hα1 : ContDiff ℝ 1 (partialDeriv μ α) := contDiff_partialDeriv (n := 1) hα μ
    have hβ1 : ContDiff ℝ 1 β := hβ.of_le (by norm_num)
    have hF : ContDiff ℝ 1 (fun x => inner ℝ (partialDeriv μ α x) (β x)) := hα1.inner ℝ hβ1
    have hFcs : HasCompactSupport (fun x => inner ℝ (partialDeriv μ α x) (β x)) :=
      HasCompactSupport.of_support_subset_isCompact hβcs.isCompact fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
    have hzero := integral_partialDeriv_eq_zero hF hFcs μ
    have hpd : (fun x => partialDeriv μ (fun y => inner ℝ (partialDeriv μ α y) (β y)) x) =
        fun x => inner ℝ (partialDeriv μ (partialDeriv μ α) x) (β x) +
          inner ℝ (partialDeriv μ α x) (partialDeriv μ β x) :=
      funext fun x => partialDeriv_inner hα1 hβ1 μ x
    rw [hpd] at hzero
    have hint1 : Integrable (fun x => inner ℝ (partialDeriv μ (partialDeriv μ α) x) (β x)) volume :=
      ((partialDeriv_continuous hα1 μ).inner hβ.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hβcs.isCompact fun x hx => by
          by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))
    have hint2 : Integrable (fun x => inner ℝ (partialDeriv μ α x) (partialDeriv μ β x)) volume :=
      ((partialDeriv_continuous (hα.of_le (by norm_num)) μ).inner
        (partialDeriv_continuous hβ1 μ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (partialDeriv_hasCompactSupport hβcs μ).isCompact
          fun x hx => by by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))
    rw [integral_add hint1 hint2] at hzero
    rw [integral_neg]; linarith
  have h1 : (fun x => inner ℝ (- laplacian α x) (β x)) =
      fun x => ∑ μ : Fin 4, (- inner ℝ (partialDeriv μ (partialDeriv μ α) x) (β x)) := by
    ext x; simp [laplacian, inner_neg_left, sum_inner, Finset.sum_neg_distrib]
  rw [h1, integral_finsetSum _ fun μ _ => by
    have hα1 : ContDiff ℝ 1 (partialDeriv μ α) := contDiff_partialDeriv (n := 1) hα μ
    exact (((partialDeriv_continuous hα1 μ).inner hβ.continuous).neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hβcs.isCompact fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))]
  rw [integral_finsetSum _ fun μ _ => by
    exact ((partialDeriv_continuous (hα.of_le (by norm_num)) μ).inner
      (partialDeriv_continuous (hβ.of_le (by norm_num)) μ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (partialDeriv_hasCompactSupport hβcs μ).isCompact
        fun x hx => by by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))]
  exact Finset.sum_congr rfl fun μ _ => hterm μ

def rSq (x : R4) : ℝ := ∑ ν : Fin 4, (x ν) ^ 2

lemma rSq_nonneg (x : R4) : 0 ≤ rSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma one_add_rSq_pos (x : R4) : 0 < 1 + rSq x := by linarith [rSq_nonneg x]

def vField (μ : Fin 4) (x : R4) : ℝ := x μ / (1 + rSq x)

lemma contDiff_rSq : ContDiff ℝ 1 rSq :=
  ContDiff.sum fun ν _ => (contDiff_apply ℝ ℝ ν).pow 2

lemma contDiff_vField (μ : Fin 4) : ContDiff ℝ 1 (vField μ) :=
  (contDiff_apply ℝ ℝ μ).div (contDiff_const.add contDiff_rSq) fun x => (one_add_rSq_pos x).ne'

lemma partialDeriv_vField (μ : Fin 4) (x : R4) :
    partialDeriv μ (vField μ) x = (1 + rSq x - 2 * (x μ) ^ 2) / (1 + rSq x) ^ 2 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))
      (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) (0 : ℝ) := by
    have h := (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)))
    exact h.congr_deriv (by simp)
  have hx0 : x + (0 : ℝ) • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ) = x := by simp
  have hfv : HasFDerivAt (vField μ) (fderiv ℝ (vField μ) x)
      (x + (0 : ℝ) • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) := by
    rw [hx0]; exact ((contDiff_vField μ).differentiable one_ne_zero x).hasFDerivAt
  have hd1 : HasDerivAt (fun t : ℝ => vField μ (x + t • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)))
      (partialDeriv μ (vField μ) x) (0 : ℝ) := by
    unfold partialDeriv
    exact hfv.comp_hasDerivAt (0 : ℝ) hline
  have hfun : (fun t : ℝ => vField μ (x + t • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))) =
      fun t : ℝ => (x μ + t) / (1 + rSq x + 2 * x μ * t + t ^ 2) := by
    ext t
    unfold vField rSq
    have hnum : (x + t • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) μ = x μ + t := by simp
    have hden : ∑ ν : Fin 4, ((x + t • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) ν) ^ 2 =
        (∑ ν : Fin 4, (x ν) ^ 2) + 2 * x μ * t + t ^ 2 := by
      have hterm : ∀ ν : Fin 4,
          ((x + t • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) ν) ^ 2 =
            (x ν) ^ 2 + if ν = μ then 2 * x μ * t + t ^ 2 else 0 := fun ν => by
        by_cases h : ν = μ
        · subst h; simp; ring
        · simp [h]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    rw [hnum, hden]; congr 1; ring
  have hnum_d : HasDerivAt (fun t : ℝ => x μ + t) (0 + 1) (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) (x μ)).add (hasDerivAt_id (0 : ℝ))
  have hden_d : HasDerivAt (fun t : ℝ => 1 + rSq x + 2 * x μ * t + t ^ 2)
      ((0 + 2 * x μ * 1) + 2 * (0 : ℝ) ^ (2 - 1)) (0 : ℝ) :=
    ((hasDerivAt_const (0 : ℝ) (1 + rSq x)).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x μ))).add
      (hasDerivAt_pow 2 (0 : ℝ))
  have hd2 : HasDerivAt (fun t : ℝ => (x μ + t) / (1 + rSq x + 2 * x μ * t + t ^ 2))
      ((1 + rSq x - 2 * (x μ) ^ 2) / (1 + rSq x) ^ 2) (0 : ℝ) := by
    have hne : 1 + rSq x + 2 * x μ * (0 : ℝ) + (0 : ℝ) ^ 2 ≠ 0 := by
      simpa using (one_add_rSq_pos x).ne'
    have hd_raw := hnum_d.div hden_d hne
    refine hd_raw.congr_deriv ?_
    simp only [Pi.add_apply, id_eq, mul_zero, add_zero, zero_add, mul_one,
      zero_pow (by norm_num : 2 ≠ 0), Nat.reduceSub, pow_one]
    ring
  rw [hfun] at hd1
  exact hd1.unique hd2

lemma hardy_R4 {g : Type} [NormedAddCommGroup g] [InnerProductSpace ℝ g]
    {α : R4 → g} (hα : ContDiff ℝ 2 α) (hαcs : HasCompactSupport α) :
    ∫ x : R4, ‖α x‖ ^ 2 / (1 + rSq x) ≤
      ∫ x : R4, ∑ μ : Fin 4, ‖partialDeriv μ α x‖ ^ 2 := by
  have hα1 : ContDiff ℝ 1 α := hα.of_le (by norm_num)
  have hnorm_sq : ContDiff ℝ 1 (fun x : R4 => ‖α x‖ ^ 2) := by
    have heq : (fun x : R4 => ‖α x‖ ^ 2) = fun x => inner ℝ (α x) (α x) := by
      ext x; exact (real_inner_self_eq_norm_sq (α x)).symm
    rw [heq]; exact hα1.inner ℝ hα1
  have hdiv_zero : ∀ μ : Fin 4,
      ∫ x : R4, partialDeriv μ (fun y => vField μ y * ‖α y‖ ^ 2) x = 0 := fun μ =>
    integral_partialDeriv_eq_zero ((contDiff_vField μ).mul hnorm_sq)
      (HasCompactSupport.of_support_subset_isCompact hαcs.isCompact fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])) μ
  have hpw : ∀ x : R4, ‖α x‖ ^ 2 / (1 + rSq x) ≤
      (∑ μ : Fin 4, ‖partialDeriv μ α x‖ ^ 2) +
        ∑ μ : Fin 4, partialDeriv μ (fun y => vField μ y * ‖α y‖ ^ 2) x := by
    intro x
    have hpd_norm : ∀ μ : Fin 4, partialDeriv μ (fun y => ‖α y‖ ^ 2) x =
        2 * inner ℝ (partialDeriv μ α x) (α x) := fun μ => by
      have heq : (fun y : R4 => ‖α y‖ ^ 2) = fun y => inner ℝ (α y) (α y) := by
        ext y; exact (real_inner_self_eq_norm_sq (α y)).symm
      rw [heq, partialDeriv_inner hα1 hα1 μ x, real_inner_comm (α x)]; ring
    have hpd_F : ∀ μ : Fin 4, partialDeriv μ (fun y => vField μ y * ‖α y‖ ^ 2) x =
        partialDeriv μ (vField μ) x * ‖α x‖ ^ 2 +
          2 * vField μ x * inner ℝ (partialDeriv μ α x) (α x) := fun μ => by
      rw [partialDeriv_mul (contDiff_vField μ) hnorm_sq μ x, hpd_norm μ]; ring
    have hsq_nonneg : 0 ≤ ∑ μ : Fin 4, ‖partialDeriv μ α x + vField μ x • α x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : ∑ μ : Fin 4, ‖partialDeriv μ α x + vField μ x • α x‖ ^ 2 =
        (∑ μ : Fin 4, ‖partialDeriv μ α x‖ ^ 2) +
        (∑ μ : Fin 4, partialDeriv μ (fun y => vField μ y * ‖α y‖ ^ 2) x) -
        ((∑ μ : Fin 4, partialDeriv μ (vField μ) x) - ∑ μ : Fin 4, (vField μ x) ^ 2) * ‖α x‖ ^ 2 := by
      simp_rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right, hpd_F]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        sub_mul, Finset.sum_mul, Finset.sum_mul]
      have hcomm : (∑ μ : Fin 4, (vField μ x) ^ 2 * ‖α x‖ ^ 2) =
          ∑ μ : Fin 4, ‖α x‖ ^ 2 * (vField μ x) ^ 2 :=
        Finset.sum_congr rfl fun μ _ => mul_comm _ _
      rw [hcomm]; ring
    have hdiv_v : (∑ μ : Fin 4, partialDeriv μ (vField μ) x) - ∑ μ : Fin 4, (vField μ x) ^ 2 =
        (4 + rSq x) / (1 + rSq x) ^ 2 := by
      simp_rw [partialDeriv_vField, vField, div_pow, ← Finset.sum_div, ← sub_div]
      congr 1
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      change 4 * (1 + rSq x) - 2 * rSq x - rSq x = 4 + rSq x
      ring
    have hge : 1 / (1 + rSq x) ≤ (4 + rSq x) / (1 + rSq x) ^ 2 := by
      have hp := one_add_rSq_pos x
      rw [div_le_div_iff₀ hp (sq_pos_of_pos hp)]
      nlinarith [rSq_nonneg x]
    have hmul : ‖α x‖ ^ 2 / (1 + rSq x) ≤ ((4 + rSq x) / (1 + rSq x) ^ 2) * ‖α x‖ ^ 2 := by
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)
    rw [hdiv_v] at hexpand
    linarith [hsq_nonneg, hexpand, hmul]
  have hint_lhs : Integrable (fun x : R4 => ‖α x‖ ^ 2 / (1 + rSq x)) volume :=
    ((hα.continuous.norm.pow 2).div (continuous_const.add contDiff_rSq.continuous)
      fun x => (one_add_rSq_pos x).ne').integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hαcs.isCompact fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))
  have hint_grad : Integrable (fun x : R4 => ∑ μ : Fin 4, ‖partialDeriv μ α x‖ ^ 2) volume :=
    integrable_finsetSum _ fun μ _ =>
      ((partialDeriv_continuous hα1 μ).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (partialDeriv_hasCompactSupport hαcs μ).isCompact
          fun x hx => by by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))
  have hint_div : Integrable (fun x : R4 => ∑ μ : Fin 4, partialDeriv μ (fun y => vField μ y * ‖α y‖ ^ 2) x) volume :=
    integrable_finsetSum _ fun μ _ =>
      (partialDeriv_continuous ((contDiff_vField μ).mul hnorm_sq) μ).integrable_of_hasCompactSupport
        (partialDeriv_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hαcs.isCompact fun x hx => by
            by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])) μ)
  have hle := integral_mono hint_lhs (hint_grad.add hint_div) hpw
  dsimp only [Pi.add_apply] at hle
  rw [integral_add hint_grad hint_div, integral_finsetSum _ fun μ _ =>
    (partialDeriv_continuous ((contDiff_vField μ).mul hnorm_sq) μ).integrable_of_hasCompactSupport
      (partialDeriv_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hαcs.isCompact fun x hx => by
          by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])) μ)] at hle
  simp only [hdiv_zero, Finset.sum_const_zero, add_zero] at hle
  exact hle

def bracketCLM {g : Type} [NormedAddCommGroup g] [InnerProductSpace ℝ g] [FiniteDimensional ℝ g]
    (bracket : g →ₗ[ℝ] g →ₗ[ℝ] g) : g →L[ℝ] g →L[ℝ] g :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => (bracket X).toContinuousLinearMap
      map_add' := fun X Y => by ext Z; simp
      map_smul' := fun c X => by ext Z; simp }

lemma bracketCLM_apply {g : Type} [NormedAddCommGroup g] [InnerProductSpace ℝ g] [FiniteDimensional ℝ g]
    (bracket : g →ₗ[ℝ] g →ₗ[ℝ] g) (X Y : g) :
    bracketCLM bracket X Y = bracket X Y := rfl

lemma contDiff_bracket {g : Type} [NormedAddCommGroup g] [InnerProductSpace ℝ g] [FiniteDimensional ℝ g]
    (bracket : g →ₗ[ℝ] g →ₗ[ℝ] g) {u v : R4 → g} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (fun x => bracket (u x) (v x)) :=
  (bracketCLM bracket).isBoundedBilinearMap.contDiff.comp (hu.prodMk hv)

lemma partialDeriv_bracket {g : Type} [NormedAddCommGroup g] [InnerProductSpace ℝ g] [FiniteDimensional ℝ g]
    (bracket : g →ₗ[ℝ] g →ₗ[ℝ] g) {u v : R4 → g} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (μ : Fin 4) (x : R4) :
    partialDeriv μ (fun y => bracket (u y) (v y)) x =
      bracket (partialDeriv μ u x) (v x) + bracket (u x) (partialDeriv μ v x) := by
  let B := bracketCLM bracket
  have h1 : HasFDerivAt (fun y => B (u y)) (B.comp (fderiv ℝ u x)) x :=
    B.hasFDerivAt.comp x (hu.differentiable one_ne_zero x).hasFDerivAt
  have hd := h1.clm_apply (hv.differentiable one_ne_zero x).hasFDerivAt
  unfold partialDeriv
  change fderiv ℝ (fun y => B (u y) (v y)) x (Pi.single μ (1 : ℝ)) = _
  rw [hd.fderiv]
  simp [B, bracketCLM_apply, add_comm]

lemma integral_norm_sq_pos {g : Type} [NormedAddCommGroup g] [InnerProductSpace ℝ g]
    {α : R4 → g} (hcont : Continuous α) (hcs : HasCompactSupport α) (hne : ∃ x : R4, α x ≠ 0) :
    0 < ∫ x : R4, ‖α x‖ ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hpos : 0 < ‖α x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx₀)
  have hopen : IsOpen {x : R4 | ‖α x₀‖ ^ 2 / 2 < ‖α x‖ ^ 2} :=
    isOpen_lt continuous_const (hcont.norm.pow 2)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen x₀ (by show ‖α x₀‖ ^ 2 / 2 < ‖α x₀‖ ^ 2; linarith)
  have hint : Integrable (fun x : R4 => ‖α x‖ ^ 2) volume :=
    (hcont.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))
  have hle1 : ∫ x in Metric.ball x₀ r, (‖α x₀‖ ^ 2 / 2) ≤ ∫ x in Metric.ball x₀ r, ‖α x‖ ^ 2 :=
    setIntegral_mono_on (integrableOn_const (by exact measure_ball_lt_top.ne))
      hint.integrableOn measurableSet_ball fun x hx => (hball hx).le
  have hle2 : ∫ x in Metric.ball x₀ r, ‖α x‖ ^ 2 ≤ ∫ x : R4, ‖α x‖ ^ 2 :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun x => sq_nonneg _)
  rw [setIntegral_const, smul_eq_mul] at hle1
  have hvol : 0 < (volume (Metric.ball x₀ r)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
  have hmul : 0 < (volume (Metric.ball x₀ r)).toReal * (‖α x₀‖ ^ 2 / 2) :=
    mul_pos hvol (by linarith)
  simpa [Measure.real] using lt_of_lt_of_le hmul (hle1.trans hle2)

end

end OMA.P_mo_332716

theorem OMA.solution : type_of% @OMA.S_mo_332716.main := by
  intro g _ _ _ bracket _ _ had
  open OMA.P_mo_332716 OMA.S_mo_332716 in
  let B := bracketCLM bracket
  let C : ℝ := ‖B‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨1 / (2 * C), by positivity, ?_⟩
  intro A hAsmooth hAcs hAdiv hAsmall α β hα hαcs hβ hβcs
  have hα1 : ContDiff ℝ 1 α := hα.of_le (by norm_num)
  have hβ1 : ContDiff ℝ 1 β := hβ.of_le (by norm_num)
  have hA1 : ∀ μ : Fin 4, ContDiff ℝ 1 (A μ) := fun μ => (hAsmooth μ).of_le (by norm_num)
  have hint_lap : ∀ (u v : R4 → g), ContDiff ℝ 2 u → HasCompactSupport u →
      ContDiff ℝ 2 v → HasCompactSupport v →
      Integrable (fun x : R4 => inner ℝ (- laplacian u x) (v x)) volume := by
    intro u v hu _ hv hvcs
    have hcont : Continuous (fun x : R4 => inner ℝ (- laplacian u x) (v x)) := by
      refine Continuous.inner (Continuous.neg ?_) hv.continuous
      exact continuous_finsetSum _ fun μ _ =>
        partialDeriv_continuous (contDiff_partialDeriv (n := 1) hu μ) μ
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hvcs.isCompact fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))
  have hint_br : ∀ (u v : R4 → g), ContDiff ℝ 2 u → HasCompactSupport u →
      ContDiff ℝ 2 v → HasCompactSupport v →
      Integrable (fun x : R4 => inner ℝ (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ u x)) (v x)) volume := by
    intro u v hu _ hv hvcs
    have hcont : Continuous (fun x : R4 => inner ℝ (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ u x)) (v x)) := by
      refine Continuous.inner (continuous_finsetSum _ fun μ _ => ?_) hv.continuous
      exact (contDiff_bracket bracket (hA1 μ) (contDiff_partialDeriv (n := 1) hu μ)).continuous
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hvcs.isCompact fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))
  have hsymm_br :
      ∫ x : R4, inner ℝ (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ α x)) (β x) =
        ∫ x : R4, inner ℝ (α x) (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ β x)) := by
    have hzero : ∀ μ : Fin 4,
        ∫ x : R4, partialDeriv μ (fun y => inner ℝ (bracket (A μ y) (α y)) (β y)) x = 0 := fun μ =>
      integral_partialDeriv_eq_zero
        ((contDiff_bracket bracket (hA1 μ) hα1).inner ℝ hβ1)
        (HasCompactSupport.of_support_subset_isCompact hβcs.isCompact fun x hx => by
          by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])) μ
    have hsum0 : ∫ x : R4, ∑ μ : Fin 4, partialDeriv μ (fun y => inner ℝ (bracket (A μ y) (α y)) (β y)) x = 0 := by
      rw [integral_finsetSum _ fun μ _ =>
        (partialDeriv_continuous ((contDiff_bracket bracket (hA1 μ) hα1).inner ℝ hβ1) μ).integrable_of_hasCompactSupport
          (partialDeriv_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact hβcs.isCompact fun x hx => by
              by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])) μ)]
      simp [hzero]
    have hpw : ∀ x : R4,
        ∑ μ : Fin 4, partialDeriv μ (fun y => inner ℝ (bracket (A μ y) (α y)) (β y)) x =
          inner ℝ (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ α x)) (β x) -
            inner ℝ (α x) (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ β x)) := by
      intro x
      have hterm : ∀ μ : Fin 4,
          partialDeriv μ (fun y => inner ℝ (bracket (A μ y) (α y)) (β y)) x =
            inner ℝ (bracket (partialDeriv μ (A μ) x) (α x)) (β x) +
            inner ℝ (bracket (A μ x) (partialDeriv μ α x)) (β x) -
            inner ℝ (α x) (bracket (A μ x) (partialDeriv μ β x)) := fun μ => by
        rw [partialDeriv_inner (contDiff_bracket bracket (hA1 μ) hα1) hβ1 μ x,
          partialDeriv_bracket bracket (hA1 μ) hα1 μ x, inner_add_left]
        have hskew := had (A μ x) (α x) (partialDeriv μ β x)
        linarith
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← sum_inner, ← inner_sum]
      have hdiv0 : ∑ μ : Fin 4, bracket (partialDeriv μ (A μ) x) (α x) = 0 := by
        have hlin : (∑ μ : Fin 4, bracket (partialDeriv μ (A μ) x) (α x)) =
            bracket (∑ μ : Fin 4, partialDeriv μ (A μ) x) (α x) := by
          simp [map_sum]
        rw [hlin, hAdiv x, map_zero, LinearMap.zero_apply]
      rw [hdiv0, inner_zero_left, zero_add]
    simp_rw [hpw] at hsum0
    have hint_rhs : Integrable (fun x : R4 => inner ℝ (α x) (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ β x))) volume := by
      have heq : (fun x : R4 => inner ℝ (α x) (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ β x))) =
          fun x => inner ℝ (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ β x)) (α x) := by
        ext x; exact real_inner_comm _ _
      rw [heq]; exact hint_br β α hβ hβcs hα hαcs
    rw [integral_sub (hint_br α β hα hαcs hβ hβcs) hint_rhs] at hsum0
    linarith
  have hsymm : ∫ x : R4, inner ℝ (gribovOp bracket A α x) (β x) =
      ∫ x : R4, inner ℝ (α x) (gribovOp bracket A β x) := by
    have hL1 : (fun x : R4 => inner ℝ (gribovOp bracket A α x) (β x)) =
        fun x => inner ℝ (- laplacian α x) (β x) +
          inner ℝ (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ α x)) (β x) := by
      ext x; exact inner_add_left _ _ _
    have hL2 : (fun x : R4 => inner ℝ (α x) (gribovOp bracket A β x)) =
        fun x => inner ℝ (- laplacian β x) (α x) +
          inner ℝ (α x) (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ β x)) := by
      ext x; rw [gribovOp, inner_add_right, real_inner_comm (α x) (- laplacian β x)]
    have hint_rhs : Integrable (fun x : R4 => inner ℝ (α x) (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ β x))) volume := by
      have heq : (fun x : R4 => inner ℝ (α x) (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ β x))) =
          fun x => inner ℝ (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ β x)) (α x) := by
        ext x; exact real_inner_comm _ _
      rw [heq]; exact hint_br β α hβ hβcs hα hαcs
    rw [hL1, hL2, integral_add (hint_lap α β hα hαcs hβ hβcs) (hint_br α β hα hαcs hβ hβcs),
      integral_add (hint_lap β α hβ hβcs hα hαcs) hint_rhs,
      integral_laplacian_inner hα hαcs hβ hβcs, integral_laplacian_inner hβ hβcs hα hαcs, hsymm_br]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact Finset.sum_congr rfl fun μ _ => real_inner_comm _ _
  have hpos : 0 ≤ ∫ x : R4, inner ℝ (gribovOp bracket A α x) (α x) := by
    have hL : (fun x : R4 => inner ℝ (gribovOp bracket A α x) (α x)) =
        fun x => inner ℝ (- laplacian α x) (α x) +
          inner ℝ (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ α x)) (α x) := by
      ext x; exact inner_add_left _ _ _
    rw [hL, integral_add (hint_lap α α hα hαcs hα hαcs) (hint_br α α hα hαcs hα hαcs),
      integral_laplacian_inner hα hαcs hα hαcs]
    have hgrad_eq : (fun x : R4 => ∑ μ : Fin 4, inner ℝ (partialDeriv μ α x) (partialDeriv μ α x)) =
        fun x => ∑ μ : Fin 4, ‖partialDeriv μ α x‖ ^ 2 := by
      ext x; exact Finset.sum_congr rfl fun μ _ => real_inner_self_eq_norm_sq _
    rw [hgrad_eq]
    have hpw : ∀ x : R4,
        - (1 / 2 * (∑ μ : Fin 4, ‖partialDeriv μ α x‖ ^ 2) + 1 / 2 * (‖α x‖ ^ 2 / (1 + rSq x))) ≤
          inner ℝ (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ α x)) (α x) := by
      intro x
      have hterm : ∀ μ : Fin 4,
          |inner ℝ (bracket (A μ x) (partialDeriv μ α x)) (α x)| ≤
            1 / 2 * ‖partialDeriv μ α x‖ ^ 2 + 1 / 8 * (‖α x‖ ^ 2 / (1 + rSq x)) := by
        intro μ
        have hcs_in := abs_real_inner_le_norm (bracket (A μ x) (partialDeriv μ α x)) (α x)
        have hbr : ‖bracket (A μ x) (partialDeriv μ α x)‖ ≤ C * ‖A μ x‖ * ‖partialDeriv μ α x‖ := by
          have h1 : ‖B (A μ x) (partialDeriv μ α x)‖ ≤ ‖B (A μ x)‖ * ‖partialDeriv μ α x‖ :=
            ContinuousLinearMap.le_opNorm _ _
          have h2 : ‖B (A μ x)‖ ≤ ‖B‖ * ‖A μ x‖ := ContinuousLinearMap.le_opNorm _ _
          have h3 : ‖B‖ * ‖A μ x‖ ≤ C * ‖A μ x‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) (norm_nonneg _))
        have hs := hAsmall x μ
        have hsq_pos : 0 < Real.sqrt (1 + rSq x) := Real.sqrt_pos.2 (one_add_rSq_pos x)
        have hA_le : C * ‖A μ x‖ ≤ (1 / 2) / Real.sqrt (1 + rSq x) := by
          have h1 : C * (Real.sqrt (1 + rSq x) * ‖A μ x‖) ≤ C * (1 / (2 * C)) :=
            mul_le_mul_of_nonneg_left hs hC.le
          have h2 : C * (1 / (2 * C)) = 1 / 2 := by field_simp [hC.ne']
          rw [le_div_iff₀ hsq_pos]
          linarith
        have hprod : C * ‖A μ x‖ * ‖partialDeriv μ α x‖ * ‖α x‖ ≤
            (1 / 2) * (‖partialDeriv μ α x‖ * (‖α x‖ / Real.sqrt (1 + rSq x))) := by
          have h1 : C * ‖A μ x‖ * (‖partialDeriv μ α x‖ * ‖α x‖) ≤
              ((1 / 2) / Real.sqrt (1 + rSq x)) * (‖partialDeriv μ α x‖ * ‖α x‖) :=
            mul_le_mul_of_nonneg_right hA_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          calc C * ‖A μ x‖ * ‖partialDeriv μ α x‖ * ‖α x‖
              = C * ‖A μ x‖ * (‖partialDeriv μ α x‖ * ‖α x‖) := by ring
            _ ≤ ((1 / 2) / Real.sqrt (1 + rSq x)) * (‖partialDeriv μ α x‖ * ‖α x‖) := h1
            _ = (1 / 2) * (‖partialDeriv μ α x‖ * (‖α x‖ / Real.sqrt (1 + rSq x))) := by ring
        have hamgm : ‖partialDeriv μ α x‖ * (‖α x‖ / Real.sqrt (1 + rSq x)) ≤
            ‖partialDeriv μ α x‖ ^ 2 + (1 / 4) * (‖α x‖ ^ 2 / (1 + rSq x)) := by
          have hsq : (‖α x‖ / Real.sqrt (1 + rSq x)) ^ 2 = ‖α x‖ ^ 2 / (1 + rSq x) := by
            rw [div_pow, Real.sq_sqrt (one_add_rSq_pos x).le]
          nlinarith [sq_nonneg (‖partialDeriv μ α x‖ - (1 / 2) * (‖α x‖ / Real.sqrt (1 + rSq x))), hsq]
        have hle := hcs_in.trans (mul_le_mul_of_nonneg_right hbr (norm_nonneg _))
        linarith
      have hsum_le : |inner ℝ (∑ μ : Fin 4, bracket (A μ x) (partialDeriv μ α x)) (α x)| ≤
          1 / 2 * (∑ μ : Fin 4, ‖partialDeriv μ α x‖ ^ 2) + 1 / 2 * (‖α x‖ ^ 2 / (1 + rSq x)) := by
        rw [sum_inner]
        calc |∑ μ : Fin 4, inner ℝ (bracket (A μ x) (partialDeriv μ α x)) (α x)|
            ≤ ∑ μ : Fin 4, |inner ℝ (bracket (A μ x) (partialDeriv μ α x)) (α x)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ μ : Fin 4, (1 / 2 * ‖partialDeriv μ α x‖ ^ 2 + 1 / 8 * (‖α x‖ ^ 2 / (1 + rSq x))) :=
              Finset.sum_le_sum fun μ _ => hterm μ
          _ = 1 / 2 * (∑ μ : Fin 4, ‖partialDeriv μ α x‖ ^ 2) + 1 / 2 * (‖α x‖ ^ 2 / (1 + rSq x)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]; ring
      linarith [(abs_le.1 hsum_le).1]
    have hint_grad : Integrable (fun x : R4 => ∑ μ : Fin 4, ‖partialDeriv μ α x‖ ^ 2) volume :=
      integrable_finsetSum _ fun μ _ =>
        ((partialDeriv_continuous hα1 μ).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (partialDeriv_hasCompactSupport hαcs μ).isCompact
            fun x hx => by by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))
    have hint_hardy : Integrable (fun x : R4 => ‖α x‖ ^ 2 / (1 + rSq x)) volume :=
      ((hα.continuous.norm.pow 2).div (continuous_const.add contDiff_rSq.continuous)
        fun x => (one_add_rSq_pos x).ne').integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hαcs.isCompact fun x hx => by
          by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))
    have hlow := integral_mono ((hint_grad.const_mul (1 / 2)).add (hint_hardy.const_mul (1 / 2))).neg
      (hint_br α α hα hαcs hα hαcs) hpw
    dsimp only [Pi.neg_apply, Pi.add_apply] at hlow
    rw [integral_neg, integral_add (hint_grad.const_mul _) (hint_hardy.const_mul _),
      integral_const_mul, integral_const_mul] at hlow
    linarith [hardy_R4 hα hαcs]
  refine ⟨hsymm, hpos, fun lam hlam hne => ?_⟩
  have heig : ∫ x : R4, inner ℝ (gribovOp bracket A α x) (α x) = lam * ∫ x : R4, ‖α x‖ ^ 2 := by
    have h1 : (fun x : R4 => inner ℝ (gribovOp bracket A α x) (α x)) =
        fun x => lam * ‖α x‖ ^ 2 := by
      ext x; rw [hlam x, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [h1, integral_const_mul]
  rw [heig] at hpos
  have hnorm_pos := integral_norm_sq_pos hα.continuous hαcs hne
  nlinarith
