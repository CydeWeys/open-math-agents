import OMAStatements.S_mo_422892

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal Topology MeasureTheory

namespace Mo422892Proof

noncomputable section

open OMA.S_mo_422892

abbrev Y (T : ℕ) (i : Fin (T + 1)) := Fin (i.val + 1) → Set.Icc (0 : ℝ) 1

def proj (T : ℕ) (i : Fin (T + 1)) (x : Path T) : Y T i :=
  fun m => x ⟨m.val, by omega⟩

lemma continuous_proj (T : ℕ) (i : Fin (T + 1)) : Continuous (proj T i) :=
  continuous_pi fun m => continuous_apply (⟨m.val, by omega⟩ : Fin (T + 1))

def F_nat (T : ℕ) : Filtration (Fin (T + 1)) (inferInstance : MeasurableSpace (Path T)) where
  seq i := ⨆ (k : Fin (T + 1)) (_ : k ≤ i),
    MeasurableSpace.comap (fun x : Path T => x k) inferInstance
  mono' _ _ hij := biSup_mono fun _ hk => hk.trans hij
  le' _ := iSup₂_le fun k _ => (continuous_apply k).measurable.comap_le

lemma F_nat_eq_comap_proj (T : ℕ) (i : Fin (T + 1)) :
    (F_nat T i) = MeasurableSpace.comap (proj T i) inferInstance := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun k hk => ?_
    have hcomp : (fun x : Path T => x k) =
        (fun y : Y T i => y ⟨k.val, Nat.lt_succ_of_le hk⟩) ∘ proj T i := by
      ext x
      rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  · change MeasurableSpace.comap (proj T i)
      (⨆ m : Fin (i.val + 1), MeasurableSpace.comap (fun y : Y T i => y m) inferInstance) ≤
      F_nat T i
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun m => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂ (f := fun (k : Fin (T + 1)) (_ : k ≤ i) =>
      MeasurableSpace.comap (fun x : Path T => x k) inferInstance)
      ⟨m.val, by omega⟩ (Nat.le_of_lt_succ m.isLt)

def X (T : ℕ) (i : Fin (T + 1)) (x : Path T) : ℝ := (x i : ℝ)

lemma continuous_X (T : ℕ) (i : Fin (T + 1)) : Continuous (X T i) :=
  continuous_subtype_val.comp (continuous_apply i)

lemma stronglyAdapted_X (T : ℕ) : StronglyAdapted (F_nat T) (X T) := by
  intro i
  have hmeas : Measurable[F_nat T i] (fun x : Path T => x i) :=
    Measurable.of_comap_le (le_iSup₂ (f := fun (k : Fin (T + 1)) (_ : k ≤ i) =>
      MeasurableSpace.comap (fun x : Path T => x k) inferInstance) i le_rfl)
  exact (continuous_subtype_val.measurable.comp hmeas).stronglyMeasurable

lemma integrable_continuous_path {T : ℕ} (P : ProbabilityMeasure (Path T))
    {f : Path T → ℝ} (hf : Continuous f) : Integrable f (P : Measure (Path T)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

def bdrySet (T : ℕ) : Set (Path T) :=
  {x | (x 0 : ℝ) = 1 / 2 ∧ ((x (Fin.last T) : ℝ) = 0 ∨ (x (Fin.last T) : ℝ) = 1)}

lemma isClosed_bdrySet (T : ℕ) : IsClosed (bdrySet T) := by
  have h0 : IsClosed {x : Path T | (x 0 : ℝ) = 1 / 2} :=
    isClosed_eq (continuous_X T 0) continuous_const
  have h1 : IsClosed {x : Path T | (x (Fin.last T) : ℝ) = 0} :=
    isClosed_eq (continuous_X T (Fin.last T)) continuous_const
  have h2 : IsClosed {x : Path T | (x (Fin.last T) : ℝ) = 1} :=
    isClosed_eq (continuous_X T (Fin.last T)) continuous_const
  exact h0.inter (h1.union h2)

lemma isClosed_crossingEvent (T : ℕ) (ε d : ℝ) (k : ℕ) :
    IsClosed (crossingEvent (T := T) ε d k) := by
  let Valid := {p : (Fin k → Fin (T + 1)) × (Fin k → Fin (T + 1)) //
    (∀ i, p.1 i < p.2 i) ∧ ∀ i j, i < j → p.2 i < p.1 j}
  have heq : crossingEvent (T := T) ε d k =
      ⋃ p : Valid, ⋂ i : Fin k,
        {x : Path T | d * ((x (p.1.1 i) : ℝ) - 1 / 2) ≤ -ε ∧
          ε ≤ d * ((x (p.1.2 i) : ℝ) - 1 / 2)} := by
    ext x
    simp only [crossingEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter,
      Subtype.exists, Prod.exists, Valid]
    constructor
    · rintro ⟨s, t, h1, h2⟩
      exact ⟨s, t, ⟨fun i => (h1 i).1, h2⟩, fun i => ⟨(h1 i).2.1, (h1 i).2.2⟩⟩
    · rintro ⟨s, t, ⟨h1, h2⟩, h3⟩
      exact ⟨s, t, fun i => ⟨h1 i, (h3 i).1, (h3 i).2⟩, h2⟩
  rw [heq]
  refine isClosed_iUnion_of_finite fun p => isClosed_iInter fun i => ?_
  refine IsClosed.inter ?_ ?_
  · exact isClosed_Iic.preimage (continuous_const.mul ((continuous_X T (p.1.1 i)).sub continuous_const))
  · exact isClosed_Ici.preimage (continuous_const.mul ((continuous_X T (p.1.2 i)).sub continuous_const))

lemma upperSemicontinuous_measure_closed {T : ℕ} {C : Set (Path T)} (hC : IsClosed C) :
    UpperSemicontinuous (fun P : ProbabilityMeasure (Path T) => ((P : Measure (Path T)) C).toReal) := by
  intro P₀ r hr
  have hr_pos : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hr
  have hlt : (P₀ : Measure (Path T)) C < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ C)]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hr
  have hlimsup : (𝓝 P₀).limsup (fun P : ProbabilityMeasure (Path T) => (P : Measure (Path T)) C) ≤
      (P₀ : Measure (Path T)) C :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hC
  have hev : ∀ᶠ P : ProbabilityMeasure (Path T) in 𝓝 P₀,
      (P : Measure (Path T)) C < ENNReal.ofReal r :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hlimsup hlt)
  filter_upwards [hev] with P hP
  calc
    ((P : Measure (Path T)) C).toReal < (ENNReal.ofReal r).toReal :=
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hP
    _ = r := ENNReal.toReal_ofReal hr_pos.le

lemma upperSemicontinuous_expectedCrossings (T : ℕ) (ε : ℝ) :
    UpperSemicontinuous (fun P : ProbabilityMeasure (Path T) => expectedCrossings ε P) := by
  unfold expectedCrossings
  refine upperSemicontinuous_sum fun k _ => ?_
  exact (upperSemicontinuous_measure_closed (isClosed_crossingEvent T ε 1 k)).add
    (upperSemicontinuous_measure_closed (isClosed_crossingEvent T ε (-1) k))

lemma ae_bdry_iff {T : ℕ} (P : ProbabilityMeasure (Path T)) :
    (∀ᵐ x ∂(P : Measure (Path T)), x ∈ bdrySet T) ↔
      1 ≤ ((P : Measure (Path T)) (bdrySet T)).toReal := by
  have hm : MeasurableSet (bdrySet T) := (isClosed_bdrySet T).measurableSet
  constructor
  · intro hae
    rw [ae_iff] at hae
    change (P : Measure (Path T)) (bdrySet T)ᶜ = 0 at hae
    have hcomp : (P : Measure (Path T)) (bdrySet T) = 1 := by
      have h1 := measure_compl hm (measure_ne_top (P : Measure (Path T)) (bdrySet T))
      rw [hae, measure_univ] at h1
      have hle_univ : (P : Measure (Path T)) (bdrySet T) ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      have := congr_arg (fun z => z + (P : Measure (Path T)) (bdrySet T)) h1
      simp only [zero_add] at this
      rw [tsub_add_cancel_of_le hle_univ] at this
      exact this
    rw [hcomp, ENNReal.toReal_one]
  · intro hge
    have hle_m : (P : Measure (Path T)) (bdrySet T) ≤ 1 :=
      (measure_mono (Set.subset_univ (bdrySet T))).trans_eq measure_univ
    have hle : ((P : Measure (Path T)) (bdrySet T)).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle_m
    have heq_real : ((P : Measure (Path T)) (bdrySet T)).toReal = 1 := le_antisymm hle hge
    have heq : (P : Measure (Path T)) (bdrySet T) = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), heq_real, ENNReal.ofReal_one]
    rw [ae_iff]
    change (P : Measure (Path T)) (bdrySet T)ᶜ = 0
    rw [measure_compl hm (measure_ne_top _ _), measure_univ, heq, tsub_self]

def martingaleCond {T : ℕ} (P : ProbabilityMeasure (Path T)) : Prop :=
  ∀ (i : Fin (T + 1)) (hi : i.val < T) (φ : C(Y T i, ℝ)),
    ∫ x, φ (proj T i x) * (X T ⟨i.val + 1, by omega⟩ x - X T i x) ∂(P : Measure (Path T)) = 0

lemma isClosed_martingaleCond (T : ℕ) :
    IsClosed {P : ProbabilityMeasure (Path T) | martingaleCond P} := by
  have heq : {P : ProbabilityMeasure (Path T) | martingaleCond P} =
      ⋂ (i : Fin (T + 1)) (hi : i.val < T) (φ : C(Y T i, ℝ)),
        (fun P : ProbabilityMeasure (Path T) =>
          ∫ x, (⟨fun x => φ (proj T i x) * (X T ⟨i.val + 1, by omega⟩ x - X T i x),
            (φ.continuous.comp (continuous_proj T i)).mul
              ((continuous_X T ⟨i.val + 1, by omega⟩).sub (continuous_X T i))⟩ : C(Path T, ℝ)) x
            ∂P) ⁻¹' {0} := by
    ext P
    simp only [Set.mem_ofPred_eq, martingaleCond, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, ContinuousMap.coe_mk]
  rw [heq]
  refine isClosed_iInter fun i => isClosed_iInter fun hi => isClosed_iInter fun φ => ?_
  exact isClosed_singleton.preimage (ProbabilityMeasure.continuous_integral_continuousMap _)

lemma F_nat_le_of_martingale {T : ℕ} (P : ProbabilityMeasure (Path T))
    (F : Filtration (Fin (T + 1)) (inferInstance : MeasurableSpace (Path T)))
    (hF : Martingale (X T) F (P : Measure (Path T))) (i : Fin (T + 1)) :
    F_nat T i ≤ F i := by
  refine iSup₂_le fun k hk => ?_
  have hsm : StronglyMeasurable[F i] (X T k) := (hF.stronglyAdapted k).mono (F.mono hk)
  have hmk : (fun x : Path T => x k) =
      fun x => ⟨X T k x, (x k).2⟩ := by
    ext x
    rfl
  have hm : Measurable[F i] (fun x : Path T => x k) := by
    rw [hmk]
    exact hsm.measurable.subtype_mk
  exact hm.comap_le

lemma martingaleCond_of_exists_martingale {T : ℕ} {P : ProbabilityMeasure (Path T)}
    (h : ∃ F : Filtration (Fin (T + 1)) (inferInstance : MeasurableSpace (Path T)),
      Martingale (X T) F (P : Measure (Path T))) :
    martingaleCond P := by
  obtain ⟨F, hF⟩ := h
  let μ : Measure (Path T) := P
  intro i hi φ
  let j : Fin (T + 1) := ⟨i.val + 1, by omega⟩
  have hij : i ≤ j := Nat.le_succ i.val
  have hle : F_nat T i ≤ F i := F_nat_le_of_martingale P F hF i
  let g : Path T → ℝ := fun x => φ (proj T i x)
  have hg_sm : StronglyMeasurable[F i] g := by
    have hpm : Measurable[F_nat T i] (proj T i) := by
      rw [F_nat_eq_comap_proj T i]
      exact measurable_iff_comap_le.mpr le_rfl
    exact (φ.continuous.measurable.comp (hpm.mono hle le_rfl)).stronglyMeasurable
  have hg_cont : Continuous g := φ.continuous.comp (continuous_proj T i)
  have hdiff_int : Integrable (fun x => X T j x - X T i x) μ :=
    (hF.integrable j).sub (hF.integrable i)
  have hprod_int : Integrable (g * (X T j - X T i)) μ :=
    integrable_continuous_path P (hg_cont.mul ((continuous_X T j).sub (continuous_X T i)))
  have hpull : μ[g * (X T j - X T i) | F i] =ᵐ[μ] g * μ[X T j - X T i | F i] :=
    condExp_mul_of_stronglyMeasurable_left hg_sm hprod_int hdiff_int
  have hcond_zero : μ[X T j - X T i | F i] =ᵐ[μ] 0 := by
    have h1 := condExp_sub (hF.integrable j) (hF.integrable i) (F i)
    have h2 := hF.condExp_ae_eq hij
    have h3 : μ[X T i | F i] = X T i :=
      condExp_of_stronglyMeasurable (F.le i) (hF.stronglyAdapted i) (hF.integrable i)
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2, h3, sub_self, Pi.zero_apply]
  have hzero : μ[g * (X T j - X T i) | F i] =ᵐ[μ] 0 := by
    filter_upwards [hpull, hcond_zero] with x hx1 hx2
    simp only [hx1, Pi.mul_apply, hx2, Pi.zero_apply, mul_zero]
  have hint := integral_condExp (μ := μ) (m := F i) (F.le i) (f := g * (X T j - X T i))
  calc
    ∫ x, φ (proj T i x) * (X T j x - X T i x) ∂μ
      = ∫ x, (g * (X T j - X T i)) x ∂μ := rfl
    _ = ∫ x, μ[g * (X T j - X T i) | F i] x ∂μ := hint.symm
    _ = ∫ _, (0 : ℝ) ∂μ := integral_congr_ae hzero
    _ = 0 := by simp

lemma setIntegral_succ_eq_of_martingaleCond {T : ℕ} {P : ProbabilityMeasure (Path T)}
    (hmc : martingaleCond P) (i : Fin (T + 1)) (hi : i.val < T)
    {s : Set (Path T)} (hs : MeasurableSet[F_nat T i] s) :
    ∫ x in s, X T ⟨i.val + 1, by omega⟩ x ∂(P : Measure (Path T)) =
      ∫ x in s, X T i x ∂(P : Measure (Path T)) := by
  let j : Fin (T + 1) := ⟨i.val + 1, by omega⟩
  let D : Path T → ℝ := fun x => X T j x - X T i x
  let Dpos : Path T → ℝ := fun x => max (D x) 0
  let Dneg : Path T → ℝ := fun x => max (-D x) 0
  have hD_cont : Continuous D := (continuous_X T j).sub (continuous_X T i)
  have hDpos_cont : Continuous Dpos := hD_cont.max continuous_const
  have hDneg_cont : Continuous Dneg := hD_cont.neg.max continuous_const
  have hDpos_nn : ∀ x, 0 ≤ Dpos x := fun x => le_max_right _ _
  have hDneg_nn : ∀ x, 0 ≤ Dneg x := fun x => le_max_right _ _
  have hDpos_le : ∀ x, Dpos x ≤ 1 := fun x => by
    refine max_le ?_ zero_le_one
    have hx0 : (0 : ℝ) ≤ (x j : ℝ) := (x j).2.1
    have hx1 : (x j : ℝ) ≤ 1 := (x j).2.2
    have hy0 : (0 : ℝ) ≤ (x i : ℝ) := (x i).2.1
    have hy1 : (x i : ℝ) ≤ 1 := (x i).2.2
    dsimp [D, X]; linarith
  have hDneg_le : ∀ x, Dneg x ≤ 1 := fun x => by
    refine max_le ?_ zero_le_one
    have hx0 : (0 : ℝ) ≤ (x j : ℝ) := (x j).2.1
    have hx1 : (x j : ℝ) ≤ 1 := (x j).2.2
    have hy0 : (0 : ℝ) ≤ (x i : ℝ) := (x i).2.1
    have hy1 : (x i : ℝ) ≤ 1 := (x i).2.2
    dsimp [D, X]; linarith
  let ν₁ : Measure (Path T) := (P : Measure (Path T)).withDensity fun x => ENNReal.ofReal (Dpos x)
  let ν₂ : Measure (Path T) := (P : Measure (Path T)).withDensity fun x => ENNReal.ofReal (Dneg x)
  have hν₁_fin : IsFiniteMeasure ν₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    calc
      ∫⁻ x in Set.univ, ENNReal.ofReal (Dpos x) ∂(P : Measure (Path T))
        ≤ ∫⁻ _ in Set.univ, (1 : ℝ≥0∞) ∂(P : Measure (Path T)) :=
          setLIntegral_mono' MeasurableSet.univ fun x _ => by
            simpa using ENNReal.ofReal_le_ofReal (hDpos_le x)
      _ = (P : Measure (Path T)) Set.univ := by simp
      _ < ⊤ := measure_lt_top _ _
  have hν₂_fin : IsFiniteMeasure ν₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    calc
      ∫⁻ x in Set.univ, ENNReal.ofReal (Dneg x) ∂(P : Measure (Path T))
        ≤ ∫⁻ _ in Set.univ, (1 : ℝ≥0∞) ∂(P : Measure (Path T)) :=
          setLIntegral_mono' MeasurableSet.univ fun x _ => by
            simpa using ENNReal.ofReal_le_ofReal (hDneg_le x)
      _ = (P : Measure (Path T)) Set.univ := by simp
      _ < ⊤ := measure_lt_top _ _
  have hproj_meas : Measurable (proj T i) := (continuous_proj T i).measurable
  let μ₁ : FiniteMeasure (Y T i) :=
    ⟨Measure.map (proj T i) ν₁, Measure.isFiniteMeasure_map _ _⟩
  let μ₂ : FiniteMeasure (Y T i) :=
    ⟨Measure.map (proj T i) ν₂, Measure.isFiniteMeasure_map _ _⟩
  have hμ_eq : μ₁ = μ₂ := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    have hf_int1 : Integrable (fun x => f (proj T i x)) ν₁ :=
      (f.continuous.comp (continuous_proj T i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hf_int2 : Integrable (fun x => f (proj T i x)) ν₂ :=
      (f.continuous.comp (continuous_proj T i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have heq1 : ∫ y, f y ∂(μ₁ : Measure (Y T i)) =
        ∫ x, f (proj T i x) * Dpos x ∂(P : Measure (Path T)) := by
      change ∫ y, f y ∂Measure.map (proj T i) ν₁ = _
      rw [integral_map hproj_meas.aemeasurable f.continuous.aestronglyMeasurable]
      rw [integral_withDensity_eq_integral_toReal_smul (hDpos_cont.measurable.ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hDpos_nn x), smul_eq_mul, mul_comm]
    have heq2 : ∫ y, f y ∂(μ₂ : Measure (Y T i)) =
        ∫ x, f (proj T i x) * Dneg x ∂(P : Measure (Path T)) := by
      change ∫ y, f y ∂Measure.map (proj T i) ν₂ = _
      rw [integral_map hproj_meas.aemeasurable f.continuous.aestronglyMeasurable]
      rw [integral_withDensity_eq_integral_toReal_smul (hDneg_cont.measurable.ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hDneg_nn x), smul_eq_mul, mul_comm]
    rw [heq1, heq2, ← sub_eq_zero]
    have hi1 : Integrable (fun x => f (proj T i x) * Dpos x) (P : Measure (Path T)) :=
      integrable_continuous_path P ((f.continuous.comp (continuous_proj T i)).mul hDpos_cont)
    have hi2 : Integrable (fun x => f (proj T i x) * Dneg x) (P : Measure (Path T)) :=
      integrable_continuous_path P ((f.continuous.comp (continuous_proj T i)).mul hDneg_cont)
    rw [← integral_sub hi1 hi2]
    have hsub : (fun x => f (proj T i x) * Dpos x - f (proj T i x) * Dneg x) =
        fun x => f.toContinuousMap (proj T i x) * D x := by
      ext x
      dsimp [Dpos, Dneg]
      rw [← mul_sub]
      congr 1
      simp only [max_def]
      split_ifs <;> linarith
    rw [hsub]
    exact hmc i hi f.toContinuousMap
  rw [F_nat_eq_comap_proj T i] at hs
  obtain ⟨t, ht_meas, hst⟩ := hs
  have hmap_eq : Measure.map (proj T i) ν₁ t = Measure.map (proj T i) ν₂ t := by
    have := congr_arg (fun (m : FiniteMeasure (Y T i)) => (m : Measure (Y T i)) t) hμ_eq
    exact this
  rw [Measure.map_apply hproj_meas ht_meas, Measure.map_apply hproj_meas ht_meas, hst] at hmap_eq
  have hs_meas : MeasurableSet s := (F_nat T).le i s (by rw [F_nat_eq_comap_proj]; exact ⟨t, ht_meas, hst⟩)
  rw [withDensity_apply _ hs_meas, withDensity_apply _ hs_meas] at hmap_eq
  have hi_pos : IntegrableOn Dpos s (P : Measure (Path T)) :=
    (integrable_continuous_path P hDpos_cont).integrableOn
  have hi_neg : IntegrableOn Dneg s (P : Measure (Path T)) :=
    (integrable_continuous_path P hDneg_cont).integrableOn
  have hof1 := ofReal_integral_eq_lintegral_ofReal hi_pos (Filter.Eventually.of_forall hDpos_nn)
  have hof2 := ofReal_integral_eq_lintegral_ofReal hi_neg (Filter.Eventually.of_forall hDneg_nn)
  have hreal_eq : ENNReal.ofReal (∫ x in s, Dpos x ∂(P : Measure (Path T))) =
      ENNReal.ofReal (∫ x in s, Dneg x ∂(P : Measure (Path T))) := by
    rw [hof1, hof2, hmap_eq]
  have hint_pos_nn : 0 ≤ ∫ x in s, Dpos x ∂(P : Measure (Path T)) :=
    setIntegral_nonneg hs_meas fun x _ => hDpos_nn x
  have hint_neg_nn : 0 ≤ ∫ x in s, Dneg x ∂(P : Measure (Path T)) :=
    setIntegral_nonneg hs_meas fun x _ => hDneg_nn x
  have hpos_neg_eq : ∫ x in s, Dpos x ∂(P : Measure (Path T)) =
      ∫ x in s, Dneg x ∂(P : Measure (Path T)) :=
    (ENNReal.ofReal_eq_ofReal_iff hint_pos_nn hint_neg_nn).mp hreal_eq
  have hD_eq : ∫ x in s, D x ∂(P : Measure (Path T)) = 0 := by
    have hsplit : D = fun x => Dpos x - Dneg x := by
      ext x
      dsimp [Dpos, Dneg]
      simp only [max_def]
      split_ifs <;> linarith
    rw [hsplit, integral_sub hi_pos hi_neg, hpos_neg_eq, sub_self]
  have hiX : IntegrableOn (X T i) s (P : Measure (Path T)) :=
    (integrable_continuous_path P (continuous_X T i)).integrableOn
  have hjX : IntegrableOn (X T j) s (P : Measure (Path T)) :=
    (integrable_continuous_path P (continuous_X T j)).integrableOn
  change ∫ x in s, (X T j x - X T i x) ∂(P : Measure (Path T)) = 0 at hD_eq
  rw [integral_sub hjX hiX, sub_eq_zero] at hD_eq
  exact hD_eq

lemma exists_martingale_of_martingaleCond {T : ℕ} {P : ProbabilityMeasure (Path T)}
    (hmc : martingaleCond P) :
    ∃ F : Filtration (Fin (T + 1)) (inferInstance : MeasurableSpace (Path T)),
      Martingale (X T) F (P : Measure (Path T)) := by
  refine ⟨F_nat T, stronglyAdapted_X T, fun i j hij => ?_⟩
  have hset_eq : ∀ s : Set (Path T), MeasurableSet[F_nat T i] s →
      ∫ x in s, X T j x ∂(P : Measure (Path T)) = ∫ x in s, X T i x ∂(P : Measure (Path T)) := by
    have hnat : ∀ (n : ℕ) (hn : n ≤ T) (hni : i.val ≤ n), ∀ s : Set (Path T),
        MeasurableSet[F_nat T i] s →
        ∫ x in s, X T ⟨n, by omega⟩ x ∂(P : Measure (Path T)) =
          ∫ x in s, X T i x ∂(P : Measure (Path T)) := by
      intro n hn hni s hs
      induction n, hni using Nat.le_induction with
      | base =>
        have hi_eq : (⟨i.val, Nat.lt_succ_of_le hn⟩ : Fin (T + 1)) = i := Fin.ext rfl
        rw [hi_eq]
      | succ k hik ih =>
        have hkT : k < T := by omega
        have hik_fin : i ≤ ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkT)⟩ := hik
        have hkm : MeasurableSet[F_nat T ⟨k, by omega⟩] s :=
          (F_nat T).mono hik_fin s hs
        rw [setIntegral_succ_eq_of_martingaleCond hmc ⟨k, by omega⟩ hkT hkm]
        exact ih (Nat.le_of_lt hkT)
    intro s hs
    have hj_eq : (⟨j.val, by omega⟩ : Fin (T + 1)) = j := Fin.ext rfl
    rw [← hj_eq]
    exact hnat j.val (Nat.lt_succ_iff.mp j.isLt) hij s hs
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((F_nat T).le i)
    (integrable_continuous_path P (continuous_X T j))
    (fun s _ _ => (integrable_continuous_path P (continuous_X T i)).integrableOn)
    (fun s hs _ => (hset_eq s hs).symm)
    (stronglyAdapted_X T i).aestronglyMeasurable).symm

lemma admissible_iff {T : ℕ} (P : ProbabilityMeasure (Path T)) :
    admissible P ↔
      1 ≤ ((P : Measure (Path T)) (bdrySet T)).toReal ∧ martingaleCond P := by
  constructor
  · rintro ⟨hbdry, hmart⟩
    exact ⟨(ae_bdry_iff P).mp hbdry, martingaleCond_of_exists_martingale hmart⟩
  · rintro ⟨hbdry, hmc⟩
    exact ⟨(ae_bdry_iff P).mpr hbdry, exists_martingale_of_martingaleCond hmc⟩

lemma isClosed_admissible (T : ℕ) :
    IsClosed {P : ProbabilityMeasure (Path T) | admissible P} := by
  have heq : {P : ProbabilityMeasure (Path T) | admissible P} =
      ((fun P : ProbabilityMeasure (Path T) =>
        ((P : Measure (Path T)) (bdrySet T)).toReal) ⁻¹' Set.Ici 1) ∩
        {P : ProbabilityMeasure (Path T) | martingaleCond P} := by
    ext P
    simp only [Set.mem_ofPred_eq, admissible_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
  rw [heq]
  exact ((upperSemicontinuous_measure_closed (isClosed_bdrySet T)).isClosed_preimage 1).inter
    (isClosed_martingaleCond T)

def witnessPath0 (T : ℕ) : Path T := fun k =>
  if k = Fin.last T then ⟨0, by norm_num⟩ else ⟨1 / 2, by norm_num⟩

def witnessPath1 (T : ℕ) : Path T := fun k =>
  if k = Fin.last T then ⟨1, by norm_num⟩ else ⟨1 / 2, by norm_num⟩

def witnessProb (T : ℕ) : ProbabilityMeasure (Path T) :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac (witnessPath0 T) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (witnessPath1 T), by
    refine ⟨?_⟩
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, one_div]
    rw [show (2⁻¹ : ℝ≥0∞) = 1 / 2 from (one_div 2).symm]
    exact ENNReal.add_halves 1⟩

lemma admissible_witnessProb (T : ℕ) (hT : 1 ≤ T) : admissible (witnessProb T) := by
  rw [admissible_iff]
  have h0_mem : witnessPath0 T ∈ bdrySet T := by
    have h0_ne : (0 : Fin (T + 1)) ≠ Fin.last T := by
      intro h
      have := congr_arg Fin.val h
      simp only [Fin.val_zero, Fin.val_last] at this
      omega
    simp [bdrySet, witnessPath0, h0_ne]
  have h1_mem : witnessPath1 T ∈ bdrySet T := by
    have h0_ne : (0 : Fin (T + 1)) ≠ Fin.last T := by
      intro h
      have := congr_arg Fin.val h
      simp only [Fin.val_zero, Fin.val_last] at this
      omega
    simp [bdrySet, witnessPath1, h0_ne]
  have hbdry : 1 ≤ ((witnessProb T : Measure (Path T)) (bdrySet T)).toReal := by
    have hm : ((witnessProb T : Measure (Path T)) (bdrySet T)) = 1 := by
      change ((1 / 2 : ℝ≥0∞) • Measure.dirac (witnessPath0 T) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (witnessPath1 T)) (bdrySet T) = 1
      simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (isClosed_bdrySet T).measurableSet, Set.indicator_of_mem h0_mem,
        Set.indicator_of_mem h1_mem, Pi.one_apply, mul_one, one_div]
      rw [show (2⁻¹ : ℝ≥0∞) = 1 / 2 from (one_div 2).symm]
      exact ENNReal.add_halves 1
    rw [hm, ENNReal.toReal_one]
  refine ⟨hbdry, fun i hi φ => ?_⟩
  let j : Fin (T + 1) := ⟨i.val + 1, by omega⟩
  have hproj_eq : proj T i (witnessPath0 T) = proj T i (witnessPath1 T) := by
    ext m
    have hm_ne : (⟨m.val, by omega⟩ : Fin (T + 1)) ≠ Fin.last T := by
      intro h
      have := congr_arg Fin.val h
      simp only [Fin.val_last] at this
      omega
    simp [proj, witnessPath0, witnessPath1, hm_ne]
  have hi_ne : i ≠ Fin.last T := by
    intro h
    have := congr_arg Fin.val h
    simp only [Fin.val_last] at this
    omega
  change ∫ x, φ (proj T i x) * (X T j x - X T i x) ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (witnessPath0 T) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (witnessPath1 T)) = 0
  have hfin0 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (witnessPath0 T)) := by
    refine ⟨?_⟩
    simp only [Measure.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_lt_top.mpr (by norm_num)
  have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (witnessPath1 T)) := by
    refine ⟨?_⟩
    simp only [Measure.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_lt_top.mpr (by norm_num)
  have hint0 : Integrable (fun x => φ (proj T i x) * (X T j x - X T i x))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (witnessPath0 T)) :=
    ((φ.continuous.comp (continuous_proj T i)).mul
      ((continuous_X T j).sub (continuous_X T i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint1 : Integrable (fun x => φ (proj T i x) * (X T j x - X T i x))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (witnessPath1 T)) :=
    ((φ.continuous.comp (continuous_proj T i)).mul
      ((continuous_X T j).sub (continuous_X T i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add_measure hint0 hint1]
  rw [integral_smul_measure, integral_smul_measure]
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [hhalf, integral_dirac, integral_dirac, hproj_eq]
  by_cases hj_last : j = Fin.last T
  · simp [X, witnessPath0, witnessPath1, hj_last, hi_ne]
    ring
  · simp [X, witnessPath0, witnessPath1, hj_last, hi_ne]

end

end Mo422892Proof

theorem OMA.solution : type_of% @OMA.S_mo_422892.main := by
  intro T hT ε _ _
  let S : Set (ProbabilityMeasure (OMA.S_mo_422892.Path T)) :=
    {P | OMA.S_mo_422892.admissible P}
  have hS_ne : S.Nonempty := ⟨Mo422892Proof.witnessProb T, Mo422892Proof.admissible_witnessProb T hT⟩
  have hS_compact : IsCompact S := (Mo422892Proof.isClosed_admissible T).isCompact
  have husc : UpperSemicontinuousOn
      (fun P : ProbabilityMeasure (OMA.S_mo_422892.Path T) =>
        OMA.S_mo_422892.expectedCrossings ε P) S :=
    (Mo422892Proof.upperSemicontinuous_expectedCrossings T ε).upperSemicontinuousOn S
  obtain ⟨P, hP_mem, hP_max⟩ := husc.exists_isMaxOn hS_ne hS_compact
  exact ⟨P, hP_mem, fun Q hQ => hP_max hQ⟩
