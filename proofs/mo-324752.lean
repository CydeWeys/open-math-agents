import OMAStatements.S_mo_324752
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.Rat.Init
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse

open CategoryTheory CategoryTheory.Abelian

private lemma disproof_at.{u}
    (h : ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] (p : ℕ),
      projectiveDimension (ModuleCat.of R M) = (p : WithBot ℕ∞) →
        associatedPrimes R M ⊆
          associatedPrimes R (Ext (ModuleCat.of R M) (ModuleCat.of R R) p)) : False := by
  let k := ULift.{u} ℚ
  let R := PowerSeries k
  let X : R := PowerSeries.X
  let I : Ideal R := Ideal.span {X}
  let Q := R ⧸ I
  let M := R × Q
  have hX_ne : X ≠ 0 := PowerSeries.X_prime.ne_zero
  have h1_not_mem : (1 : R) ∉ I := by
    intro h1
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, PowerSeries.constantCoeff_one] at h1
    exact one_ne_zero h1
  have h_proj_R : Projective (ModuleCat.of R R) := inferInstance
  have h_lt1_R : HasProjectiveDimensionLT (ModuleCat.of R R) 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp h_proj_R
  have h_lt2_R : HasProjectiveDimensionLT (ModuleCat.of R R) 2 :=
    (projectiveDimension_le_iff (ModuleCat.of R R) 1).mp
      (le_trans ((projectiveDimension_le_iff (ModuleCat.of R R) 0).mpr h_lt1_R) (by norm_num))
  let mulX : R →ₗ[R] R := X • LinearMap.id
  have hmulX_inj : Function.Injective mulX := by
    intro a b hab
    exact mul_left_cancel₀ hX_ne hab
  let S_Q : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.moduleCatMk mulX I.mkQ (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, mulX, LinearMap.smul_apply,
        LinearMap.id_apply, smul_eq_mul, Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right x I (Ideal.subset_span (Set.mem_singleton X)))
  have hS_Q_exact : S_Q.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    change ∀ (r : R), I.mkQ r = 0 → ∃ (q : R), mulX q = r
    intro r hr
    rw [Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hr
    rcases hr with ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  have hS_Q_mono : Mono S_Q.f := by
    rw [ModuleCat.mono_iff_injective]
    change Function.Injective mulX
    exact hmulX_inj
  have hS_Q_epi : Epi S_Q.g := by
    rw [ModuleCat.epi_iff_surjective]
    change Function.Surjective I.mkQ
    exact Ideal.Quotient.mk_surjective
  have hS_Q : S_Q.ShortExact := ShortComplex.ShortExact.mk' hS_Q_exact hS_Q_mono hS_Q_epi
  have h_lt2_Q : HasProjectiveDimensionLT (ModuleCat.of R Q) 2 :=
    hS_Q.hasProjectiveDimensionLT_X₃ 1 h_lt1_R h_lt2_R
  let S_M : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.moduleCatMk (LinearMap.inl R R Q) (LinearMap.snd R R Q) (by
      ext <;> simp)
  have hS_M_exact : S_M.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    change ∀ (x : M), x.2 = 0 → ∃ (r : R), (r, (0 : Q)) = x
    rintro ⟨r, q⟩ hq
    dsimp at hq
    subst hq
    exact ⟨r, rfl⟩
  have hS_M_mono : Mono S_M.f := by
    rw [ModuleCat.mono_iff_injective]
    change Function.Injective (LinearMap.inl R R Q)
    exact LinearMap.inl_injective
  have hS_M_epi : Epi S_M.g := by
    rw [ModuleCat.epi_iff_surjective]
    change Function.Surjective (LinearMap.snd R R Q)
    exact Prod.snd_surjective
  have hS_M : S_M.ShortExact := ShortComplex.ShortExact.mk' hS_M_exact hS_M_mono hS_M_epi
  have h_lt2_M : HasProjectiveDimensionLT (ModuleCat.of R M) 2 :=
    hS_M.hasProjectiveDimensionLT_X₂ 2 h_lt2_R h_lt2_Q
  have h_not_lt1_M : ¬ HasProjectiveDimensionLT (ModuleCat.of R M) 1 := by
    intro hlt1
    have h_proj_M : Projective (ModuleCat.of R M) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr hlt1
    let r_QM : Retract (ModuleCat.of R Q) (ModuleCat.of R M) :=
      { i := ModuleCat.ofHom (LinearMap.inr R R Q)
        r := ModuleCat.ofHom (LinearMap.snd R R Q)
        retract := rfl }
    have h_lt1_Q : HasProjectiveDimensionLT (ModuleCat.of R Q) 1 :=
      r_QM.hasProjectiveDimensionLT 1
    have h_proj_Q : Projective (ModuleCat.of R Q) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr h_lt1_Q
    have : Projective S_Q.X₃ := h_proj_Q
    have : Epi S_Q.g := hS_Q_epi
    let s : S_Q.X₃ ⟶ S_Q.X₂ := Projective.factorThru (𝟙 S_Q.X₃) S_Q.g
    have hs : s ≫ S_Q.g = 𝟙 S_Q.X₃ := Projective.factorThru_comp _ _
    let s' : ModuleCat.of R Q ⟶ ModuleCat.of R R := s
    let q₀ : Q := I.mkQ 1
    have hXq₀ : X • q₀ = 0 := by
      change I.mkQ (X * 1) = 0
      rw [mul_one, Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton X)
    have hsXq₀ : X * s' q₀ = 0 := by
      calc X * s' q₀ = X • s' q₀ := rfl
        _ = s' (X • q₀) := (map_smul s'.hom X q₀).symm
        _ = s' 0 := by rw [hXq₀]
        _ = 0 := map_zero s'.hom
    rcases mul_eq_zero.mp hsXq₀ with hX0 | hsq0
    · exact hX_ne hX0
    · have hq0_eq : q₀ = 0 := by
        have h1 := congr_arg (fun f : S_Q.X₃ ⟶ S_Q.X₃ => f q₀) hs
        dsimp [s] at h1
        change I.mkQ (s' q₀) = q₀ at h1
        rw [hsq0, map_zero] at h1
        exact h1.symm
      dsimp [q₀] at hq0_eq
      rw [Ideal.Quotient.eq_zero_iff_mem] at hq0_eq
      exact h1_not_mem hq0_eq
  have h_pd_le : projectiveDimension (ModuleCat.of R M) ≤ (1 : WithBot ℕ∞) :=
    (projectiveDimension_le_iff (ModuleCat.of R M) 1).mpr h_lt2_M
  have h_pd_ge : (1 : WithBot ℕ∞) ≤ projectiveDimension (ModuleCat.of R M) :=
    (projectiveDimension_ge_iff (ModuleCat.of R M) 1).mpr h_not_lt1_M
  have h_pd : projectiveDimension (ModuleCat.of R M) = (1 : WithBot ℕ∞) :=
    le_antisymm h_pd_le h_pd_ge
  have h_sub := h R M 1 h_pd
  have h_bot_mem_M : (⊥ : Ideal R) ∈ associatedPrimes R M := by
    rw [AssociatedPrimes.mem_iff]
    refine ⟨Ideal.isPrime_bot, ⟨(1, 0), ?_⟩⟩
    have h_col_bot : (⊥ : Submodule R M).colon {((1 : R), (0 : Q))} = ⊥ := by
      rw [eq_bot_iff]
      intro r hr
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hr
      have hr1 : r * 1 = 0 := congrArg Prod.fst hr
      rw [mul_one] at hr1
      simp [hr1]
    rw [h_col_bot, Ideal.isPrime_bot.radical]
  have h_bot_mem_Ext : (⊥ : Ideal R) ∈ associatedPrimes R (Ext (ModuleCat.of R M) (ModuleCat.of R R) 1) :=
    h_sub h_bot_mem_M
  rw [AssociatedPrimes.mem_iff] at h_bot_mem_Ext
  rcases h_bot_mem_Ext with ⟨_, ⟨e, he⟩⟩
  have : HasProjectiveDimensionLT S_M.X₁ 1 := h_lt1_R
  have h_pre : (Ext.mk₀ S_M.f).comp e (zero_add 1) = 0 :=
    Ext.eq_zero_of_hasProjectiveDimensionLT _ 1 le_rfl
  obtain ⟨e', he'⟩ := Ext.contravariant_sequence_exact₂ hS_M (ModuleCat.of R R) e h_pre
  let g_M : ModuleCat.of R M ⟶ ModuleCat.of R Q := ModuleCat.ofHom (LinearMap.snd R R Q)
  let e'_Q : Ext (ModuleCat.of R Q) (ModuleCat.of R R) 1 := e'
  have he'' : (Ext.mk₀ g_M).comp e'_Q (zero_add 1) = e := he'
  have hXg_zero : X • g_M = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun ⟨r, q⟩ => ?_)
    change X • q = 0
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    change I.mkQ (X * a) = 0
    rw [Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right a I (Ideal.subset_span (Set.mem_singleton X))
  have hXe_zero : X • e = 0 := by
    rw [← he'', ← Ext.smul_comp, ← Ext.mk₀_smul, hXg_zero, Ext.mk₀_zero, Ext.zero_comp]
  have hX_mem_bot : X ∈ (⊥ : Ideal R) := by
    rw [he]
    exact Ideal.le_radical (by simpa [Submodule.mem_colon_singleton] using hXe_zero)
  exact hX_ne (Ideal.mem_bot.mp hX_mem_bot)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324752.main) :=
  fun h => disproof_at h
