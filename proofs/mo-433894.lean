import OMAStatements.S_mo_433894

open CategoryTheory AlgebraicGeometry
open OMA.S_mo_433894

section Helpers

private lemma primeSpectrum_field_subsingleton (K : Type*) [Field K] :
    Subsingleton (PrimeSpectrum K) := by
  refine ⟨fun p q => ?_⟩
  ext x
  have hp : p.asIdeal = ⊥ := (Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top
  have hq : q.asIdeal = ⊥ := (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
  rw [hp, hq]

private lemma spec_field_subsingleton (K : Type) [Field K] :
    Subsingleton (Spec (CommRingCat.of K)) := by
  have := primeSpectrum_field_subsingleton K
  exact ⟨fun x y => Subsingleton.elim (α := PrimeSpectrum K) x y⟩

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_433894.main := by
  let R₀ : CommRingCat.{0} := CommRingCat.of ℝ
  let C₀ : CommRingCat.{0} := CommRingCat.of ℂ
  let X : Scheme.{0} := Spec C₀
  let Y : Scheme.{0} := Spec R₀
  let incl : R₀ ⟶ C₀ := CommRingCat.ofHom Complex.ofRealHom
  let f : X ⟶ Y := Spec.map incl
  let x₀ : X := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
  let y₀ : Y := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℝ)
  have : Subsingleton Y := spec_field_subsingleton ℝ
  refine ⟨X, Y, f, ?_, ?_⟩
  · refine ⟨fun {Z} h₁ h₂ hcomp => ?_⟩
    have hy₀ : f.base x₀ = y₀ := Subsingleton.elim _ _
    have hz₀ : h₁.base y₀ = h₂.base y₀ := by
      calc h₁.base y₀ = h₁.base (f.base x₀) := by rw [hy₀]
        _ = (f ≫ h₁).base x₀ := rfl
        _ = (f ≫ h₂).base x₀ := by rw [hcomp]
        _ = h₂.base (f.base x₀) := rfl
        _ = h₂.base y₀ := by rw [hy₀]
    obtain ⟨R, i, hi_open, hi_mem, -⟩ :=
      Scheme.exists_affine_mem_range_and_range_subset (X := Z) (U := ⊤) (x := h₁.base y₀)
        trivial
    have hr₁ : Set.range h₁ ⊆ Set.range i := by
      rintro z ⟨y, rfl⟩
      rwa [Subsingleton.elim y y₀]
    have hr₂ : Set.range h₂ ⊆ Set.range i := by
      rintro z ⟨y, rfl⟩
      rw [Subsingleton.elim y y₀, ← hz₀]
      exact hi_mem
    let h₁' : Y ⟶ Spec R := IsOpenImmersion.lift i h₁ hr₁
    let h₂' : Y ⟶ Spec R := IsOpenImmersion.lift i h₂ hr₂
    have hcomp' : f ≫ h₁' = f ≫ h₂' := by
      rw [← cancel_mono i]
      simp only [Category.assoc, IsOpenImmersion.lift_fac, h₁', h₂']
      exact hcomp
    have hpre : Spec.preimage h₁' = Spec.preimage h₂' := by
      have hpre_comp := congrArg Spec.preimage hcomp'
      rw [Spec.preimage_comp, Spec.preimage_comp] at hpre_comp
      have hpf : Spec.preimage f = incl := Spec.preimage_map incl
      rw [hpf] at hpre_comp
      ext r
      have hring := congrArg (fun φ : R ⟶ C₀ => φ.hom r) hpre_comp
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        incl, CommRingCat.hom_ofHom] at hring
      exact RingHom.injective Complex.ofRealHom hring
    have heq' : h₁' = h₂' := by
      rw [← Spec.map_preimage h₁', ← Spec.map_preimage h₂', hpre]
    calc h₁ = h₁' ≫ i := (IsOpenImmersion.lift_fac i h₁ hr₁).symm
      _ = h₂' ≫ i := by rw [heq']
      _ = h₂ := IsOpenImmersion.lift_fac i h₂ hr₂
  · intro H
    obtain ⟨U, j, u, s, -, hj_open, hj_u, hs_eq⟩ := H Y inferInstance (𝟙 Y) y₀
    have hj_surj : Function.Surjective j.base := fun y => ⟨u, by
      rw [Subsingleton.elim y y₀]
      exact hj_u⟩
    have : Epi j.base := (TopCat.epi_iff_surjective j.base).mpr hj_surj
    have : IsIso j := IsOpenImmersion.isIso j
    let sec : Y ⟶ X := inv j ≫ s
    let φ : C₀ ⟶ R₀ := Spec.preimage sec
    have hI2 : (φ.hom Complex.I) ^ 2 = -1 := by
      calc (φ.hom Complex.I) ^ 2 = φ.hom (Complex.I ^ 2) := (map_pow φ.hom Complex.I 2).symm
        _ = φ.hom (-1) := by rw [Complex.I_sq]
        _ = -1 := by simp
    have hnonneg : (0 : ℝ) ≤ (φ.hom Complex.I) ^ 2 := sq_nonneg _
    linarith
