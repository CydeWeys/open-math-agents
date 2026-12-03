import Mathlib

/-!
# Preservation of regularity under localization at a right calculus of fractions

Source: https://mathoverflow.net/questions/143277

Starting with a regular category `C` and a morphism property `W` admitting a right calculus
of fractions, is the localized category `C[W⁻¹]` necessarily regular?
-/

namespace OMA.S_mo_143277

open CategoryTheory CategoryTheory.Limits

universe v u

/-- A category is regular if it has finite limits, coequalizers of all kernel pairs, and
regular epimorphisms are stable under pullback. -/
structure IsRegularCategory (C : Type u) [Category.{v} C] : Prop where
  hasFiniteLimits : HasFiniteLimits C
  hasCoequalizer_kernelPair :
    ∀ {X Y : C} (f : X ⟶ Y),
      letI := hasFiniteLimits
      HasCoequalizer (pullback.fst f f) (pullback.snd f f)
  regularEpi_pullback_stable :
    ∀ {X Y Y' : C} (f : X ⟶ Y) (g : Y' ⟶ Y),
      IsRegularEpi f →
      letI := hasFiniteLimits
      IsRegularEpi (pullback.fst g f)

/-- If `C` is a regular category and `W` has a right calculus of fractions, then any
localization `D` of `C` at `W` is regular. -/
theorem main :
    ∀ (C : Type 1) [Category.{0, 1} C] (D : Type 1) [Category.{1, 1} D]
      (W : MorphismProperty C) (L : C ⥤ D),
      IsRegularCategory C → W.HasRightCalculusOfFractions → L.IsLocalization W →
        IsRegularCategory D := by
  sorry

end OMA.S_mo_143277
