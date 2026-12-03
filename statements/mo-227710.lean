import Mathlib

/-!
# MathOverflow #227710: Generator of a `(⊕_{n=0}^∞ ℤ/2ℤ)`-action

Let `G = ⊕_{n=0}^∞ ℤ/2ℤ` act measurably and measure-preservingly by automorphisms on a standard
Borel probability space `(X, μ)`. If the action is ergodic, then there exists a countable
measurable generating partition `P : X → ℕ`, meaning that the orbit coding map
`φ : X → (G → ℕ)`, `x ↦ (g ↦ P (T g x))`, admits a full-measure set `S` with a measurable
left-inverse `ψ` (making `φ` a mod-0 isomorphism of Lebesgue spaces) and generates the full
`σ`-algebra on `X` up to `μ`-null sets.
-/

namespace OMA.S_mo_227710

/-- The countable discrete group `⊕_{n=0}^∞ ℤ/2ℤ`. -/
abbrev Z2Sum : Type := ℕ →₀ ZMod 2

/-- Every ergodic measure-preserving action of `⊕_{n=0}^∞ ℤ/2ℤ` on a standard Borel probability
space has a countable generating partition. -/
theorem main :
    ∀ (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
      (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
      (T : Z2Sum → X → X),
      (∀ x, T 0 x = x) →
      (∀ g h x, T (g + h) x = T g (T h x)) →
      (∀ g, MeasureTheory.MeasurePreserving (T g) μ μ) →
      (∀ B : Set X, MeasurableSet B →
        (∀ g : Z2Sum, μ (symmDiff (T g ⁻¹' B) B) = 0) → μ B = 0 ∨ μ B = 1) →
      ∃ (P : X → ℕ), Measurable P ∧
        let φ : X → (Z2Sum → ℕ) := fun x g => P (T g x)
        (∃ (S : Set X) (ψ : (Z2Sum → ℕ) → X),
          MeasurableSet S ∧ μ Sᶜ = 0 ∧ Measurable ψ ∧ (∀ x ∈ S, ψ (φ x) = x)) ∧
        (∀ B : Set X, MeasurableSet B →
          ∃ F : Set (Z2Sum → ℕ), MeasurableSet F ∧ μ (symmDiff B (φ ⁻¹' F)) = 0) := by
  sorry

end OMA.S_mo_227710
