import Mathlib

/-!
# Ergodicity of differentiated processes

Source: https://mathoverflow.net/questions/303932

Let `S` be a real Banach space and let `Φ : ℝ → ℝ → S → S` be a continuous autonomous flow
parameterized by `θ ∈ ℝ`, driving a process `X_{t, θ}(ω) = Φ t θ (X₀ ω)` on a probability space
`(Ω, ℙ)` that is continuously differentiable in `θ` for all `t ≥ 0` and all `ω ∈ Ω`, with
derivative `Y_{t, θ}(ω) = D_θ X_{t, θ}(ω) ∈ L(ℝ, S)`.

Suppose that for every `θ, θ' ∈ ℝ`, the pair flow `(Φ t θ, Φ t θ')` on `S × S` has a unique
invariant Borel probability measure `μ_{θ, θ'}` and satisfies the strong law of large numbers

  `(1 / t) * ∫ s in 0..t, F (X_{s, θ}(ω), X_{s, θ'}(ω)) → ∫ p, F p ∂μ_{θ, θ'}` as `t → ∞`

almost surely for every bounded continuous `F : C_b(S × S, ℝ)`. The question asks whether the
differentiated pair process `ψ_{t, θ} = (X_{t, θ}, Y_{t, θ})` then admits a Borel probability
measure `μ̃_θ` on `S × L(ℝ, S)` satisfying the corresponding strong law of large numbers for all
bounded continuous `G : C_b(S × L(ℝ, S), ℝ)`.
-/

namespace OMA.S_mo_303932

open MeasureTheory Filter BoundedContinuousFunction

/-- A Borel probability measure `μ` on `S × S` is invariant under the pair flow `(Φ t θ, Φ t θ')`
if pushing forward `μ` by `(x, y) ↦ (Φ t θ x, Φ t θ' y)` preserves `μ` for all `t ≥ 0`. -/
def IsInvariantPairMeasure {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (Φ : ℝ → ℝ → S → S) (θ θ' : ℝ)
    (μ : @Measure (S × S) (borel (S × S))) : Prop :=
  letI : MeasurableSpace (S × S) := borel (S × S)
  IsProbabilityMeasure μ ∧
    ∀ t : ℝ, 0 ≤ t → Measure.map (fun p : S × S => (Φ t θ p.1, Φ t θ' p.2)) μ = μ

/-- MathOverflow 303932: If every pair process `(X_{t, θ}, X_{t, θ'})` of a `C^1`-in-`θ`
autonomous flow has a unique invariant probability measure satisfying the strong law of large
numbers, must the differentiated pair process `(X_{t, θ}, ∂_θ X_{t, θ})` also satisfy a strong law
of large numbers with respect to some Borel probability measure on `S × L(ℝ, S)`? -/
theorem main :
    ∀ (S : Type) [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
      (Ω : Type) [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (Φ : ℝ → ℝ → S → S) (X₀ : Ω → S),
      (∀ θ x, Φ 0 θ x = x) →
      (∀ s t θ x, 0 ≤ s → 0 ≤ t → Φ (s + t) θ x = Φ s θ (Φ t θ x)) →
      Continuous (fun p : {t : ℝ // 0 ≤ t} × ℝ × S => Φ p.1.1 p.2.1 p.2.2) →
      (∀ t ω, 0 ≤ t → ContDiff ℝ 1 (fun θ => Φ t θ (X₀ ω))) →
      (∀ θ θ' : ℝ,
        letI : MeasurableSpace (S × S) := borel (S × S)
        ∃! μ : Measure (S × S), IsInvariantPairMeasure Φ θ θ' μ ∧
          ∀ (F : (S × S) →ᵇ ℝ),
            ∀ᵐ ω ∂ℙ, Tendsto
              (fun t : ℝ => t⁻¹ * ∫ s in (0 : ℝ)..t, F (Φ s θ (X₀ ω), Φ s θ' (X₀ ω)))
              atTop (nhds (∫ p, F p ∂μ))) →
      ∀ θ : ℝ,
        letI : MeasurableSpace (S × (ℝ →L[ℝ] S)) := borel (S × (ℝ →L[ℝ] S))
        ∃ μ' : Measure (S × (ℝ →L[ℝ] S)), IsProbabilityMeasure μ' ∧
          ∀ (G : (S × (ℝ →L[ℝ] S)) →ᵇ ℝ),
            ∀ᵐ ω ∂ℙ, Tendsto
              (fun t : ℝ => t⁻¹ * ∫ s in (0 : ℝ)..t,
                G (Φ s θ (X₀ ω), fderiv ℝ (fun η => Φ s η (X₀ ω)) θ))
              atTop (nhds (∫ p, G p ∂μ')) := by
  sorry

end OMA.S_mo_303932
