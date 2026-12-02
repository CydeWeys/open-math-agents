import Mathlib

/-!
# MathOverflow Question 182841: Capacity approximations by sets with regular boundary

Let $f : \mathbb{R}^2 \to \mathbb{R}_{\ge 0}$ be a continuous, compactly
supported function, and let $S := f^{-1}([a, \infty))$ for some $a > 0$.
The question asks what conditions on $f$ ensure the existence of a sequence
of capacitable sets $S_n \subset S$ with regular (say Lipschitz) boundary such
that $\lim_{n \to \infty} C(S_n) = C(S)$, where $C$ denotes logarithmic
capacity; in particular, whether continuity is a sufficient condition.

We formalize the question of whether continuity is a sufficient condition
(for nonempty $S$).

Not stated here: whether higher regularity (such as $C^\infty$) suffices, or
characterizing exact sufficient conditions on $f$.
-/

namespace OMA.S_mo_182841

open MeasureTheory ENNReal Classical

/-- Positive part of the logarithmic energy `∫∫ (-log ‖z - w‖)⁺ dμ(z) dμ(w)`,
taking value `⊤` on the diagonal `z = w`. -/
noncomputable def logEnergyPos (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ p : ℂ × ℂ,
    (if p.1 = p.2 then ⊤ else ENNReal.ofReal (-Real.log ‖p.1 - p.2‖))
    ∂(μ.prod μ)

/-- Negative part of the logarithmic energy `∫∫ (log ‖z - w‖)⁺ dμ(z) dμ(w)`. -/
noncomputable def logEnergyNeg (μ : Measure ℂ) : ℝ :=
  ∫ p : ℂ × ℂ, max 0 (Real.log ‖p.1 - p.2‖) ∂(μ.prod μ)

/-- Signed logarithmic energy of a Borel measure on `ℂ`. -/
noncomputable def logEnergy (μ : Measure ℂ) : EReal :=
  (logEnergyPos μ : EReal) - (logEnergyNeg μ : EReal)

/-- Inner logarithmic capacity of a compact set `K ⊆ ℂ` (equal to `0` if `K = ∅`
or every Borel probability measure supported on `K` has infinite energy). -/
noncomputable def compactLogCap (K : Set ℂ) : ℝ :=
  if ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ logEnergyPos μ < ⊤
  then Real.exp (-(sInf {I : EReal | ∃ μ : Measure ℂ,
    IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ logEnergyPos μ < ⊤ ∧
    I = logEnergy μ}).toReal)
  else 0

/-- Inner logarithmic capacity of a set `E ⊆ ℂ`. -/
noncomputable def logCap (E : Set ℂ) : ℝ :=
  sSup {c : ℝ | ∃ K : Set ℂ, K ⊆ E ∧ IsCompact K ∧ c = compactLogCap K}

/-- A set `E ⊆ ℂ` has Lipschitz boundary if near every boundary point
`p ∈ frontier E` it is locally, up to an orientation/isometry, the epigraph of
a Lipschitz function `ℝ → ℝ`. -/
def HasLipschitzBoundary (E : Set ℂ) : Prop :=
  ∀ p ∈ frontier E, ∃ (r : ℝ) (_ : 0 < r) (T : ℂ ≃ₗᵢ[ℝ] ℂ)
    (L : NNReal) (φ : ℝ → ℝ), LipschitzWith L φ ∧
      ((∀ q ∈ Metric.ball p r, q ∈ E ↔ φ (T (q - p)).re < (T (q - p)).im) ∨
       (∀ q ∈ Metric.ball p r, q ∈ E ↔ φ (T (q - p)).re ≤ (T (q - p)).im))

/--
Claim (sufficiency of continuity in MathOverflow 182841): for every continuous,
compactly supported nonnegative function `f : ℂ → ℝ` and every `a > 0` with
`S = f⁻¹([a, ∞))` nonempty, there exists a sequence of measurable subsets
`S_n ⊆ S` with Lipschitz boundary whose logarithmic capacities converge to
`logCap S`.
-/
theorem main :
    ∀ (f : ℂ → ℝ), Continuous f → HasCompactSupport f → (∀ z, 0 ≤ f z) →
      ∀ a : ℝ, 0 < a → (f ⁻¹' Set.Ici a).Nonempty →
        ∃ S_n : ℕ → Set ℂ,
          (∀ n, S_n n ⊆ f ⁻¹' Set.Ici a ∧ MeasurableSet (S_n n) ∧
            HasLipschitzBoundary (S_n n)) ∧
          Filter.Tendsto (fun n => logCap (S_n n)) Filter.atTop
            (nhds (logCap (f ⁻¹' Set.Ici a))) := by
  sorry

end OMA.S_mo_182841
