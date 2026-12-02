import Mathlib

/-!
# Nonlocal perimeter of level sets

Source: https://mathoverflow.net/questions/418768

Let `B ⊆ ℝ^N` (`N ≥ 1`) be a Euclidean ball, `s ∈ (0, 1)`, and `k < l`. For a function
`u ∈ W^{s,1}(B)` (i.e., `u` is integrable on `B` with finite Gagliardo `(s, 1)`-seminorm),
can one bound the nonlocal interaction integral between the level sets `{x ∈ B | u x < k}`
and `{y ∈ B | l < u y}`,
`∫_{x ∈ B, u x < k} ∫_{y ∈ B, l < u y} (1 / |x - y|^{N + s}) dy dx`,
from above solely in terms of the Lebesgue measures of the two level sets?
-/

namespace OMA.S_mo_418768

open MeasureTheory

/-- Membership in the fractional Sobolev space `W^{s,1}(B)` on a set `B ⊆ ℝ^N`: `u` is integrable
on `B` and has finite Gagliardo `(s, 1)`-seminorm. -/
def InWs1 {N : ℕ} (B : Set (EuclideanSpace ℝ (Fin N))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IntegrableOn u B volume ∧
    (∫⁻ x in B, ∫⁻ y in B,
      ENNReal.ofReal (|u x - u y| / (dist x y) ^ ((N : ℝ) + s))) < ⊤

theorem main :
    ∀ (N : ℕ) (_ : 1 ≤ N) (s : ℝ) (_ : 0 < s) (_ : s < 1)
      (x₀ : EuclideanSpace ℝ (Fin N)) (R : ℝ) (_ : 0 < R) (k l : ℝ) (_ : k < l),
      ∃ C : ℝ → ℝ → ℝ, ∀ u : EuclideanSpace ℝ (Fin N) → ℝ,
        InWs1 (Metric.ball x₀ R) s u →
        (∫⁻ x in {x ∈ Metric.ball x₀ R | u x < k},
          ∫⁻ y in {y ∈ Metric.ball x₀ R | l < u y},
            ENNReal.ofReal (1 / (dist x y) ^ ((N : ℝ) + s))) ≤
        ENNReal.ofReal
          (C (volume {x ∈ Metric.ball x₀ R | u x < k}).toReal
             (volume {x ∈ Metric.ball x₀ R | l < u x}).toReal) := by
  sorry

end OMA.S_mo_418768
