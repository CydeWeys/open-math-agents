import Mathlib

/-!
# Frechet differentiable non-reflexive Banach spaces

Source: https://mathoverflow.net/questions/427699

The question (MathOverflow 427699) asks whether a Banach space `X` whose norm
`‖·‖` is Frechet differentiable away from `0` must be reflexive, and if not,
asks for a non-reflexive Banach space with a Frechet differentiable norm.

Conventions: `X` ranges over real Banach spaces (`NormedAddCommGroup X`,
`NormedSpace ℝ X`, `CompleteSpace X`). Frechet differentiability of the norm
means `DifferentiableAt ℝ (Norm.norm : X → ℝ) x` for all `x ≠ 0`. Reflexivity
is surjectivity of the canonical embedding `NormedSpace.inclusionInDoubleDual ℝ X`.
The conjecture stated below is false (`OMA.disproof`), as shown by equipping
`c_0` with a suitable smooth equivalent gauge norm.
-/

namespace OMA.S_mo_427699

theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      (∀ x : X, x ≠ 0 → DifferentiableAt ℝ (Norm.norm : X → ℝ) x) →
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  sorry

end OMA.S_mo_427699
