import Mathlib

/-!
Formalization of MathOverflow question 470412:
Existence of nowhere-vanishing holomorphic weight-k modular invariant functions
on the upper half-plane for SL(2, Z).
-/

namespace OMA.S_mo_470412

open UpperHalfPlane
open scoped Manifold MatrixGroups

theorem main :
    ∀ (k : ℤ), k ≠ 0 →
      ((∃ a : ℍ → ℂ, MDiff a ∧ (∀ z : ℍ, a z ≠ 0) ∧
        ∀ (g : SL(2, ℤ)) (z : ℍ),
          a (g • z) = ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) ^ k * a z) ↔
      (12 : ℤ) ∣ k) := by
  sorry

end OMA.S_mo_470412
