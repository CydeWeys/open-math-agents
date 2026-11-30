import Mathlib

/-!
Any bounded-above discrete subharmonic function on the integer lattice is constant.
-/

namespace OMA.S_mo_353411

theorem main :
    ∀ f : ℤ × ℤ → ℝ,
      BddAbove (Set.range f) →
      (∀ m n : ℤ,
        (f (m + 1, n) + f (m - 1, n) + f (m, n + 1) + f (m, n - 1)) / 4 - f (m, n) ≥ 0) →
      ∀ p q : ℤ × ℤ, f p = f q := by
  sorry

end OMA.S_mo_353411
