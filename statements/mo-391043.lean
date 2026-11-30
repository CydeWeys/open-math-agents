import Mathlib

/-!
Density of weak*-support points.
Source: https://mathoverflow.net/questions/391043
-/

namespace OMA.S_mo_391043

/-- Let $X$ be a real Banach space and $D \subset X^*$ be a weak*-closed,
convex set with nonempty norm interior. Then the weak*-support points of $D$
are norm-dense in the boundary $\partial D$. -/
theorem main :
    ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (D : Set (StrongDual ℝ X)),
      IsClosed (WeakDual.toStrongDual ⁻¹' D : Set (WeakDual ℝ X)) →
      Convex ℝ D →
      (interior D).Nonempty →
      ∀ f₀ ∈ frontier D, ∀ ε : ℝ, 0 < ε →
        ∃ f ∈ D, dist f f₀ < ε ∧
          ∃ x₀ : X, x₀ ≠ 0 ∧ ∀ g ∈ D, g x₀ ≤ f x₀ := by
  sorry

end OMA.S_mo_391043
