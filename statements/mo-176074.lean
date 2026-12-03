import Mathlib

namespace OMA.S_mo_176074

/-- The holomorphically convex hull of `K` inside `U ⊆ ℂⁿ`: points `p ∈ U` where every
holomorphic function on `U` is bounded in norm by any bound valid on `K`. -/
def holomorphicHull {n : ℕ} (U K : Set (Fin n → ℂ)) : Set (Fin n → ℂ) :=
  {p ∈ U | ∀ g : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ g U →
    ∀ M : ℝ, (∀ q ∈ K, ‖g q‖ ≤ M) → ‖g p‖ ≤ M}

/-- An open subset `U ⊆ ℂⁿ` is Stein if it is open and holomorphically convex. -/
def IsOpenStein {n : ℕ} (U : Set (Fin n → ℂ)) : Prop :=
  IsOpen U ∧ ∀ K : Set (Fin n → ℂ), K ⊆ U → IsCompact K → IsCompact (holomorphicHull U K)

/-- A function `g` on `U ⊆ ℂⁿ` belongs to `R(U)` if it is holomorphic on `U` and agrees
away from the zero locus of `Q` with a rational function `P / Q` (`Q ≠ 0`). -/
def IsRationalHolomorphic {n : ℕ} (U : Set (Fin n → ℂ)) (g : (Fin n → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ g U ∧
  ∃ P Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧
    ∀ p ∈ U, MvPolynomial.eval p Q ≠ 0 →
      g p = MvPolynomial.eval p P / MvPolynomial.eval p Q

/-- Question (MathOverflow 176074): for every `n > 0` and nonempty open Stein domain
`U ⊆ ℂⁿ`, is `R(U)` dense in `H(U)` with respect to uniform convergence on compacts? -/
theorem main : ∀ (n : ℕ) (U : Set (Fin n → ℂ)),
    0 < n → U.Nonempty → IsOpenStein U →
    ∀ (f : (Fin n → ℂ) → ℂ), DifferentiableOn ℂ f U →
    ∀ (K : Set (Fin n → ℂ)), K ⊆ U → IsCompact K →
    ∀ (ε : ℝ), 0 < ε →
    ∃ g : (Fin n → ℂ) → ℂ, IsRationalHolomorphic U g ∧ ∀ p ∈ K, ‖f p - g p‖ < ε := by
  sorry

end OMA.S_mo_176074
