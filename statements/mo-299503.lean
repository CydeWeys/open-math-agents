import Mathlib

/-!
# Normal completely positive idempotents with von Neumann algebra range

Source: https://mathoverflow.net/questions/299503

Let `H` be a complex Hilbert space and `R ⊆ B(H)` a von Neumann algebra (a unital WOT-closed
`⋆`-subalgebra of `B(H)`). Suppose `L : B(H) → B(H)` is a normal completely positive contraction
given in Kraus form `L(A) = ∑' i, S_i A S_i^*` (in the weak operator topology) which is idempotent
(`L ∘ L = L`) and has range equal to `R`.

Then `R` is atomic: every nonzero orthogonal projection `p ∈ R` dominates a minimal nonzero
orthogonal projection `e ∈ R`. (In particular, if `R` is a factor, then `R` is a type I factor.)
-/

open scoped InnerProductSpace

namespace OMA.S_mo_299503

/-- An operator `p` on a complex Hilbert space is an orthogonal projection if it is self-adjoint
and idempotent. -/
def IsProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint p ∧ p * p = p

/-- A projection `e ∈ R` is minimal in `R` if it is nonzero and dominates no projections in `R`
other than `0` and `e`. -/
def IsMinimalProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : StarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H) : Prop :=
  e ∈ R ∧ IsProj e ∧ e ≠ 0 ∧ ∀ q ∈ R, IsProj q → q * e = q → q = 0 ∨ q = e

theorem main :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (R : StarSubalgebra ℂ (H →L[ℂ] H))
      (L : (H →L[ℂ] H) → (H →L[ℂ] H))
      (S : ℕ → (H →L[ℂ] H)),
      IsClosed (ContinuousLinearMapWOT.ofCLM '' (R : Set (H →L[ℂ] H))) →
      (∀ (A : H →L[ℂ] H) (x y : H),
        HasSum (fun i => ⟪(S i * A * star (S i)) x, y⟫_ℂ) ⟪L A x, y⟫_ℂ) →
      (∀ A : H →L[ℂ] H, ‖L A‖ ≤ ‖A‖) →
      (∀ A : H →L[ℂ] H, L (L A) = L A) →
      Set.range L = (R : Set (H →L[ℂ] H)) →
      ∀ p ∈ R, IsProj p → p ≠ 0 → ∃ e, IsMinimalProj R e ∧ e * p = e := by
  sorry

end OMA.S_mo_299503
