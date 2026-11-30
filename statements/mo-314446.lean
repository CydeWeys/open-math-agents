import Mathlib

/-!
Formalization of MathOverflow question 314446:
For any inclusion i : Z/3Z ->* S_3, the induced homomorphism on group cohomology
H^{4k}(S_3, Z) -> H^{4k}(Z/3Z, Z) is nontrivial for every k > 0.
-/

namespace OMA.S_mo_314446

open CategoryTheory

theorem main :
    ∀ (i : Multiplicative (ZMod 3) →* Equiv.Perm (Fin 3)),
      Function.Injective i →
        ∀ (k : ℕ), 0 < k →
          groupCohomology.map
            (A := Rep.trivial ℤ (Equiv.Perm (Fin 3)) ℤ)
            (B := Rep.trivial ℤ (Multiplicative (ZMod 3)) ℤ)
            i (𝟙 _) (4 * k) ≠ 0 := by
  sorry

end OMA.S_mo_314446
