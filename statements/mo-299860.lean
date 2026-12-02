import Mathlib

namespace OMA.S_mo_299860

open scoped TensorProduct

noncomputable def symInv (k : Type*) [Field k] (n d : ℕ) :
    Subalgebra k (MvPolynomial (Fin d × Fin n) k) where
  carrier := { p | ∀ σ : Equiv.Perm (Fin d),
    MvPolynomial.rename (Equiv.prodCongr σ (Equiv.refl (Fin n))) p = p }
  mul_mem' ha hb σ := by rw [map_mul, ha σ, hb σ]
  one_mem' σ := by simp
  add_mem' ha hb σ := by rw [map_add, ha σ, hb σ]
  zero_mem' σ := by simp
  algebraMap_mem' c σ := by simp

theorem main :
    ∃ B : ℕ → ℕ → ℕ → ℕ,
      ∀ (k : Type) [Field k] (n d : ℕ) (P : Ideal (symInv k n d)) [P.IsPrime],
        let K := P.ResidueField
        let F := K ⊗[symInv k n d] MvPolynomial (Fin d × Fin n) k
        Module.length F F ≤ (B n d (ringChar k) : ℕ∞) := by
  sorry

end OMA.S_mo_299860
