import Mathlib

/-!
# Restricted universal central extensions and lifting of restricted derivations

Source: https://mathoverflow.net/questions/283340

Let `L` be a restricted Lie algebra over a field `k` of prime characteristic `p`,
and let `π : Lhat → L` be a universal restricted central extension of `L`.
A derivation `D : LieDerivation k L L` is called restricted if
`D (a^[p]) = (ad a)^(p - 1) (D a)` for all `a ∈ L`.

We formalize Jacobson's axioms for restricted Lie algebras over a field of prime
characteristic `p`, restricted Lie algebra homomorphisms, universal restricted
central extensions, and prove that every restricted derivation `D` of `L` lifts
uniquely to a restricted derivation `Dhat` of `Lhat` satisfying `π (Dhat a) = D (π a)`.
-/

namespace OMA.S_mo_283340

/-- Recursive coefficient of `t^r` in `(ad (t • x + y))^n (x)` in any Lie ring,
used to state Jacobson's sum formula without polynomial tensor products. -/
def adPoly {M : Type*} [LieRing M] (x y : M) : ℕ → ℕ → M
  | 0, 0 => x
  | 0, _ + 1 => 0
  | n + 1, 0 => ⁅y, adPoly x y n 0⁆
  | n + 1, r + 1 => ⁅x, adPoly x y n r⁆ + ⁅y, adPoly x y n (r + 1)⁆

/-- A restricted Lie algebra structure (Jacobson's three axioms) on a Lie algebra `M`
over a field `k` of prime characteristic `p`. -/
structure RestrictedLieStructure (k : Type) (p : ℕ) [Field k] [CharP k p] [Fact p.Prime]
    (M : Type) [LieRing M] [LieAlgebra k M] where
  pmap : M → M
  pmap_smul : ∀ (c : k) (x : M), pmap (c • x) = c ^ p • pmap x
  ad_pmap : ∀ (x y : M), ⁅pmap x, y⁆ = (LieAlgebra.ad k M x ^ p) y
  pmap_add : ∀ (x y : M), pmap (x + y) =
    pmap x + pmap y + ∑ i ∈ Finset.Ico 1 p, (i : k)⁻¹ • adPoly x y (p - 1) (i - 1)

/-- A homomorphism of restricted Lie algebras over `k`: a Lie algebra homomorphism
preserving the `p`-map. -/
structure RestrictedLieHom {k : Type} {p : ℕ} [Field k] [CharP k p] [Fact p.Prime]
    {M₁ M₂ : Type} [LieRing M₁] [LieAlgebra k M₁] [LieRing M₂] [LieAlgebra k M₂]
    (R₁ : RestrictedLieStructure k p M₁) (R₂ : RestrictedLieStructure k p M₂) where
  toLieHom : M₁ →ₗ⁅k⁆ M₂
  map_pmap : ∀ x : M₁, toLieHom (R₁.pmap x) = R₂.pmap (toLieHom x)

/-- Composition of restricted Lie algebra homomorphisms. -/
def RestrictedLieHom.comp {k : Type} {p : ℕ} [Field k] [CharP k p] [Fact p.Prime]
    {M₁ M₂ M₃ : Type}
    [LieRing M₁] [LieAlgebra k M₁] [LieRing M₂] [LieAlgebra k M₂]
    [LieRing M₃] [LieAlgebra k M₃]
    {R₁ : RestrictedLieStructure k p M₁} {R₂ : RestrictedLieStructure k p M₂}
    {R₃ : RestrictedLieStructure k p M₃}
    (g : RestrictedLieHom R₂ R₃) (f : RestrictedLieHom R₁ R₂) : RestrictedLieHom R₁ R₃ where
  toLieHom := g.toLieHom.comp f.toLieHom
  map_pmap x := by
    change g.toLieHom (f.toLieHom (R₁.pmap x)) = R₃.pmap (g.toLieHom (f.toLieHom x))
    rw [f.map_pmap, g.map_pmap]

/-- A restricted Lie algebra homomorphism `π : E → L` is a restricted central extension
if it is surjective and its kernel lies in the center of `E`. -/
def IsRestrictedCentralExtension {k : Type} {p : ℕ} [Field k] [CharP k p] [Fact p.Prime]
    {E L : Type} [LieRing E] [LieAlgebra k E] [LieRing L] [LieAlgebra k L]
    {RE : RestrictedLieStructure k p E} {RL : RestrictedLieStructure k p L}
    (π : RestrictedLieHom RE RL) : Prop :=
  Function.Surjective π.toLieHom ∧ ∀ z e : E, π.toLieHom z = 0 → ⁅z, e⁆ = 0

/-- `π : Lhat → L` is a universal restricted central extension if it is a restricted
central extension and for every restricted central extension `φ : E → L`, there is a
unique restricted Lie homomorphism `ψ : Lhat → E` with `φ.comp ψ = π`. -/
def IsUniversalRestrictedCentralExtension {k : Type} {p : ℕ} [Field k] [CharP k p] [Fact p.Prime]
    {Lhat L : Type} [LieRing Lhat] [LieAlgebra k Lhat] [LieRing L] [LieAlgebra k L]
    {RLhat : RestrictedLieStructure k p Lhat} {RL : RestrictedLieStructure k p L}
    (π : RestrictedLieHom RLhat RL) : Prop :=
  IsRestrictedCentralExtension π ∧
  ∀ (E : Type) [LieRing E] [LieAlgebra k E] (RE : RestrictedLieStructure k p E)
    (φ : RestrictedLieHom RE RL), IsRestrictedCentralExtension φ →
      ∃! ψ : RestrictedLieHom RLhat RE, φ.comp ψ = π

/-- A Lie derivation `D : LieDerivation k M M` is restricted if
`D (a^[p]) = (ad a)^(p - 1) (D a)` for all `a ∈ M`. -/
def IsRestrictedDerivation {k : Type} {p : ℕ} [Field k] [CharP k p] [Fact p.Prime]
    {M : Type} [LieRing M] [LieAlgebra k M]
    (RM : RestrictedLieStructure k p M) (D : LieDerivation k M M) : Prop :=
  ∀ a : M, D (RM.pmap a) = (LieAlgebra.ad k M a ^ (p - 1)) (D a)

theorem main :
    ∀ {k : Type} {p : ℕ} [Field k] [CharP k p] [Fact p.Prime]
      {Lhat L : Type} [LieRing Lhat] [LieAlgebra k Lhat] [LieRing L] [LieAlgebra k L]
      (RLhat : RestrictedLieStructure k p Lhat) (RL : RestrictedLieStructure k p L)
      (π : RestrictedLieHom RLhat RL),
      IsUniversalRestrictedCentralExtension π →
      ∀ (D : LieDerivation k L L), IsRestrictedDerivation RL D →
        ∃! Dhat : LieDerivation k Lhat Lhat,
          IsRestrictedDerivation RLhat Dhat ∧
          ∀ a : Lhat, π.toLieHom (Dhat a) = D (π.toLieHom a) := by
  sorry

end OMA.S_mo_283340
