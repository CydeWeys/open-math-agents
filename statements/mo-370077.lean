import Mathlib

/-!
# Fibration on the category of Lie pseudoalgebras implementing comorphisms

Source: https://mathoverflow.net/questions/370077

A Lie pseudoalgebra (Lie-Rinehart algebra) over a commutative ring `k` consists of a commutative
`k`-algebra `A` together with a `k`-Lie algebra `g` carrying an `A`-module structure compatible
with the `k`-action and an anchor map `ρ : g → Der_k(A, A)` which is both a `k`-Lie algebra
homomorphism and an `A`-module homomorphism satisfying the Leibniz rule
`[ξ₁, a • ξ₂] = a • [ξ₁, ξ₂] + ρ(ξ₁)(a) • ξ₂`.

A morphism `(A, g) → (B, h)` consists of a `k`-algebra homomorphism `φ : A → B` and a `k`-Lie
algebra homomorphism `Φ : g → h` that is semilinear along `φ` and intertwines the anchor maps:
`φ(ρ_A(ξ)(a)) = ρ_B(Φ(ξ))(φ(a))`.

Working over the ground field `ℝ` (as in the motivating Lie algebroid setting), we formalize
Question 1 of the post: whether the forgetful functor `LiePs → Alg` sending `(A, g)` to `A` is a
Grothendieck fibration (`Functor.IsFibered`) or opfibration (`Functor.IsFibered p.op`). Question 2
is conditional on an affirmative answer to Question 1.
-/

namespace OMA.S_mo_370077

open CategoryTheory

/-- A Lie pseudoalgebra (Lie-Rinehart algebra) over a commutative ring `k`. -/
structure LiePseudoalgebra (k : Type) [CommRing k] where
  /-- The underlying commutative `k`-algebra. -/
  alg : CommAlgCat.{0} k
  /-- The underlying Lie algebra and `alg`-module. -/
  lie : Type
  [lieRing : LieRing lie]
  [lieAlg : LieAlgebra k lie]
  [modAlg : Module alg lie]
  [scalarTower : IsScalarTower k alg lie]
  /-- The anchor map `ρ : lie → Der_k(alg, alg)`, a `k`-Lie algebra homomorphism. -/
  anchor : lie →ₗ⁅k⁆ Derivation k alg alg
  /-- The anchor map is `alg`-linear. -/
  anchor_smul : ∀ (a : alg) (ξ : lie), anchor (a • ξ) = a • anchor ξ
  /-- The Leibniz rule relating the Lie bracket, the `alg`-action, and the anchor. -/
  leibniz : ∀ (ξ₁ ξ₂ : lie) (a : alg),
    ⁅ξ₁, a • ξ₂⁆ = a • ⁅ξ₁, ξ₂⁆ + (anchor ξ₁ a) • ξ₂

instance {k : Type} [CommRing k] (X : LiePseudoalgebra k) : LieRing X.lie := X.lieRing
instance {k : Type} [CommRing k] (X : LiePseudoalgebra k) : LieAlgebra k X.lie := X.lieAlg
instance {k : Type} [CommRing k] (X : LiePseudoalgebra k) : Module X.alg X.lie := X.modAlg
instance {k : Type} [CommRing k] (X : LiePseudoalgebra k) : IsScalarTower k X.alg X.lie :=
  X.scalarTower

namespace LiePseudoalgebra

variable {k : Type} [CommRing k]

/-- A morphism of Lie pseudoalgebras over `k`. -/
structure Hom (X Y : LiePseudoalgebra k) where
  /-- The underlying morphism of commutative `k`-algebras. -/
  algHom : X.alg ⟶ Y.alg
  /-- The underlying `k`-Lie algebra homomorphism. -/
  lieHom : X.lie →ₗ⁅k⁆ Y.lie
  /-- Module linearity of `lieHom` along `algHom`. -/
  map_smul_alg : ∀ (a : X.alg) (ξ : X.lie),
    lieHom (a • ξ) = (algHom.hom a) • lieHom ξ
  /-- Compatibility with the anchor maps. -/
  anchor_compat : ∀ (ξ : X.lie) (a : X.alg),
    algHom.hom (X.anchor ξ a) = Y.anchor (lieHom ξ) (algHom.hom a)

/-- The identity morphism of a Lie pseudoalgebra. -/
def Hom.id (X : LiePseudoalgebra k) : Hom X X where
  algHom := 𝟙 X.alg
  lieHom := LieHom.id
  map_smul_alg _ _ := by simp
  anchor_compat _ _ := by simp

/-- Composition of morphisms of Lie pseudoalgebras. -/
def Hom.comp {X Y Z : LiePseudoalgebra k} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  algHom := f.algHom ≫ g.algHom
  lieHom := g.lieHom.comp f.lieHom
  map_smul_alg a ξ := by
    change g.lieHom (f.lieHom (a • ξ)) = g.algHom.hom (f.algHom.hom a) • g.lieHom (f.lieHom ξ)
    rw [f.map_smul_alg, g.map_smul_alg]
  anchor_compat ξ a := by
    change g.algHom.hom (f.algHom.hom (X.anchor ξ a)) =
      Z.anchor (g.lieHom (f.lieHom ξ)) (g.algHom.hom (f.algHom.hom a))
    rw [f.anchor_compat, g.anchor_compat]

instance : Category.{0} (LiePseudoalgebra k) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := by cases f; simp [Hom.id, Hom.comp]
  comp_id f := by cases f; simp [Hom.id, Hom.comp]
  assoc f g h := by cases f; cases g; cases h; exact Eq.refl _

/-- The forgetful functor sending a Lie pseudoalgebra `(A, g)` to its base algebra `A`. -/
def forget (k : Type) [CommRing k] : LiePseudoalgebra k ⥤ CommAlgCat.{0} k where
  obj X := X.alg
  map f := f.algHom
  map_id _ := by simp [CategoryStruct.id, Hom.id]
  map_comp _ _ := by simp [CategoryStruct.comp, Hom.comp]

end LiePseudoalgebra

/-- Question 1 of MathOverflow 370077: is the forgetful functor from Lie pseudoalgebras over `ℝ`
to commutative `ℝ`-algebras a Grothendieck fibration or opfibration? -/
theorem main :
    (LiePseudoalgebra.forget ℝ).IsFibered ∨ (LiePseudoalgebra.forget ℝ).op.IsFibered := by
  sorry

end OMA.S_mo_370077
