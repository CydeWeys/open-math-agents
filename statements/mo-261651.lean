import Mathlib

namespace OMA.S_mo_261651

open CategoryTheory Limits HomotopicalAlgebra

def IsQuillenAdjunction {A B : Type} [SmallCategory A] [SmallCategory B]
    [ModelCategory A] [ModelCategory B] (L : A ⥤ B) (R : B ⥤ A) : Prop :=
  Nonempty (L ⊣ R) ∧
  (∀ {X Y : A} (f : X ⟶ Y), Cofibration f → Cofibration (L.map f)) ∧
  (∀ {X Y : A} (f : X ⟶ Y), Cofibration f → WeakEquivalence f → WeakEquivalence (L.map f))

def IsLeftProper (A : Type) [SmallCategory A] [ModelCategory A] : Prop :=
  ∀ {a b c d : A} {f : b ⟶ a} {g : b ⟶ c} {inl : a ⟶ d} {inr : c ⟶ d},
    IsPushout f g inl inr → Cofibration g → WeakEquivalence f → WeakEquivalence inr

def IsHomotopyPushout (B : Type) [SmallCategory B] [ModelCategory B]
    {x y z : B} (f : y ⟶ x) (g : y ⟶ z) (d : B) : Prop :=
  ∃ (x' y' z' : B) (f' : y' ⟶ x') (g' : y' ⟶ z')
    (wx : x' ⟶ x) (wy : y' ⟶ y) (wz : z' ⟶ z),
    IsCofibrant y' ∧ Cofibration f' ∧ Cofibration g' ∧
    WeakEquivalence wx ∧ WeakEquivalence wy ∧ WeakEquivalence wz ∧
    f' ≫ wx = wy ≫ f ∧ g' ≫ wz = wy ≫ g ∧
    Nonempty ((weakEquivalences B).Q.obj d ≅ (weakEquivalences B).Q.obj (pushout f' g'))

theorem main :
    ∀ (A B : Type) [SmallCategory A] [SmallCategory B]
      [ModelCategory A] [ModelCategory B]
      (L : A ⥤ B) (R : B ⥤ A),
      IsQuillenAdjunction L R →
      IsLeftProper A →
      ∀ {a b c : A} (f : b ⟶ a) (g : b ⟶ c),
        Cofibration g →
        IsHomotopyPushout B (L.map f) (L.map g) (pushout (L.map f) (L.map g)) := by
  sorry

end OMA.S_mo_261651
