import Mathlib

/-!
# Hurewicz fibration among categories

Source: https://mathoverflow.net/questions/269749

The question asks for an example of a Hurewicz fibration in the category `CG` of compactly
generated topological spaces that is not a Hurewicz fibration in the category `Top` of all
topological spaces.

We formalize the homotopy lifting property (HLP) with respect to the unit interval `I = [0, 1]`
(note that for any compactly generated space `X`, `X × I` carries the same product topology in
`CG` and `Top` since `I` is compact Hausdorff), and assert the existence of compactly generated
Hausdorff spaces `E` and `B` and a continuous map `p : E → B` that is a Hurewicz fibration in
`CG` but not in `Top`.
-/

namespace OMA.S_mo_269749

open scoped unitInterval

/-- The homotopy lifting property (HLP) of a map `p : E → B` with respect to a test space `X`. -/
def HasHLP {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (p : E → B)
    (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (f : X → E) (H : X × I → B),
    Continuous f → Continuous H → (∀ x, H (x, 0) = p (f x)) →
    ∃ Htilde : X × I → E,
      Continuous Htilde ∧ (∀ x, Htilde (x, 0) = f x) ∧ (∀ x t, p (Htilde (x, t)) = H (x, t))

/-- `p : E → B` is a Hurewicz fibration in `Top` if it is continuous and satisfies the homotopy
lifting property with respect to all topological spaces `X : Type`. -/
def IsHurewiczFibrationTop {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) : Prop :=
  Continuous p ∧ ∀ (X : Type) [TopologicalSpace X], HasHLP p X

/-- `p : E → B` is a Hurewicz fibration in `CG` if `E` and `B` are compactly generated, `p` is
continuous, and `p` satisfies the homotopy lifting property with respect to all compactly
generated spaces `X : Type`. -/
def IsHurewiczFibrationCG {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) : Prop :=
  CompactlyGeneratedSpace E ∧ CompactlyGeneratedSpace B ∧ Continuous p ∧
    ∀ (X : Type) [TopologicalSpace X], CompactlyGeneratedSpace X → HasHLP p X

/-- There exists a Hurewicz fibration in `CG` (even between compactly generated Hausdorff spaces)
that is not a Hurewicz fibration in `Top`. -/
theorem main :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B) (p : E → B),
      T2Space E ∧ T2Space B ∧ IsHurewiczFibrationCG p ∧ ¬ IsHurewiczFibrationTop p := by
  sorry

end OMA.S_mo_269749
