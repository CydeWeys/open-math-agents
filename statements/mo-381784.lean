import Mathlib

namespace OMA.S_mo_381784

open Affine EuclideanGeometry

/--
Given any scalene triangle $\triangle ABC$. Let $D$ be the reflection of the incenter in sideline
$AB$, and define $E$ and $F$ cyclically ($E$ in $BC$, $F$ in $CA$). The lines $CD$, $BF$, $AE$
concur in $X(79)$. Then, the two Fermat points, the incenter, and $X(79)$ lie on the same circle.
-/
theorem main :
    ∀ (T : Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      let A := T.points 0
      let B := T.points 1
      let C := T.points 2
      dist A B ≠ dist B C →
      dist B C ≠ dist C A →
      dist C A ≠ dist A B →
      let I := T.incenter
      let D := reflection line[ℝ, A, B] I
      let E := reflection line[ℝ, B, C] I
      let F := reflection line[ℝ, C, A] I
      ∀ (A_out B_out C_out A_in B_in C_in : EuclideanSpace ℝ (Fin 2)),
        dist A_out B = dist B C → dist A_out C = dist B C → T.signedInfDist 0 A_out < 0 →
        dist B_out C = dist C A → dist B_out A = dist C A → T.signedInfDist 1 B_out < 0 →
        dist C_out A = dist A B → dist C_out B = dist A B → T.signedInfDist 2 C_out < 0 →
        dist A_in B = dist B C → dist A_in C = dist B C → 0 < T.signedInfDist 0 A_in →
        dist B_in C = dist C A → dist B_in A = dist C A → 0 < T.signedInfDist 1 B_in →
        dist C_in A = dist A B → dist C_in B = dist A B → 0 < T.signedInfDist 2 C_in →
        (∃ X : EuclideanSpace ℝ (Fin 2),
          X ∈ line[ℝ, C, D] ∧ X ∈ line[ℝ, B, F] ∧ X ∈ line[ℝ, A, E]) ∧
        (∃ F₁ : EuclideanSpace ℝ (Fin 2),
          F₁ ∈ line[ℝ, A, A_out] ∧ F₁ ∈ line[ℝ, B, B_out] ∧ F₁ ∈ line[ℝ, C, C_out]) ∧
        (∃ F₂ : EuclideanSpace ℝ (Fin 2),
          F₂ ∈ line[ℝ, A, A_in] ∧ F₂ ∈ line[ℝ, B, B_in] ∧ F₂ ∈ line[ℝ, C, C_in]) ∧
        ∀ (X F₁ F₂ : EuclideanSpace ℝ (Fin 2)),
          X ∈ line[ℝ, C, D] → X ∈ line[ℝ, B, F] → X ∈ line[ℝ, A, E] →
          F₁ ∈ line[ℝ, A, A_out] → F₁ ∈ line[ℝ, B, B_out] → F₁ ∈ line[ℝ, C, C_out] →
          F₂ ∈ line[ℝ, A, A_in] → F₂ ∈ line[ℝ, B, B_in] → F₂ ∈ line[ℝ, C, C_in] →
          Concyclic ({I, X, F₁, F₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
  sorry

end OMA.S_mo_381784
