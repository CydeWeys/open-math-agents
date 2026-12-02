import Mathlib

/-!
# When is module category determined by its subcategory of finitely generated modules?

Source: https://mathoverflow.net/questions/495702

The question asks whether Anderson and Fuller's Exercise 22.4 holds for arbitrary (not
necessarily commutative) unital rings `R` and `S`: their categories of all left modules
`ModuleCat R` and `ModuleCat S` are equivalent if and only if their categories of finitely
generated left modules `FGModuleCat R` and `FGModuleCat S` are equivalent.
-/

namespace OMA.S_mo_495702

open CategoryTheory

/-- Two rings `R` and `S` have equivalent categories of all left modules (`ModuleCat R` and
`ModuleCat S`) if and only if they have equivalent categories of finitely generated left modules
(`FGModuleCat R` and `FGModuleCat S`). -/
theorem main :
    ∀ (R S : Type) [Ring R] [Ring S],
      Nonempty (ModuleCat.{0} R ≌ ModuleCat.{0} S) ↔
      Nonempty (FGModuleCat.{0} R ≌ FGModuleCat.{0} S) := by
  sorry

end OMA.S_mo_495702
