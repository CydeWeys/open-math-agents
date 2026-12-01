import OMAStatements.S_mo_242304

/-!
Proof of `OMA.S_mo_242304.main`: `Fintype.card_le_of_injective` on `M : Fin m → (Fin n → Bool)`
and on `fun j i => M i j : Fin n → (Fin m → Bool)`.
-/

namespace OMA.P_mo_242304

theorem main : ∀ (m n : ℕ) (M : Fin m → Fin n → Bool),
    Function.Injective M → Function.Injective (fun j i => M i j) →
      m ≤ 2 ^ n ∧ n ≤ 2 ^ m := by
  intro m n M hrow hcol
  refine ⟨?_, ?_⟩
  · simpa using Fintype.card_le_of_injective M hrow
  · simpa using Fintype.card_le_of_injective (fun j i => M i j) hcol

end OMA.P_mo_242304

theorem OMA.solution : type_of% @OMA.S_mo_242304.main := OMA.P_mo_242304.main
