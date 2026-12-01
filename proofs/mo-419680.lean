import OMAStatements.S_mo_419680

theorem OMA.solution : type_of% @OMA.S_mo_419680.main := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨fun x => (add_right_injective x).bijective_of_finite,
    fun x => ((add_right_injective x).comp (mul_right_injective₀ h2)).bijective_of_finite,
    by decide⟩
