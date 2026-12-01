import OMAStatements.S_mo_358297

open OMA.S_mo_358297

theorem OMA.solution : type_of% @OMA.S_mo_358297.main := by
  refine ⟨fun e ⟨i, j, hij⟩ => ?_,
    ⟨fun i j => !(decide (i = 0 ∧ j = 0)), ⟨0, 0, by decide⟩, by decide⟩⟩
  have hsub : Finset.univ.filter (fun ij : Fin 2 × Fin 2 => e ij.1 ij.2 = true) ⊂
      (Finset.univ : Finset (Fin 2 × Fin 2)) := by
    rw [Finset.ssubset_univ_iff]
    intro heq
    have hmem : (i, j) ∈ Finset.univ.filter (fun ij : Fin 2 × Fin 2 => e ij.1 ij.2 = true) := by
      rw [heq]
      exact Finset.mem_univ _
    simp [hij] at hmem
  have hlt := Finset.card_lt_card hsub
  have hcard : (Finset.univ : Finset (Fin 2 × Fin 2)).card = 4 := by decide
  change (Finset.univ.filter (fun ij : Fin 2 × Fin 2 => e ij.1 ij.2 = true)).card ≤ 3
  omega
