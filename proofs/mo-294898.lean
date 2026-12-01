import OMAStatements.S_mo_294898

open Configuration

theorem OMA.solution : type_of% @OMA.S_mo_294898.main := by
  intro P L _ _ _ _ _
  let N : ℕ := ProjectivePlane.order P L
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsq : Real.sqrt ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 1) = (N : ℝ) + 1 :=
    Real.mul_self_sqrt hN_pos.le
  have hcard_line : ∀ l : L, (Finset.univ.filter (fun p : P => p ∈ l)).card = N + 1 := by
    intro l
    have hpc := ProjectivePlane.pointCount_eq P l
    rw [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hpc
    exact hpc
  refine ⟨ProjectivePlane.card_points P L, ProjectivePlane.card_lines P L, ?_, ?_, ?_⟩
  · intro l₁ l₂ hvec
    have hcard_gt1 : 1 < Fintype.card {p : P // p ∈ l₁} := by
      rw [Fintype.card_subtype, hcard_line l₁]
      have := ProjectivePlane.one_lt_order P L
      omega
    obtain ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, hpne⟩ := Fintype.one_lt_card_iff.mp hcard_gt1
    have hpne' : p₁ ≠ p₂ := fun h => hpne (Subtype.ext h)
    have hmem2 : ∀ p : P, p ∈ l₁ → p ∈ l₂ := by
      intro p hp
      have hev := congrFun hvec p
      simp only [OMA.S_mo_294898.vec, hp, ↓reduceIte] at hev
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hev
      have hpos : (0 : ℝ) < 1 / Real.sqrt ((N : ℝ) + 1) := by positivity
      linarith
    exact (Nondegenerate.eq_or_eq hp₁ hp₂ (hmem2 p₁ hp₁) (hmem2 p₂ hp₂)).resolve_left hpne'
  · intro l
    have hsum : (∑ p : P, OMA.S_mo_294898.vec P L l p ^ 2) =
        ∑ p ∈ Finset.univ.filter (fun p : P => p ∈ l), (1 / Real.sqrt ((N : ℝ) + 1)) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p ∈ l <;> simp [OMA.S_mo_294898.vec, hp, N]
    rw [hsum, Finset.sum_const, hcard_line l, nsmul_eq_mul, div_pow, one_pow,
        Real.sq_sqrt hN_pos.le]
    push_cast
    field_simp
  · intro l l' hne
    let q : P := HasPoints.mkPoint hne
    have hq : q ∈ l ∧ q ∈ l' := HasPoints.mkPoint_ax hne
    rw [Finset.sum_eq_single q]
    · simp only [OMA.S_mo_294898.vec, hq.1, hq.2, ↓reduceIte, N]
      rw [div_mul_div_comm, one_mul, hsq]
    · intro p _ hpq
      by_cases hpl : p ∈ l
      · have hpl' : p ∉ l' := by
          intro hmem
          rcases Nondegenerate.eq_or_eq hq.1 hpl hq.2 hmem with rfl | rfl
          · exact hpq rfl
          · exact hne rfl
        simp [OMA.S_mo_294898.vec, hpl, hpl']
      · simp [OMA.S_mo_294898.vec, hpl]
    · intro hq_mem
      exact False.elim (hq_mem (Finset.mem_univ q))
