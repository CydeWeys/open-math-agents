import OMAStatements.S_mo_41123

theorem OMA.solution : type_of% @OMA.S_mo_41123.main := by
  intro α ι _ E ⟨i₀⟩ hcard hinter
  obtain ⟨a, b, hab, hi0⟩ := Finset.card_eq_two.mp (hcard i₀)
  by_cases ha : ∀ i, a ∈ E i
  · exact Or.inl ⟨a, ha⟩
  by_cases hb : ∀ i, b ∈ E i
  · exact Or.inl ⟨b, hb⟩
  push Not at ha hb
  obtain ⟨j₁, hj1a⟩ := ha
  obtain ⟨j₂, hj2b⟩ := hb
  have hj1b : b ∈ E j₁ := by
    obtain ⟨x, hx⟩ := hinter i₀ j₁
    rw [Finset.mem_inter, hi0, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨rfl | rfl, hxj⟩
    · exact absurd hxj hj1a
    · exact hxj
  obtain ⟨u, v, huv, hj1_eq⟩ := Finset.card_eq_two.mp (hcard j₁)
  have hbc : ∃ c : α, c ≠ a ∧ c ≠ b ∧ E j₁ = {b, c} := by
    rw [hj1_eq, Finset.mem_insert, Finset.mem_singleton] at hj1b hj1a
    rcases hj1b with rfl | rfl
    · refine ⟨v, ?_, huv.symm, hj1_eq⟩
      rintro rfl
      exact hj1a (Or.inr rfl)
    · refine ⟨u, ?_, huv, ?_⟩
      · rintro rfl
        exact hj1a (Or.inl rfl)
      · rw [hj1_eq, Finset.pair_comm]
  obtain ⟨c, hca, hcb, hj1⟩ := hbc
  have hj2a : a ∈ E j₂ := by
    obtain ⟨x, hx⟩ := hinter i₀ j₂
    rw [Finset.mem_inter, hi0, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨rfl | rfl, hxj⟩
    · exact hxj
    · exact absurd hxj hj2b
  have hj2c : c ∈ E j₂ := by
    obtain ⟨x, hx⟩ := hinter j₁ j₂
    rw [Finset.mem_inter, hj1, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨rfl | rfl, hxj⟩
    · exact absurd hxj hj2b
    · exact hxj
  have hj2 : E j₂ = {a, c} := by
    symm
    exact Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hj2a (Finset.singleton_subset_iff.mpr hj2c))
      (by rw [Finset.card_pair hca.symm, hcard j₂])
  refine Or.inr ⟨a, b, c, fun i => ?_⟩
  by_cases hai : a ∈ E i
  · by_cases hbi : b ∈ E i
    · have hei : E i = {a, b} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hai (Finset.singleton_subset_iff.mpr hbi))
        (by rw [Finset.card_pair hab, hcard i])).symm
      rw [hei]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    · have hci : c ∈ E i := by
        obtain ⟨x, hx⟩ := hinter j₁ i
        rw [Finset.mem_inter, hj1, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with ⟨rfl | rfl, hxi⟩
        · exact absurd hxi hbi
        · exact hxi
      have hei : E i = {a, c} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hai (Finset.singleton_subset_iff.mpr hci))
        (by rw [Finset.card_pair hca.symm, hcard i])).symm
      rw [hei]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
  · have hbi : b ∈ E i := by
      obtain ⟨x, hx⟩ := hinter i₀ i
      rw [Finset.mem_inter, hi0, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ⟨rfl | rfl, hxi⟩
      · exact absurd hxi hai
      · exact hxi
    have hci : c ∈ E i := by
      obtain ⟨x, hx⟩ := hinter j₂ i
      rw [Finset.mem_inter, hj2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ⟨rfl | rfl, hxi⟩
      · exact absurd hxi hai
      · exact hxi
    have hei : E i = {b, c} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hbi (Finset.singleton_subset_iff.mpr hci))
      (by rw [Finset.card_pair hcb.symm, hcard i])).symm
    rw [hei]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
