import OMAStatements.S_mo_397528

open OMA.S_mo_397528

theorem OMA.solution : type_of% @OMA.S_mo_397528.main := by
  intro g
  have hsub : (fun S : AddSubmonoid ℕ => (S : Set ℕ)ᶜ) ''
      {S : AddSubmonoid ℕ | ((S : Set ℕ)ᶜ).encard = g} ⊆
      ((Finset.range (2 * g) : Set ℕ)).powerset := by
    rintro _ ⟨S, hS, rfl⟩ m hm
    have hcov : (Finset.range (m + 1) : Set ℕ) ⊆ (S : Set ℕ)ᶜ ∪ (fun x => m - x) '' (S : Set ℕ)ᶜ := by
      intro a ha
      have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases haS : a ∈ (S : Set ℕ)ᶜ
      · exact Or.inl haS
      · refine Or.inr ⟨m - a, ?_, Nat.sub_sub_self ham⟩
        intro hma
        apply hm
        rw [← Nat.add_sub_of_le ham]
        exact S.add_mem (not_not.mp haS) hma
    have henc : ((Finset.range (m + 1) : Set ℕ)).encard ≤ (g : ℕ∞) + g := by
      calc ((Finset.range (m + 1) : Set ℕ)).encard
          ≤ ((S : Set ℕ)ᶜ ∪ (fun x => m - x) '' (S : Set ℕ)ᶜ).encard := Set.encard_le_encard hcov
        _ ≤ ((S : Set ℕ)ᶜ).encard + ((fun x => m - x) '' (S : Set ℕ)ᶜ).encard := Set.encard_union_le _ _
        _ ≤ ((S : Set ℕ)ᶜ).encard + ((S : Set ℕ)ᶜ).encard :=
            add_le_add le_rfl (Set.encard_image_le _ _)
        _ = (g : ℕ∞) + g := by rw [hS]
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range, ← Nat.cast_add] at henc
    have hle : m + 1 ≤ g + g := Nat.cast_le.mp henc
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  refine Set.Finite.of_finite_image ((Finset.range (2 * g)).finite_toSet.powerset.subset hsub) ?_
  intro S₁ _ S₂ _ h
  exact SetLike.coe_injective (compl_injective h)
