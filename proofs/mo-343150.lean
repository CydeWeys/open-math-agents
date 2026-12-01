import OMAStatements.S_mo_343150

open OMA.S_mo_343150

theorem OMA.solution : type_of% @OMA.S_mo_343150.main := by
  intro M _ _ hK
  obtain ⟨F, hF⟩ := hK
  have hex : ∀ g : M, ∃ u ∈ F, ∃ v ∈ F, ∃ s : M, (1 : M) = s * u ∧ g = s * v := by
    intro g
    obtain ⟨s, hs⟩ := hF ![1, g]
    obtain ⟨u, hu, h1⟩ := hs 0
    obtain ⟨v, hv, h2⟩ := hs 1
    exact ⟨u, hu, v, hv, s, h1, h2⟩
  let pick : M → (↥F × ↥F) := fun g =>
    ⟨⟨(hex g).choose, (hex g).choose_spec.1⟩,
     ⟨(hex g).choose_spec.2.choose, (hex g).choose_spec.2.choose_spec.1⟩⟩
  refine Finite.of_injective pick ?_
  intro g₁ g₂ hpick
  have hs₁ := (hex g₁).choose_spec.2.choose_spec.2.choose_spec
  have hs₂ := (hex g₂).choose_spec.2.choose_spec.2.choose_spec
  have hu : (hex g₁).choose = (hex g₂).choose :=
    congrArg (fun p => p.1.1) hpick
  have hv : (hex g₁).choose_spec.2.choose = (hex g₂).choose_spec.2.choose :=
    congrArg (fun p => p.2.1) hpick
  set u := (hex g₁).choose
  set v := (hex g₁).choose_spec.2.choose
  set s₁ := (hex g₁).choose_spec.2.choose_spec.2.choose
  set s₂ := (hex g₂).choose_spec.2.choose_spec.2.choose
  have h1u : (1 : M) = s₁ * u := hs₁.1
  have h2u : (1 : M) = s₂ * u := hu ▸ hs₂.1
  have hus₁ : u * s₁ = 1 := by
    apply mul_left_cancel (a := s₁)
    calc s₁ * (u * s₁) = (s₁ * u) * s₁ := (mul_assoc s₁ u s₁).symm
      _ = 1 * s₁ := by rw [← h1u]
      _ = s₁ * 1 := by simp
  have hs_eq : s₁ = s₂ := by
    calc s₁ = 1 * s₁ := (one_mul s₁).symm
      _ = (s₂ * u) * s₁ := by rw [← h2u]
      _ = s₂ * (u * s₁) := mul_assoc s₂ u s₁
      _ = s₂ * 1 := by rw [hus₁]
      _ = s₂ := mul_one s₂
  calc g₁ = s₁ * v := hs₁.2
    _ = s₂ * v := by rw [hs_eq]
    _ = g₂ := (hv ▸ hs₂.2).symm
