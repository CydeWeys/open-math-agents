import OMAStatements.S_mo_412664

private lemma subset_imp_prec {n : ℕ} {x y : Finset (Fin n)} (hxy : x ⊆ y) :
    OMA.S_mo_412664.prec x y := by
  refine ⟨Finset.card_le_card hxy, fun k hx hy => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set a := x.orderEmbOfFin rfl ⟨x.card - 1 - k, by omega⟩
  set b := y.orderEmbOfFin rfl ⟨y.card - 1 - k, by omega⟩
  let f : Fin (k + 1) → Fin n := fun j => x.orderEmbOfFin rfl ⟨x.card - 1 - k + j.val, by omega⟩
  let g : Fin k → Fin n := fun j => y.orderEmbOfFin rfl ⟨y.card - k + j.val, by omega⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 := (x.orderEmbOfFin rfl).injective hij
    ext
    have h2 := congrArg Fin.val h1
    dsimp at h2
    omega
  have hf_sub : Finset.univ.image f ⊆ Finset.univ.image g := by
    intro z hz
    rw [Finset.mem_image] at hz ⊢
    rcases hz with ⟨j, _, rfl⟩
    have hj_mem_x : f j ∈ x := Finset.orderEmbOfFin_mem x rfl _
    have hj_mem_y : f j ∈ y := hxy hj_mem_x
    have ha_le : a ≤ f j := by
      apply (x.orderEmbOfFin rfl).monotone
      change x.card - 1 - k ≤ x.card - 1 - k + j.val
      omega
    have hb_lt : b < f j := lt_of_lt_of_le hlt ha_le
    have hrange : f j ∈ Set.range (y.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hj_mem_y
    rcases hrange with ⟨idx, hidx⟩
    have hidx_gt : y.card - 1 - k < idx.val := by
      have : (⟨y.card - 1 - k, by omega⟩ : Fin y.card) < idx := by
        rw [← (y.orderEmbOfFin rfl).lt_iff_lt, hidx]
        exact hb_lt
      exact this
    refine ⟨⟨idx.val - (y.card - k), by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp [g]
    rw [← hidx]
    congr 1
    ext
    dsimp
    omega
  have hcard_f : (Finset.univ.image f).card = k + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hcard_g : (Finset.univ.image g).card ≤ k := by
    calc (Finset.univ.image g).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Finset.card_fin k
  have hle := Finset.card_le_card hf_sub
  omega

theorem OMA.solution : type_of% @OMA.S_mo_412664.main := by
  intro n A hA
  have hsub : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) := by
    intro x hx y hy hne hxy
    exact hA hx hy hne (subset_imp_prec hxy)
  simpa using IsAntichain.sperner hsub
