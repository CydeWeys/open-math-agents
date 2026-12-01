import OMAStatements.S_mo_392342

theorem OMA.solution : type_of% @OMA.S_mo_392342.main := by
  intro h
  have h1 := h 1 {0} Bornology.isBounded_singleton (Set.singleton_nonempty 0)
    (fun _ _ => 1) (fun _ => (LipschitzWith.const 1).weaken bot_le)
    id (fun _ hx => hx) monotoneOn_id (convexOn_id (convex_Ici 0))
  have hL : ∀ ε : Fin 1 → Bool,
      (⨆ _ : ({0} : Set (Fin 1 → ℝ)), |∑ i : Fin 1, (if ε i then (1 : ℝ) else -1) * 1|) = 1 := by
    intro ε
    have : Nonempty ({0} : Set (Fin 1 → ℝ)) := ⟨⟨0, rfl⟩⟩
    rw [ciSup_const]
    cases hε : ε 0 <;> simp [hε]
  have hR : ∀ ε : Fin 1 → Bool,
      (⨆ t : ({0} : Set (Fin 1 → ℝ)),
        ∑ i : Fin 1, (if ε i then (1 : ℝ) else -1) * (t : Fin 1 → ℝ) i) = 0 := by
    intro ε
    have : Nonempty ({0} : Set (Fin 1 → ℝ)) := ⟨⟨0, rfl⟩⟩
    have hzero : (fun t : ({0} : Set (Fin 1 → ℝ)) =>
        ∑ i : Fin 1, (if ε i then (1 : ℝ) else -1) * (t : Fin 1 → ℝ) i) = fun _ => 0 := by
      ext t
      have ht : (t : Fin 1 → ℝ) = 0 := t.2
      simp [ht]
    rw [hzero, ciSup_const]
  simp only [id_eq, hL, hR, abs_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, pow_one, nsmul_eq_mul] at h1
  norm_num at h1
