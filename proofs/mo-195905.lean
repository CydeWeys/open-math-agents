import OMAStatements.S_mo_195905

open OMA.S_mo_195905

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195905.main) := by
  intro h
  let p : Fin 5 → ℝ × ℝ := fun i => ((i : ℝ), 0)
  have hinj : Function.Injective p := by
    intro i j hij
    have : (i : ℝ) = (j : ℝ) := congrArg Prod.fst hij
    exact Fin.ext (Nat.cast_injective this)
  obtain ⟨z, w, hspan, _⟩ := h 5 p (by norm_num) hinj
  let L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsub : Set.range (fun i : Fin 5 => lift (p i) (z i) (w i)) ⊆
      (LinearMap.ker L).toAffineSubspace := by
    rintro _ ⟨i, rfl⟩
    change L (lift (p i) (z i) (w i)) = 0
    simp [L, lift, p]
  have hle : affineSpan ℝ (Set.range (fun i : Fin 5 => lift (p i) (z i) (w i))) ≤
      (LinearMap.ker L).toAffineSubspace :=
    affineSpan_le.mpr hsub
  rw [hspan] at hle
  have hmem : (![0, 1, 0, 0] : Fin 4 → ℝ) ∈ (LinearMap.ker L).toAffineSubspace :=
    hle trivial
  change L ![0, 1, 0, 0] = 0 at hmem
  norm_num [L] at hmem
