import OMAStatements.S_mo_291809

open OMA.S_mo_291809

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291809.main) := by
  intro hmain
  let U : Unit → ℕ → Set Unit := fun _ _ => Set.univ
  have hloc : localBase U := by
    refine ⟨fun x n => ⟨isOpen_univ, trivial, Set.subset_univ _⟩, fun x O _ hx => ⟨0, ?_⟩⟩
    rintro ⟨⟩ _
    exact hx
  have hiff := hmain Unit U hloc 1
  have hlhs : cellularBound Unit 1 := by
    intro F hF _
    have hsub : F ⊆ {Set.univ} := by
      intro s hs
      rw [Set.mem_singleton_iff]
      exact (hF s hs).2.eq_univ
    calc Cardinal.mk F ≤ Cardinal.mk ({Set.univ} : Set (Set Unit)) :=
          Cardinal.mk_le_mk_of_subset hsub
      _ = 1 := Cardinal.mk_singleton _
  have hrhs := hiff.mp hlhs
  let s0 : Set (Unit × List ℕ) := basic U 0 ((), [0])
  let s1 : Set (Unit × List ℕ) := basic U 0 ((), [1])
  have hs0_open : @IsOpen (Unit × List ℕ) (reedTopology U) s0 :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨0, ((), [0]), rfl⟩
  have hs1_open : @IsOpen (Unit × List ℕ) (reedTopology U) s1 :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨0, ((), [1]), rfl⟩
  have hs0_mem : ((), [0]) ∈ s0 := Or.inl rfl
  have hs1_mem : ((), [1]) ∈ s1 := Or.inl rfl
  have hdisj : Disjoint s0 s1 := by
    rw [Set.disjoint_left]
    rintro q (rfl | ⟨x, t, _, _, _, rfl⟩) (hq1 | ⟨x', t', _, _, _, hq1⟩)
    · simp at hq1
    · simp at hq1
    · simp at hq1
    · simp at hq1
  have hne : s0 ≠ s1 := by
    intro heq
    have hmem : ((), [0]) ∈ s1 := heq ▸ hs0_mem
    exact Set.disjoint_left.mp hdisj hs0_mem hmem
  have hcard : Cardinal.mk ({s0, s1} : Set (Set (Unit × List ℕ))) ≤ 1 := by
    refine hrhs {s0, s1} ?_ ?_
    · rintro s (rfl | rfl)
      · exact ⟨hs0_open, ⟨((), [0]), hs0_mem⟩⟩
      · exact ⟨hs1_open, ⟨((), [1]), hs1_mem⟩⟩
    · intro a ha b hb hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hab
  have h2 : Cardinal.mk ({s0, s1} : Set (Set (Unit × List ℕ))) = 2 := by
    rw [← Set.singleton_union]
    have hnot : s0 ∉ ({s1} : Set (Set (Unit × List ℕ))) := by
      simpa [Set.mem_singleton_iff] using hne
    rw [Cardinal.mk_union_of_disjoint (Set.disjoint_singleton_left.mpr hnot),
      Cardinal.mk_singleton, Cardinal.mk_singleton]
    norm_num
  rw [h2] at hcard
  norm_num at hcard
