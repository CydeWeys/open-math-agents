import OMAStatements.S_mo_224498

open Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_224498.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (inferInstance : IsTopologicalAddGroup OMA.S_mo_224498.finSeq)
  · exact (inferInstance : ContinuousSMul ℝ OMA.S_mo_224498.finSeq)
  · let _ : TopologicalSpace OMA.S_mo_224498.finSeq := OMA.S_mo_224498.coordTopology
    change LocallyConvexSpace ℝ OMA.S_mo_224498.finSeq
    exact LocallyConvexSpace.induced OMA.S_mo_224498.finSeq.subtype
  · exact (inferInstance : T2Space OMA.S_mo_224498.finSeq)
  · have : PolishSpace (ℕ → ℝ) := inferInstance
    let E : ℕ → Set (ℕ → ℝ) := fun n => {x | ∀ i, n ≤ i → x i = 0}
    have hE_closed : ∀ n, IsClosed (E n) := by
      intro n
      have hE_eq : E n = ⋂ (i : ℕ) (_ : n ≤ i), (fun x : ℕ → ℝ => x i) ⁻¹' {0} := by
        ext x
        simp [E]
      rw [hE_eq]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    have hclop : PolishSpace.IsClopenable (OMA.S_mo_224498.finSeq : Set (ℕ → ℝ)) := by
      have hU : (OMA.S_mo_224498.finSeq : Set (ℕ → ℝ)) = ⋃ n : ℕ, E n := by
        ext x
        simp [OMA.S_mo_224498.finSeq, E]
      rw [hU]
      exact PolishSpace.IsClopenable.iUnion fun n => (hE_closed n).isClopenable
    rcases hclop with ⟨t', ht'_le, ht'_pol, ht'_closed, _⟩
    refine ⟨TopologicalSpace.induced Subtype.val t', ?_, ?_⟩
    · intro U hU
      rcases hU with ⟨V, hV, rfl⟩
      exact ⟨V, ht'_le V hV, rfl⟩
    · let _ : TopologicalSpace (ℕ → ℝ) := t'
      have : PolishSpace (ℕ → ℝ) := ht'_pol
      exact ht'_closed.polishSpace
  · rintro ⟨s, hs_le, hs_pol, hs_add, hs_smul⟩
    let _ : TopologicalSpace OMA.S_mo_224498.finSeq := s
    have : PolishSpace OMA.S_mo_224498.finSeq := hs_pol
    have : IsTopologicalAddGroup OMA.S_mo_224498.finSeq := hs_add
    have : ContinuousSMul ℝ OMA.S_mo_224498.finSeq := hs_smul
    have : BaireSpace OMA.S_mo_224498.finSeq := inferInstance
    let F : ℕ → Set OMA.S_mo_224498.finSeq := fun n => {x | ∀ i : ℕ, n ≤ i → x.1 i = 0}
    have hF_closed_coord : ∀ n, IsClosed[OMA.S_mo_224498.coordTopology] (F n) := by
      intro n
      let _ : TopologicalSpace OMA.S_mo_224498.finSeq := OMA.S_mo_224498.coordTopology
      have hF_eq : F n = ⋂ (i : ℕ) (_ : n ≤ i),
          (fun x : OMA.S_mo_224498.finSeq => x.1 i) ⁻¹' {0} := by
        ext x
        simp [F]
      rw [hF_eq]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply i).comp
          (@continuous_subtype_val _ Pi.topologicalSpace _)) continuous_const
    have hF_closed : ∀ n, IsClosed (F n) := fun n => (hF_closed_coord n).mono hs_le
    have hF_union : (⋃ n : ℕ, F n) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, F]
      exact x.2
    obtain ⟨N, x0, hx0⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_union
    have hx0_mem : x0 ∈ F N := interior_subset hx0
    have hx0_nhds : F N ∈ 𝓝 x0 := mem_interior_iff_mem_nhds.mp hx0
    have h_univ : ∀ y : OMA.S_mo_224498.finSeq, y ∈ F N := by
      intro y
      have htend : Tendsto (fun t : ℝ => x0 + t • y) (𝓝 (0 : ℝ)) (𝓝 x0) := by
        simpa using (tendsto_const_nhds (x := x0)).add
          ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).smul (tendsto_const_nhds (x := y)))
      have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x0 + t • y ∈ F N := htend.eventually hx0_nhds
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
      let t : ℝ := δ / 2
      have ht_pos : 0 < t := half_pos hδ_pos
      have ht_mem : x0 + t • y ∈ F N := hδ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        dsimp [t]
        linarith)
      intro i hi
      have h1 := ht_mem i hi
      have h0 := hx0_mem i hi
      have hsub : (t • y).1 i = 0 := by
        have hadd : (x0 + t • y).1 i = x0.1 i + t * y.1 i := rfl
        rw [hadd, h0, zero_add] at h1
        exact h1
      exact (mul_eq_zero.mp hsub).resolve_left ht_pos.ne'
    let eN : OMA.S_mo_224498.finSeq :=
      ⟨fun i => if i = N then 1 else 0, ⟨N + 1, fun i hi => if_neg (by omega)⟩⟩
    have h0 := h_univ eN N le_rfl
    simp [eN] at h0
