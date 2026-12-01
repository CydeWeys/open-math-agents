import OMAStatements.S_mo_191594

theorem OMA.solution : type_of% @OMA.S_mo_191594.main := by
  intro G X _ _ _ _ _ _ _ _ _ _ _ _ _ halm
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  have hπ_cont : Continuous π := continuous_quotient_mk'
  have hπ_open : IsOpenMap π := by
    intro O hO
    rw [isOpen_coinduced]
    have hpre : π ⁻¹' (π '' O) = ⋃ g : G, (fun x : X => g • x) ⁻¹' O := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hrel : MulAction.orbitRel G X y x := Quotient.exact hxy
        rcases hrel with ⟨g, rfl⟩
        exact ⟨g, hy⟩
      · rintro ⟨g, hg⟩
        exact ⟨g • x, hg, Quotient.sound ⟨g, rfl⟩⟩
    change IsOpen (π ⁻¹' (π '' O))
    rw [hpre]
    exact isOpen_iUnion fun g => hO.preimage (continuous_const_smul g)
  refine ⟨fun t _ ht_conn => ?_⟩
  by_cases ht_ne : t.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at ht_ne
    simp [ht_ne]
  by_contra hnot
  let C : Set (Quotient (MulAction.orbitRel G X)) := closure t
  have hC_closed : IsClosed C := isClosed_closure
  have hC_conn : IsPreconnected C := ht_conn.closure
  have hC_ne : C.Nonempty := ht_ne.closure
  have hC_not_sub : ¬ C.Subsingleton := fun h => hnot (h.anti subset_closure)
  let A : Set X := π ⁻¹' C
  have hA_closed : IsClosed A := hC_closed.preimage hπ_cont
  have hA_ne : A.Nonempty := by
    rcases hC_ne with ⟨c, hc⟩
    rcases Quotient.exists_rep c with ⟨x, rfl⟩
    exact ⟨x, hc⟩
  obtain ⟨U, hU_open, hUA_ne, hUA_t2⟩ := halm A hA_closed hA_ne
  let W : Set X := U ∩ A
  have : T2Space ↥W := hUA_t2
  rcases hUA_ne with ⟨w₀x, hw₀_mem⟩
  let w₀ : ↥W := ⟨w₀x, hw₀_mem⟩
  let c₁ : Quotient (MulAction.orbitRel G X) := π w₀x
  have hc₁_mem : c₁ ∈ C := hw₀_mem.2
  have hc₂_ex : ∃ c₂ ∈ C, c₂ ≠ c₁ := by
    by_contra h
    push Not at h
    exact hC_not_sub fun a ha b hb => (h a ha).trans (h b hb).symm
  rcases hc₂_ex with ⟨c₂, hc₂_mem, hc₂_ne⟩
  let S : Set ↥W := { w : ↥W | π w.1 ≠ c₂ }
  have hS_open : IsOpen S := (isClosed_singleton.isOpen_compl).preimage (hπ_cont.comp continuous_subtype_val)
  have hw₀_S : w₀ ∈ S := hc₂_ne.symm
  rw [isOpen_induced_iff] at hS_open
  rcases hS_open with ⟨O_S, hO_S_open, hO_S_eq⟩
  have hw₀_OU : w₀x ∈ O_S ∩ U := ⟨by simpa [← hO_S_eq] using hw₀_S, hw₀_mem.1⟩
  obtain ⟨K₀, hK₀_comp, hw₀_intK₀, hK₀_sub⟩ :=
    exists_compact_subset (hO_S_open.inter hU_open) hw₀_OU
  let K₁ : Set X := K₀ ∩ A
  have hK₁_comp : IsCompact K₁ := hK₀_comp.inter_right hA_closed
  have hK₁_sub_W : K₁ ⊆ W := fun x hx => ⟨(hK₀_sub hx.1).2, hx.2⟩
  let K_sub : Set ↥W := Subtype.val ⁻¹' K₁
  have hK_sub_comp : IsCompact K_sub := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : (Subtype.val '' (K_sub : Set ↥W)) = K₁ := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hK₁_sub_W hx⟩, hx, rfl⟩⟩
    rw [himg]
    exact hK₁_comp
  have : CompactSpace ↥K_sub := isCompact_iff_compactSpace.mp hK_sub_comp
  let N_sub : Set ↥K_sub :=
    Subtype.val ⁻¹' (Subtype.val ⁻¹' (interior K₀) : Set ↥W)
  have hN_sub_open : IsOpen N_sub :=
    (isOpen_interior.preimage continuous_subtype_val).preimage continuous_subtype_val
  have hw₀_K₁ : w₀x ∈ K₁ := ⟨interior_subset hw₀_intK₀, hw₀_mem.2⟩
  let w₀_K : ↥K_sub := ⟨w₀, hw₀_K₁⟩
  have hw₀_N : w₀_K ∈ N_sub := hw₀_intK₀
  let ι := { s : Set ↥K_sub // IsClopen s ∧ w₀_K ∈ s }
  have h_inter_eq : (⋂ s : ι, (s : Set ↥K_sub)) = {w₀_K} := by
    have hcc := connectedComponent_eq_iInter_isClopen w₀_K
    rw [connectedComponent_eq_singleton] at hcc
    exact hcc.symm
  have h_empty : N_subᶜ ∩ (⋂ s : ι, (s : Set ↥K_sub)) = ∅ := by
    rw [h_inter_eq]
    ext z
    simp [hw₀_N]
  obtain ⟨u, hu⟩ := IsCompact.elim_finite_subfamily_closed hN_sub_open.isClosed_compl.isCompact
    (fun s : ι => (s : Set ↥K_sub)) (fun s => s.2.1.isClosed) h_empty
  let V : Set ↥K_sub := ⋂ s ∈ u, (s : Set ↥K_sub)
  have hV_open : IsOpen V := isOpen_biInter_finset fun s _ => s.2.1.isOpen
  have hV_closed : IsClosed V := isClosed_biInter fun s _ => s.2.1.isClosed
  have hV_sub_N : V ⊆ N_sub := by
    intro v hv
    by_contra hnv
    have hmem : v ∈ N_subᶜ ∩ ⋂ s ∈ u, (s : Set ↥K_sub) := ⟨hnv, hv⟩
    rw [hu] at hmem
    exact hmem
  have hw₀_V : w₀_K ∈ V := Set.mem_iInter₂.mpr fun s _ => s.2.2
  let K : Set ↥W := Subtype.val '' V
  have hK_comp : IsCompact K := hV_closed.isCompact.image continuous_subtype_val
  have hK_open : IsOpen K := by
    rw [isOpen_induced_iff] at hV_open
    rcases hV_open with ⟨O_W, hO_W_open, hO_W_eq⟩
    have hK_eq : K = O_W ∩ Subtype.val ⁻¹' (interior K₀) := by
      ext w
      constructor
      · rintro ⟨⟨v, hv_sub⟩, hvV, rfl⟩
        have hvO : v ∈ O_W := by
          have : (⟨v, hv_sub⟩ : ↥K_sub) ∈ Subtype.val ⁻¹' O_W := by rw [hO_W_eq]; exact hvV
          exact this
        have hvN : (⟨v, hv_sub⟩ : ↥K_sub) ∈ N_sub := hV_sub_N hvV
        exact ⟨hvO, hvN⟩
      · rintro ⟨hwO, hwN⟩
        have hwK : w.1 ∈ K₁ := ⟨interior_subset hwN, w.2.2⟩
        refine ⟨⟨w, hwK⟩, ?_, rfl⟩
        rw [← hO_W_eq]
        exact hwO
    rw [hK_eq]
    exact hO_W_open.inter (isOpen_interior.preimage continuous_subtype_val)
  let K_X : Set X := Subtype.val '' K
  have hKX_comp : IsCompact K_X := hK_comp.image continuous_subtype_val
  rw [isOpen_induced_iff] at hK_open
  rcases hK_open with ⟨O_X, hO_X_open, hO_X_eq⟩
  let O' : Set X := O_X ∩ U
  have hO'_open : IsOpen O' := hO_X_open.inter hU_open
  have hKX_eq : K_X = O' ∩ A := by
    ext x
    constructor
    · rintro ⟨w, hwK, rfl⟩
      have hwO : w ∈ Subtype.val ⁻¹' O_X := by rw [hO_X_eq]; exact hwK
      exact ⟨⟨hwO, w.2.1⟩, w.2.2⟩
    · rintro ⟨⟨hxO, hxU⟩, hxA⟩
      refine ⟨⟨x, hxU, hxA⟩, ?_, rfl⟩
      rw [← hO_X_eq]
      exact hxO
  have hπKX_eq : π '' K_X = (π '' O') ∩ C := by
    rw [hKX_eq]
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, A]
    constructor
    · rintro ⟨x, ⟨hxO, hxC⟩, rfl⟩
      exact ⟨⟨x, hxO, rfl⟩, hxC⟩
    · rintro ⟨⟨x, hxO, rfl⟩, hyC⟩
      exact ⟨x, ⟨hxO, hyC⟩, rfl⟩
  let F₁ : Set (Quotient (MulAction.orbitRel G X)) := π '' K_X
  let F₂ : Set (Quotient (MulAction.orbitRel G X)) := (π '' O')ᶜ
  have hF₁_closed : IsClosed F₁ := (hKX_comp.image hπ_cont).isClosed
  have hF₂_closed : IsClosed F₂ := (hπ_open O' hO'_open).isClosed_compl
  have hC_sub_union : C ⊆ F₁ ∪ F₂ := by
    intro y hyC
    by_cases hyO : y ∈ π '' O'
    · left; dsimp [F₁]; rw [hπKX_eq]; exact ⟨hyO, hyC⟩
    · right; exact hyO
  have hC_disj : C ∩ (F₁ ∩ F₂) = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hy1 hy2
    dsimp [F₁] at hy1
    rw [hπKX_eq] at hy1
    exact hy2 hy1.1
  have hC_ne1 : (C ∩ F₁).Nonempty := by
    refine ⟨c₁, hc₁_mem, w₀x, ⟨w₀, ⟨w₀_K, hw₀_V, rfl⟩, rfl⟩, rfl⟩
  have hC_sub_F₁ : C ⊆ F₁ := by
    have hdisj_or := isPreconnected_iff_subset_of_disjoint_closed.mp hC_conn
      F₁ F₂ hF₁_closed hF₂_closed hC_sub_union hC_disj
    rcases hdisj_or with h1 | h2
    · exact h1
    · exfalso
      rcases hC_ne1 with ⟨z, hzC, hz1⟩
      have hz2 : z ∈ F₂ := h2 hzC
      have : z ∈ C ∩ (F₁ ∩ F₂) := ⟨hzC, hz1, hz2⟩
      rw [hC_disj] at this
      exact this
  rcases hC_sub_F₁ hc₂_mem with ⟨x, hxKX, hx_eq⟩
  have hx_mem_K : ∃ w ∈ K, w.1 = x := hxKX
  rcases hx_mem_K with ⟨w, ⟨v, hvV, rfl⟩, rfl⟩
  have hv_mem_K₁ : v.1.1 ∈ K₁ := v.2
  have hv_in_OS : v.1.1 ∈ O_S := (hK₀_sub hv_mem_K₁.1).1
  have hv_in_S : v.1 ∈ S := by
    rw [← hO_S_eq]
    exact hv_in_OS
  exact hv_in_S hx_eq
