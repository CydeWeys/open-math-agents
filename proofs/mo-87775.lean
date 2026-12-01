import OMAStatements.S_mo_87775

open OMA.S_mo_87775

private lemma finrank_iInf_bound {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {n : ℕ} (U : Fin n → Submodule k V) (s : Finset (Fin n)) :
    Module.finrank k V ≤
      Module.finrank k ↥(s.inf U) + ∑ i ∈ s, (Module.finrank k V - Module.finrank k (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    exact (finrank_top k V).ge
  | @insert a s has ih =>
    rw [Finset.inf_insert, Finset.sum_insert has]
    have hlat := Submodule.finrank_sup_add_finrank_inf_eq (U a) (s.inf U)
    have hsup : Module.finrank k ↥(U a ⊔ s.inf U) ≤ Module.finrank k V :=
      Submodule.finrank_le _
    have hua : Module.finrank k (U a) ≤ Module.finrank k V := Submodule.finrank_le _
    omega

theorem OMA.solution : type_of% @OMA.S_mo_87775.main := by
  intro k _ V _ _ _ r n hn hV m hm_le hsum
  let c : Fin n → ℕ := fun i => r + 1 - m i
  have hsum_c : ∑ i : Fin n, c i = r := by
    have h1 : ∑ i : Fin n, (c i + m i) = ∑ _i : Fin n, (r + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [c]
      have := hm_le i
      omega
    rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at h1
    have hmul : n * (r + 1) = (n - 1) * r + n + r := by
      cases n with
      | zero => omega
      | succ n' => simp [Nat.succ_mul, Nat.mul_succ]; ring
    omega
  constructor
  · let b : Module.Basis (Fin (r + 1)) k V := (Module.finBasis k V).reindex (finCongr hV)
    let e : Fin r ≃ Σ i : Fin n, Fin (c i) :=
      (finCongr hsum_c.symm).trans finSigmaFinEquiv.symm
    let owner : Fin r → Fin n := fun j => (e j).1
    let keep : Fin n → Fin (r + 1) → Bool := fun i x =>
      if h : x.val = 0 then true else decide (owner ⟨x.val - 1, by omega⟩ ≠ i)
    let U : Fin n → Submodule k V := fun i =>
      Submodule.span k (Set.range (fun x : {x : Fin (r + 1) // keep i x = true} => b x.1))
    refine ⟨U, ?_, ?_⟩
    · intro i
      have hcard : ({x : Fin (r + 1) | keep i x = true} : Finset (Fin (r + 1))).card = m i := by
        have hpart : ({x : Fin (r + 1) | keep i x = true} : Finset (Fin (r + 1))).card +
            ({x : Fin (r + 1) | keep i x = false} : Finset (Fin (r + 1))).card = r + 1 := by
          have hdisj : Disjoint
              ({x : Fin (r + 1) | keep i x = true} : Finset (Fin (r + 1)))
              ({x : Fin (r + 1) | keep i x = false} : Finset (Fin (r + 1))) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
            rw [hx1] at hx2
            contradiction
          have hunion : ({x : Fin (r + 1) | keep i x = true} : Finset (Fin (r + 1))) ∪
              ({x : Fin (r + 1) | keep i x = false} : Finset (Fin (r + 1))) = Finset.univ := by
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            cases keep i x <;> simp
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
        have hfalse : ({x : Fin (r + 1) | keep i x = false} : Finset (Fin (r + 1))).card = c i := by
          let g : Fin (c i) → Fin (r + 1) := fun y => ⟨(e.symm ⟨i, y⟩).val + 1, by omega⟩
          have hg_inj : Function.Injective g := by
            intro y₁ y₂ hy
            have hv : (e.symm ⟨i, y₁⟩).val = (e.symm ⟨i, y₂⟩).val := by
              have := congrArg Fin.val hy
              dsimp only [g] at this
              omega
            have he : e.symm ⟨i, y₁⟩ = e.symm ⟨i, y₂⟩ := Fin.ext hv
            have hp := e.symm.injective he
            exact eq_of_heq (Sigma.ext_iff.mp hp).2
          have himg : ({x : Fin (r + 1) | keep i x = false} : Finset (Fin (r + 1))) =
              Finset.image g Finset.univ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hx
              have hx0 : x.val ≠ 0 := by
                intro h0
                dsimp only [keep] at hx
                rw [dif_pos h0] at hx
                contradiction
              have hown : owner ⟨x.val - 1, by omega⟩ = i := by
                dsimp only [keep] at hx
                rw [dif_neg hx0] at hx
                simpa using hx
              rcases he : e ⟨x.val - 1, by omega⟩ with ⟨i', y'⟩
              have hi' : i' = i := by
                dsimp only [owner] at hown
                rw [he] at hown
                exact hown
              subst hi'
              refine ⟨y', ?_⟩
              have he_symm : e.symm ⟨i', y'⟩ = ⟨x.val - 1, by omega⟩ := by
                rw [← he, Equiv.symm_apply_apply]
              ext
              dsimp only [g]
              rw [he_symm]
              dsimp only
              omega
            · rintro ⟨y, rfl⟩
              have hown : owner (e.symm ⟨i, y⟩) = i := by
                simp [owner]
              dsimp only [keep]
              rw [dif_neg (by dsimp [g]; omega)]
              simpa [g] using hown
          rw [himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
        have := hm_le i
        dsimp only [c] at hfalse
        omega
      have hli : LinearIndependent k (fun x : {x : Fin (r + 1) // keep i x = true} => b x.1) :=
        b.linearIndependent.comp Subtype.val Subtype.val_injective
      rw [finrank_span_eq_card hli, Fintype.card_subtype]
      exact hcard
    · have hle : (⨅ i, U i : Submodule k V) ≤ Submodule.span k {b 0} := by
        intro v hv
        rw [Submodule.mem_iInf] at hv
        have hcoord : ∀ x : Fin (r + 1), x ≠ 0 → b.repr v x = 0 := by
          intro x hx0
          have hx_val : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
          let j : Fin r := ⟨x.val - 1, by omega⟩
          let i : Fin n := owner j
          have hkeep_false : keep i x = false := by
            dsimp only [keep]
            rw [dif_neg hx_val]
            simp [j, i]
          have hU_ker : U i ≤ LinearMap.ker (b.coord x) := by
            rw [Submodule.span_le]
            rintro _ ⟨⟨y, hy⟩, rfl⟩
            rw [SetLike.mem_coe, LinearMap.mem_ker, b.coord_apply, b.repr_self]
            have hyx : y ≠ x := by
              rintro rfl
              rw [hy] at hkeep_false
              contradiction
            simp [Finsupp.single_eq_of_ne hyx.symm]
          have hmem := hU_ker (hv i)
          rw [LinearMap.mem_ker, b.coord_apply] at hmem
          exact hmem
        have hrep := b.sum_repr v
        have hsum0 : ∑ x : Fin (r + 1), (b.repr v) x • b x = (b.repr v) 0 • b 0 := by
          refine Finset.sum_eq_single 0 ?_ ?_
          · intro x _ hx0
            rw [hcoord x hx0, zero_smul]
          · simp
        rw [← hrep, hsum0]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hdim : Module.finrank k ↥(⨅ i, U i : Submodule k V) ≤ 1 := by
        calc
          Module.finrank k ↥(⨅ i, U i : Submodule k V)
              ≤ Module.finrank k ↥(Submodule.span k {b 0}) := Submodule.finrank_mono hle
          _ ≤ 1 := by simpa using finrank_span_le_card ({b 0} : Set V)
      omega
  · rintro p ⟨U, hU, hlt⟩
    have hbound := finrank_iInf_bound U Finset.univ
    have hinf_eq : (Finset.univ : Finset (Fin n)).inf U = ⨅ i, U i := by
      simp [Finset.inf_univ_eq_iInf]
    rw [hinf_eq] at hbound
    have hsum_codim : ∑ i : Fin n, (Module.finrank k V - Module.finrank k (U i)) = r := by
      convert hsum_c using 2 with i _
      rw [hV, hU i]
    rw [hsum_codim, hV] at hbound
    omega
