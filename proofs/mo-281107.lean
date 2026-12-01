import OMAStatements.S_mo_281107

theorem OMA.solution : type_of% @OMA.S_mo_281107.main := by
  refine ⟨2, by norm_num, ?_⟩
  intro r k n i B _hrk _hkn hi1 hir V hdim M LZ LQ
  let f : Fin k → (Fin n → ℚ) := fun a j => (B a j : ℚ)
  obtain ⟨b, hb_sub, hspan, hli⟩ := exists_linearIndependent ℚ (Set.range f)
  have hb_fin : b.Finite := (Set.finite_range f).subset hb_sub
  haveI : Fintype b := hb_fin.fintype
  have hcard : Fintype.card b = r := by
    have h1 := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspan, hdim] at h1
    exact h1.symm
  have hle_card : i ≤ Fintype.card b := hcard ▸ hir
  let e := Fintype.equivFin b
  let emb : Fin i → b := fun a => e.symm (Fin.castLE hle_card a)
  have hemb : Function.Injective emb :=
    e.symm.injective.comp (Fin.castLE_injective hle_card)
  have hli_emb : LinearIndependent ℚ (fun a => (emb a : Fin n → ℚ)) :=
    hli.comp emb hemb
  choose idx hidx using fun x : b => hb_sub x.2
  let v : Fin i → Fin n → ℤ := fun a => B (idx (emb a))
  have hv_eq : (fun a j => (v a j : ℚ)) = (fun a => (emb a : Fin n → ℚ)) := by
    ext a j
    exact congrFun (hidx (emb a)) j
  have hli_v : LinearIndependent ℚ (fun a j => (v a j : ℚ)) := by
    rw [hv_eq]
    exact hli_emb
  have hv_mem : ∀ a, v a ∈ LZ := fun a =>
    Submodule.subset_span ⟨idx (emb a), rfl⟩
  have hv_bound : ∀ a j, (v a j).natAbs ≤ M := fun a j => by
    have h1 : (B (idx (emb a)) j).natAbs ≤
        Finset.univ.sup (fun j' : Fin n => (B (idx (emb a)) j').natAbs) :=
      Finset.le_sup (f := fun j' : Fin n => (B (idx (emb a)) j').natAbs) (Finset.mem_univ j)
    have h2 : Finset.univ.sup (fun j' : Fin n => (B (idx (emb a)) j').natAbs) ≤ M :=
      Finset.le_sup
        (f := fun a' : Fin k => Finset.univ.sup (fun j' : Fin n => (B a' j').natAbs))
        (Finset.mem_univ (idx (emb a)))
    exact le_trans h1 h2
  have hmin_le : OMA.S_mo_281107.minimumRadius i LZ ≤ M :=
    Nat.sInf_le ⟨v, hli_v, fun a => ⟨hv_mem a, hv_bound a⟩⟩
  have hM_lt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have hexp : Nat.log 2 M + 1 ≤ 2 * (i + Nat.log 2 M) := by omega
  have hpow_le : 2 ^ (Nat.log 2 M + 1) ≤ 2 ^ (2 * (i + Nat.log 2 M)) :=
    Nat.pow_le_pow_right (by norm_num) hexp
  exact le_trans (Nat.sub_le _ _) (le_trans hmin_le (le_trans (le_of_lt hM_lt) hpow_le))
