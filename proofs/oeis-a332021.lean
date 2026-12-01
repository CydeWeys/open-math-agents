import OMAStatements.S_oeis_a332021

namespace OMA.S_oeis_a332021.Proof

private lemma lt_nth_prime (k : ℕ) : k + 1 < Nat.nth Nat.Prime k := by
  induction k with
  | zero =>
    rw [Nat.nth_prime_zero_eq_two]
    omega
  | succ k ih =>
    have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
    omega

private lemma ne_zero_zmod_primeAt {m : ℕ} (hm : 1 ≤ m) :
    (m : ZMod (primeAt m)) ≠ 0 := by
  have hlt : m < primeAt m := by
    have h := lt_nth_prime (m - 1)
    unfold primeAt
    omega
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hm hlt

theorem solution_aux : type_of% @OMA.S_oeis_a332021.main := by
  intro hres
  have hsum : ∀ x : ℝ, (residueCount x : ℝ) + (nonresidueCount x : ℝ) = (⌊x⌋₊ : ℝ) := by
    intro x
    classical
    unfold residueCount nonresidueCount
    norm_cast
    have hdisj : Disjoint ((Finset.Icc 1 ⌊x⌋₊).filter residue)
        ((Finset.Icc 1 ⌊x⌋₊).filter nonresidue) := by
      rw [Finset.disjoint_filter]
      intro m _ h1 h2
      exact h2.2 h1
    have hunion : ((Finset.Icc 1 ⌊x⌋₊).filter residue) ∪
        ((Finset.Icc 1 ⌊x⌋₊).filter nonresidue) = Finset.Icc 1 ⌊x⌋₊ := by
      ext m
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
      · intro hm
        by_cases hr : residue m
        · exact Or.inl ⟨hm, hr⟩
        · exact Or.inr ⟨hm, ne_zero_zmod_primeAt hm.1, hr⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]
    omega
  have h_eq : ∀ᶠ x : ℝ in Filter.atTop,
      (nonresidueCount x : ℝ) / x = (⌊x⌋₊ : ℝ) / x - (residueCount x : ℝ) / x := by
    filter_upwards with x
    rw [← hsum x]
    ring
  have h_floor : Filter.Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun x : ℝ => 1 - 1 / x) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    rw [sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have hlt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
      rw [show (1 : ℝ) - 1 / x = (x - 1) / x by field_simp [hx.ne']]
      exact le_of_lt (div_lt_div_of_pos_right hlt hx)
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx.le
      exact (div_le_one hx).mpr hle
  have h_sub : Filter.Tendsto
      (fun x : ℝ => (⌊x⌋₊ : ℝ) / x - (residueCount x : ℝ) / x)
      Filter.atTop (nhds (1 - 1 / 2)) := h_floor.sub hres
  have h_lim : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h_lim] at h_sub
  exact h_sub.congr' (h_eq.mono fun x hx => hx.symm)

end OMA.S_oeis_a332021.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a332021.main :=
  OMA.S_oeis_a332021.Proof.solution_aux
