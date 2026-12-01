import OMAStatements.S_mse_823134

theorem OMA.solution : type_of% @OMA.S_mse_823134.main := by
  intro B h
  by_contra hcon
  push_neg at hcon
  classical
  let f : ℕ → ℕ := fun d =>
    if hd : 0 < d ∧ d ≤ B ∧ Even d then
      Classical.choose (hcon d hd.1 hd.2.1 hd.2.2)
    else 0
  let M : ℕ := max 3 ((Finset.Icc 1 B).sup f)
  obtain ⟨p, q, hMp, hpq, hqB, hp, hq⟩ := h M
  let d := q - p
  have hd_pos : 0 < d := by omega
  have hd_le : d ≤ B := hqB
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · exact hodd
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hq2
    · exact hodd
  have hd_even : Even d := ⟨(q - p) / 2, by omega⟩
  have hd_mem : d ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩
  have hfd_le : f d ≤ M := le_trans (Finset.le_sup hd_mem) (le_max_right _ _)
  have hspec := Classical.choose_spec (hcon d hd_pos hd_le hd_even)
  have hfd_eq : f d = Classical.choose (hcon d hd_pos hd_le hd_even) := by
    simp only [f, dif_pos (And.intro hd_pos (And.intro hd_le hd_even))]
  have hNp : Classical.choose (hcon d hd_pos hd_le hd_even) ≤ p := by omega
  have hpd : p + d = q := by omega
  exact hspec p hNp hp (hpd ▸ hq)
