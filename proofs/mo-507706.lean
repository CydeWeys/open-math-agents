import OMAStatements.S_mo_507706

theorem OMA.solution : type_of% @OMA.S_mo_507706.main := by
  classical
  intro V _instV G K _instK _hchar
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have h20 : (2 : K) ≠ 0 := by
    intro h
    apply h10
    calc (1 : K) = 3 - 2 := by norm_num
      _ = 0 := by rw [h3, h, sub_zero]
  have h21 : (2 : K) ≠ 1 := by
    intro h
    apply h10
    calc (1 : K) = 2 - 1 := by norm_num
      _ = 0 := by rw [h, sub_self]
  have hpoly : ∀ a : K, a ^ 3 - a = a * (a - 1) * (a - 2) := by
    intro a
    calc a ^ 3 - a = a * (a - 1) * (a - 2) + 3 * a ^ 2 - 3 * a := by ring
      _ = a * (a - 1) * (a - 2) := by rw [h3]; ring
  constructor
  · rintro ⟨x, hedge, hfield⟩
    have hx012 : ∀ v : V, x v = 0 ∨ x v = 1 ∨ x v = 2 := by
      intro v
      have hv := hfield v
      rw [hpoly, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hv
      rcases hv with (h0 | h1) | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    let c : V → Fin 3 := fun v => if x v = 0 then 0 else if x v = 1 then 1 else 2
    have hc0 : ∀ v, x v = 0 → c v = 0 := fun v hv => by simp [c, hv]
    have hc1 : ∀ v, x v = 1 → c v = 1 := fun v hv => by simp [c, hv, h10]
    have hc2 : ∀ v, x v = 2 → c v = 2 := fun v hv => by simp [c, hv, h20, h21]
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro u v huv hcol
    have hxy : x u = x v := by
      rcases hx012 u with hu | hu | hu <;> rcases hx012 v with hv | hv | hv
      · rw [hu, hv]
      · rw [hc0 u hu, hc1 v hv] at hcol; contradiction
      · rw [hc0 u hu, hc2 v hv] at hcol; contradiction
      · rw [hc1 u hu, hc0 v hv] at hcol; contradiction
      · rw [hu, hv]
      · rw [hc1 u hu, hc2 v hv] at hcol; contradiction
      · rw [hc2 u hu, hc0 v hv] at hcol; contradiction
      · rw [hc2 u hu, hc1 v hv] at hcol; contradiction
      · rw [hu, hv]
    have he := hedge u v huv
    have he2 : (x u - x v - 1) * (x u - x v - 2) = 2 := by rw [hxy]; ring
    rw [he2] at he
    exact h20 he
  · rintro ⟨c⟩
    let x : V → K := fun v => if c v = 0 then 0 else if c v = 1 then 1 else 2
    have hc3 : ∀ v : V, c v = 0 ∨ c v = 1 ∨ c v = 2 := fun v => by omega
    have hx0 : ∀ v, c v = 0 → x v = 0 := fun v hv => by simp [x, hv]
    have hx1 : ∀ v, c v = 1 → x v = 1 := fun v hv => by simp [x, hv]
    have hx2 : ∀ v, c v = 2 → x v = 2 := fun v hv => by simp [x, hv]
    refine ⟨x, ?_, ?_⟩
    · intro u v huv
      have hne : c u ≠ c v := c.valid huv
      rcases hc3 u with hu | hu | hu <;> rcases hc3 v with hv | hv | hv
      · exact absurd (hu.trans hv.symm) hne
      · rw [hx0 u hu, hx1 v hv]
        calc ((0 : K) - 1 - 1) * (0 - 1 - 2) = 2 * 3 := by ring
          _ = 0 := by rw [h3, mul_zero]
      · rw [hx0 u hu, hx2 v hv]
        calc ((0 : K) - 2 - 1) * (0 - 2 - 2) = 3 * 4 := by ring
          _ = 0 := by rw [h3, zero_mul]
      · rw [hx1 u hu, hx0 v hv]; ring
      · exact absurd (hu.trans hv.symm) hne
      · rw [hx1 u hu, hx2 v hv]
        calc ((1 : K) - 2 - 1) * (1 - 2 - 2) = 2 * 3 := by ring
          _ = 0 := by rw [h3, mul_zero]
      · rw [hx2 u hu, hx0 v hv]; ring
      · rw [hx2 u hu, hx1 v hv]; ring
      · exact absurd (hu.trans hv.symm) hne
    · intro v
      rw [hpoly]
      rcases hc3 v with hv | hv | hv
      · rw [hx0 v hv]; ring
      · rw [hx1 v hv]; ring
      · rw [hx2 v hv]; ring
