import OMAStatements.S_mo_70812

theorem OMA.solution : type_of% @OMA.S_mo_70812.main := by
  intro f
  let s1 : ((p : ℕ × ℕ) × ↥(Finset.range ((p.2 + p.1) / 2 + 1))) ≃
      {x : ℕ × ℕ × ℕ // 2 * x.2.2 ≤ x.1 + x.2.1} :=
    { toFun := fun q => ⟨(q.1.1, q.1.2, q.2.1), by
        have h := Finset.mem_range.1 q.2.2
        dsimp only
        omega⟩
      invFun := fun x => ⟨(x.1.1, x.1.2.1), ⟨x.1.2.2, Finset.mem_range.2 (by
        have h := x.2
        omega)⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
  let s2 : ((p : ℕ × ℕ) × ↥(Finset.range (2 * p.2 + p.1 + 1))) ≃
      {y : ℕ × ℕ × ℕ // y.2.2 ≤ 2 * y.2.1 + y.1} :=
    { toFun := fun q => ⟨(q.1.1, q.1.2, q.2.1), by
        have h := Finset.mem_range.1 q.2.2
        dsimp only
        omega⟩
      invFun := fun y => ⟨(y.1.1, y.1.2.1), ⟨y.1.2.2, Finset.mem_range.2 (by
        have h := y.2
        omega)⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
  let e : {x : ℕ × ℕ × ℕ // 2 * x.2.2 ≤ x.1 + x.2.1} ≃
      {y : ℕ × ℕ × ℕ // y.2.2 ≤ 2 * y.2.1 + y.1} :=
    { toFun := fun x => ⟨(x.1.1 + x.1.2.1 - 2 * x.1.2.2, x.1.2.2, x.1.1), by
        have h := x.2
        dsimp only
        omega⟩
      invFun := fun y => ⟨(y.1.2.2, 2 * y.1.2.1 + y.1.1 - y.1.2.2, y.1.2.1), by
        have h := y.2
        dsimp only
        omega⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (Prod.ext (by
        have h := x.2
        dsimp only
        omega) rfl))
      right_inv := fun y => Subtype.ext (Prod.ext (by
        have h := y.2
        dsimp only
        omega) (Prod.ext rfl rfl)) }
  have lhs_eq :
      (∑' n : ℕ, ∑' m : ℕ, ∑ μ ∈ Finset.range ((m + n) / 2 + 1), f n m μ (n + m - 2 * μ)) =
        ∑' x : {x : ℕ × ℕ × ℕ // 2 * x.2.2 ≤ x.1 + x.2.1},
          f x.1.1 x.1.2.1 x.1.2.2 (x.1.1 + x.1.2.1 - 2 * x.1.2.2) := by
    rw [← ENNReal.tsum_prod]
    have h1 : (∑' p : ℕ × ℕ, ∑ μ ∈ Finset.range ((p.2 + p.1) / 2 + 1), f p.1 p.2 μ (p.1 + p.2 - 2 * μ)) =
        ∑' p : ℕ × ℕ, ∑' μ : ↥(Finset.range ((p.2 + p.1) / 2 + 1)),
          f p.1 p.2 μ.1 (p.1 + p.2 - 2 * μ.1) := by
      refine tsum_congr fun p => ?_
      rw [← Finset.sum_coe_sort (Finset.range ((p.2 + p.1) / 2 + 1)),
        tsum_eq_sum (s := Finset.univ) (fun b hb => (hb (Finset.mem_univ b)).elim)]
    rw [h1, ← ENNReal.tsum_sigma' (f := fun q : (p : ℕ × ℕ) × ↥(Finset.range ((p.2 + p.1) / 2 + 1)) =>
      f q.1.1 q.1.2 q.2.1 (q.1.1 + q.1.2 - 2 * q.2.1))]
    exact Equiv.tsum_eq s1 (fun x : {x : ℕ × ℕ × ℕ // 2 * x.2.2 ≤ x.1 + x.2.1} =>
      f x.1.1 x.1.2.1 x.1.2.2 (x.1.1 + x.1.2.1 - 2 * x.1.2.2))
  have rhs_eq :
      (∑' l : ℕ, ∑' μ : ℕ, ∑ n ∈ Finset.range (2 * μ + l + 1), f n (2 * μ + l - n) μ l) =
        ∑' y : {y : ℕ × ℕ × ℕ // y.2.2 ≤ 2 * y.2.1 + y.1},
          f y.1.2.2 (2 * y.1.2.1 + y.1.1 - y.1.2.2) y.1.2.1 y.1.1 := by
    rw [← ENNReal.tsum_prod]
    have h2 : (∑' p : ℕ × ℕ, ∑ n ∈ Finset.range (2 * p.2 + p.1 + 1), f n (2 * p.2 + p.1 - n) p.2 p.1) =
        ∑' p : ℕ × ℕ, ∑' n : ↥(Finset.range (2 * p.2 + p.1 + 1)),
          f n.1 (2 * p.2 + p.1 - n.1) p.2 p.1 := by
      refine tsum_congr fun p => ?_
      rw [← Finset.sum_coe_sort (Finset.range (2 * p.2 + p.1 + 1)),
        tsum_eq_sum (s := Finset.univ) (fun b hb => (hb (Finset.mem_univ b)).elim)]
    rw [h2, ← ENNReal.tsum_sigma' (f := fun q : (p : ℕ × ℕ) × ↥(Finset.range (2 * p.2 + p.1 + 1)) =>
      f q.2.1 (2 * q.1.2 + q.1.1 - q.2.1) q.1.2 q.1.1)]
    exact Equiv.tsum_eq s2 (fun y : {y : ℕ × ℕ × ℕ // y.2.2 ≤ 2 * y.2.1 + y.1} =>
      f y.1.2.2 (2 * y.1.2.1 + y.1.1 - y.1.2.2) y.1.2.1 y.1.1)
  rw [lhs_eq, rhs_eq, ← Equiv.tsum_eq e]
  refine tsum_congr fun x => ?_
  have h := x.2
  dsimp [e] at h ⊢
  have hm : 2 * x.1.2.2 + (x.1.1 + x.1.2.1 - 2 * x.1.2.2) - x.1.1 = x.1.2.1 := by omega
  rw [hm]
