import OMAStatements.S_mo_268216

open OMA.S_mo_268216

theorem OMA.solution : type_of% @OMA.S_mo_268216.main := by
  intro r s hr hs
  let G : SimpleGraph (Fin s × Fin r) :=
    { Adj := fun u v => u.1 ≠ v.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  let label : Fin s × Fin r ≃ Fin (r * s) :=
    { toFun := fun p =>
        ⟨p.1.val + s * p.2.val, by
          have h1 : p.1.val + 1 ≤ s := p.1.isLt
          have h2 : p.2.val + 1 ≤ r := p.2.isLt
          nlinarith⟩
      invFun := fun k =>
        (⟨k.val % s, Nat.mod_lt _ hs⟩,
         ⟨k.val / s, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (mul_comm r s))⟩)
      left_inv := fun ⟨i, j⟩ => by
        ext
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
        · simp [Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt i.isLt]
      right_inv := fun k => by
        ext
        simpa [add_comm, mul_comm] using Nat.div_add_mod' k.val s }
  refine ⟨G, label, ?_, ?_⟩
  · intro u v
    show u.1 ≠ v.1 ↔ (u.1.val + s * u.2.val) % s ≠ (v.1.val + s * v.2.val) % s
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt u.1.isLt, Nat.mod_eq_of_lt v.1.isLt]
    exact Fin.val_injective.ne_iff.symm
  · refine ⟨?_, ?_⟩
    · refine ⟨fun u v => if u.1 = v.1 then 1 else 0, ?_, ?_, ?_⟩
      · intro u v
        simp only [eq_comm]
      · intro u v huv
        have h : u.1 = v.1 := by simpa [G] using huv
        simp [h]
      · intro x
        have hsum : (∑ u : Fin s × Fin r, x u * ∑ v : Fin s × Fin r,
            (if u.1 = v.1 then (1 : ℝ) else 0) * x v) =
            ∑ i : Fin s, (∑ j : Fin r, x (i, j)) ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
          · simp
          · intro i' _ hi'
            simp [Ne.symm hi']
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [hsum, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r)))
          (f := fun j => x (i, j))
        simpa using hcs
    · intro t ht
      rcases ht with ⟨M, _, hM1, hMx⟩
      let i0 : Fin s := ⟨0, hs⟩
      let x : Fin s × Fin r → ℝ := fun u => if u.1 = i0 then 1 else 0
      have hquad := hMx x
      have hlhs : (∑ u : Fin s × Fin r, x u * ∑ v : Fin s × Fin r, M u v * x v) =
          (r : ℝ) ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i0]
        · simp only [x, ↓reduceIte, one_mul]
          have hinner : ∀ j : Fin r, (∑ v : Fin s × Fin r, M (i0, j) v *
              (if v.1 = i0 then (1 : ℝ) else 0)) = (r : ℝ) := by
            intro j
            rw [Fintype.sum_prod_type, Finset.sum_eq_single i0]
            · simp only [↓reduceIte, mul_one]
              have hrow : ∀ j' : Fin r, M (i0, j) (i0, j') = 1 := fun j' =>
                hM1 (i0, j) (i0, j') (by simp [G])
              simp [hrow]
            · intro i' _ hi'
              simp [hi']
            · intro hi
              exact absurd (Finset.mem_univ i0) hi
          simp_rw [hinner]
          simp [sq]
        · intro i _ hi
          simp [x, hi]
        · intro hi
          exact absurd (Finset.mem_univ i0) hi
      have hrhs : (∑ u : Fin s × Fin r, (x u) ^ 2) = (r : ℝ) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i0]
        · simp [x]
        · intro i _ hi
          simp [x, hi]
        · intro hi
          exact absurd (Finset.mem_univ i0) hi
      rw [hlhs, hrhs] at hquad
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      nlinarith
