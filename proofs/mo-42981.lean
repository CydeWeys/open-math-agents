import OMAStatements.S_mo_42981

theorem OMA.solution : type_of% @OMA.S_mo_42981.main := by
  intro G _ htors r hrefl hanti htrans hleft a b hab
  let x : G := a⁻¹ * b
  have h1x : r 1 x := by simpa [x] using hleft a⁻¹ a b hab
  have hpow : ∀ k : ℕ, 1 ≤ k → r x (x ^ k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · simpa using hrefl x
      · have hstep : r (x ^ (m + 1)) (x ^ (m + 2)) := by
          simpa [pow_succ] using hleft (x ^ (m + 1)) 1 x h1x
        exact htrans x (x ^ (m + 1)) (x ^ (m + 2)) (ih (by omega)) hstep
  obtain ⟨n, hn_pos, hn_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp (htors x)
  have hx1 : r x 1 := by
    rw [← hn_eq]
    exact hpow n hn_pos
  have heq : 1 = x := hanti 1 x h1x hx1
  dsimp [x] at heq
  exact eq_of_inv_mul_eq_one heq.symm
