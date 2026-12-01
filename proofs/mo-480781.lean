import OMAStatements.S_mo_480781

open OMA.S_mo_480781

private lemma h_nsmul (n : ℕ) (x : H ℤ) :
    n • x = (n * x.1, n * x.2.1, n * x.2.2) := by
  change (n • x.1, n • x.2.1, n • x.2.2) = _
  simp

private lemma h_zsmul (n : ℤ) (x : H ℤ) :
    n • x = (n * x.1, n * x.2.1, n * x.2.2) := by
  change (n • x.1, n • x.2.1, n • x.2.2) = _
  simp

private lemma bch_pow_nat (x : H ℤ) : ∀ n : ℕ, x ^ n = n • x
  | 0 => by simp; rfl
  | n + 1 => by
    rw [pow_succ, bch_pow_nat x n]
    change bch (n • x) x = (n + 1) • x
    rw [h_nsmul, h_nsmul]
    simp only [bch, Nat.cast_add, Nat.cast_one]
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring

private lemma bch_zpow (n : ℤ) (x : H ℤ) : x ^ n = n • x := by
  cases n with
  | ofNat m => simpa using bch_pow_nat x m
  | negSucc m =>
    rw [zpow_negSucc, bch_pow_nat x (m + 1)]
    change -((m + 1 : ℕ) • x) = Int.negSucc m • x
    rw [h_nsmul, h_zsmul]
    change (-(↑(m + 1) * x.1), -(↑(m + 1) * x.2.1), -(↑(m + 1) * x.2.2)) = _
    rw [Int.negSucc_eq]
    push_cast
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_480781.main := by
  refine ⟨⟨bch_zpow, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    rw [bch_zpow, bch_zpow, bch_zpow, h_zsmul, h_zsmul, h_zsmul]
    change bch (bch (x.1 * (vec (1:ℤ) 0 0).1, x.1 * (vec (1:ℤ) 0 0).2.1, x.1 * (vec (1:ℤ) 0 0).2.2)
      (x.2.1 * (vec (0:ℤ) 1 0).1, x.2.1 * (vec (0:ℤ) 1 0).2.1, x.2.1 * (vec (0:ℤ) 1 0).2.2))
      ((x.2.2 - x.1 * x.2.1) * (vec (0:ℤ) 0 1).1, (x.2.2 - x.1 * x.2.1) * (vec (0:ℤ) 0 1).2.1,
        (x.2.2 - x.1 * x.2.1) * (vec (0:ℤ) 0 1).2.2) = x
    simp only [bch, vec]
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring
  · intro x y z
    change (0, 0, 2 * (x.1 * 0 - x.2.1 * 0)) = (0, 0, 0)
    simp
  · intro x y
    change (2 : ℤ) • (bch x y - x - y) = bracket x y
    rw [h_zsmul]
    change (2 * ((bch x y).1 - x.1 - y.1), 2 * ((bch x y).2.1 - x.2.1 - y.2.1),
      2 * ((bch x y).2.2 - x.2.2 - y.2.2)) = (0, 0, 2 * (x.1 * y.2.1 - x.2.1 * y.1))
    simp only [bch]
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring
  · intro p hp hp2
    let _ : LieRing (ZMod (p^3)) := LieRing.ofAssociativeRing
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨v1, v2, v3⟩, hv⟩
      have h2 : (2 : ℤ) = (p : ℤ) * v3 := by
        have h := congrArg (fun u : H ℤ => u.2.2) hv
        change (2 : ℤ) = (p : ℤ) * v3 at h
        exact h
      have hpz : (2 : ℤ) < p := by exact_mod_cast hp2
      rcases le_or_gt v3 0 with hv3 | hv3
      · nlinarith
      · have : (1 : ℤ) ≤ v3 := by omega
        nlinarith
    · intro A _ _ ψ hψ
      let u : H (ZMod p) := (1, 0, 0)
      let v : H (ZMod p) := (0, 1, 0)
      have huv : ⁅u, v⁆ = (0, 0, 2) := by
        change bracket u v = (0, 0, 2)
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · simp [bracket, u, v]
      have hlie : ⁅ψ u, ψ v⁆ ≠ 0 := by
        rw [← ψ.map_lie, huv]
        exact hψ
      by_contra hrank
      rw [not_le] at hrank
      have hli : ¬ LinearIndependent (ZMod p) ![ψ u, ψ v] := by
        intro h
        have hc := h.cardinal_le_rank
        simp only [Cardinal.mk_fintype, Fintype.card_fin] at hc
        exact absurd (lt_of_le_of_lt hc hrank) (lt_irrefl _)
      rw [Fintype.not_linearIndependent_iff] at hli
      obtain ⟨c, hc0, hcne⟩ := hli
      rw [Fin.sum_univ_two] at hc0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc0
      by_cases h0 : c 0 = 0
      · have hc1 : c 1 ≠ 0 := by
          obtain ⟨i, hi⟩ := hcne
          fin_cases i
          · exact absurd h0 hi
          · exact hi
        rw [h0, zero_smul, zero_add] at hc0
        have hv0 : ψ v = 0 := by
          calc ψ v = ((c 1)⁻¹ * c 1) • ψ v := by rw [inv_mul_cancel₀ hc1, one_smul]
            _ = (c 1)⁻¹ • (c 1 • ψ v) := by rw [smul_smul]
            _ = 0 := by rw [hc0, smul_zero]
        rw [hv0, lie_zero] at hlie
        exact hlie rfl
      · have ha : ψ u = (-((c 0)⁻¹ * c 1)) • ψ v := by
          have h1 : c 0 • ψ u = -(c 1 • ψ v) := eq_neg_of_add_eq_zero_left hc0
          calc ψ u = ((c 0)⁻¹ * c 0) • ψ u := by rw [inv_mul_cancel₀ h0, one_smul]
            _ = (c 0)⁻¹ • (c 0 • ψ u) := by rw [smul_smul]
            _ = (c 0)⁻¹ • -(c 1 • ψ v) := by rw [h1]
            _ = (-((c 0)⁻¹ * c 1)) • ψ v := by rw [smul_neg, neg_smul, smul_smul]
        rw [ha, smul_lie, lie_self, smul_zero] at hlie
        exact hlie rfl
    · refine ⟨{
        toFun := fun x => (x.1 : ZMod (p^3))
        map_add' := fun x y => by
          change ((x.1 + y.1 : ℤ) : ZMod (p^3)) = (x.1 : ZMod (p^3)) + (y.1 : ZMod (p^3))
          push_cast; rfl
        map_smul' := fun r x => by
          change ((r * x.1 : ℤ) : ZMod (p^3)) = r • (x.1 : ZMod (p^3))
          simp [zsmul_eq_mul]
        map_lie' := fun {x y} => by
          change ((bracket x y).1 : ZMod (p^3)) =
            (x.1 : ZMod (p^3)) * (y.1 : ZMod (p^3)) - (y.1 : ZMod (p^3)) * (x.1 : ZMod (p^3))
          simp [bracket, mul_comm]
      }, ?_, ?_, ?_⟩
      · change (((p • ((p : ℤ), (0 : ℤ), (2 : ℤ))).1 : ℤ) : ZMod (p^3)) ≠ 0
        simp only [Prod.smul_mk, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
        have : NeZero (p^3) := ⟨pow_ne_zero 3 (by omega)⟩
        rw [← Nat.cast_mul, ne_eq, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have hpos : 0 < p * p := Nat.mul_pos (by omega) (by omega)
        have hle := Nat.le_of_dvd hpos hdvd
        have hlt : p * p < p ^ 3 := by
          calc p * p = p ^ 2 * 1 := by ring
            _ < p ^ 2 * p := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
            _ = p ^ 3 := by ring
        omega
      · exact Nat.card_zmod (p^3)
      · rw [Nat.card_zmod (p^3)]
        exact Nat.pow_lt_pow_right (by omega) (by omega)
