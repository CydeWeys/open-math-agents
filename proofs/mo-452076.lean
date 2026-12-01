import OMAStatements.S_mo_452076

open ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_mo_452076.main := by
  intro n hn
  symm
  have hn0 : n ≠ 0 := by omega
  have hgcd_eq : ∀ k ∈ Finset.Icc 1 n,
      (OMA.S_mo_452076.a (Nat.gcd n k) : ℚ) / (k : ℚ) =
        ∑ d ∈ n.divisors, if d ∣ k then ((d : ℚ) * (moebius d : ℚ)) / (k : ℚ) else 0 := by
    intro k hk
    have hk0 : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have hdiv : (Nat.gcd n k).divisors = n.divisors.filter (fun d => d ∣ k) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff,
        hn0, hk0, and_self, not_false_eq_true, and_true]
    simp only [OMA.S_mo_452076.a, hdiv, Int.cast_sum, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  calc ∑ k ∈ Finset.Icc 1 n, (OMA.S_mo_452076.a (Nat.gcd n k) : ℚ) / (k : ℚ)
      = ∑ k ∈ Finset.Icc 1 n,
          ∑ d ∈ n.divisors, if d ∣ k then ((d : ℚ) * (moebius d : ℚ)) / (k : ℚ) else 0 :=
        Finset.sum_congr rfl hgcd_eq
    _ = ∑ d ∈ n.divisors, ∑ k ∈ Finset.Icc 1 n,
          if d ∣ k then ((d : ℚ) * (moebius d : ℚ)) / (k : ℚ) else 0 :=
        Finset.sum_comm
    _ = ∑ d ∈ n.divisors, (moebius d : ℚ) * OMA.S_mo_452076.H (n / d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        rw [← Finset.sum_filter]
        have hbij : ∑ i ∈ Finset.Icc 1 (n / d), (moebius d : ℚ) * ((1 : ℚ) / (i : ℚ)) =
            ∑ k ∈ (Finset.Icc 1 n).filter (fun k => d ∣ k),
              ((d : ℚ) * (moebius d : ℚ)) / (k : ℚ) := by
          refine Finset.sum_bij (fun i _ => d * i) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_Icc] at hi
            rw [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨?_, ?_⟩, dvd_mul_right d i⟩
            · exact Nat.mul_pos hd_pos hi.1
            · exact (Nat.mul_le_mul_left d hi.2).trans (Nat.mul_div_le n d)
          · intro i₁ _ i₂ _ h
            exact Nat.mul_left_cancel hd_pos h
          · intro k hk
            rw [Finset.mem_filter, Finset.mem_Icc] at hk
            rcases hk.2 with ⟨i, rfl⟩
            refine ⟨i, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
            · by_contra hi0
              have hi_eq : i = 0 := by omega
              subst hi_eq
              omega
            · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [mul_comm] using hk.1.2)
          · intro i hi
            rw [Finset.mem_Icc] at hi
            have hi_ne : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            push_cast
            field_simp [hd_ne, hi_ne]
        rw [← hbij, ← Finset.mul_sum]
        rfl
