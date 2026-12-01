import OMAStatements.S_mo_437455

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_437455.main := by
  rintro ⟨c, hc, H⟩
  obtain ⟨M, hM2, hMc⟩ : ∃ M : ℕ, 2 ≤ M ∧ 24 * c ≤ (M : ℝ) := by
    obtain ⟨M, hM⟩ := exists_nat_ge (max (2 : ℝ) (24 * c))
    exact ⟨M, by exact_mod_cast le_trans (le_max_left _ _) hM, le_trans (le_max_right _ _) hM⟩
  set n : ℕ := M ^ 3
  have hM_pos : (0 : ℝ) < M := by positivity
  have hn1 : 1 < n := by
    have : 2 ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hM2 3
    omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn1
  let f : Finset (Finset (Fin n)) := Finset.univ.powersetCard 2
  obtain ⟨g, hcov, hbound⟩ := H n hn1 (1 / 2) (by norm_num) (by norm_num) f
  have hrhs :
      (∑ A : Finset (Fin n),
        if (f ∩ A.powerset).card = 0 then (0 : ℝ)
        else (1 / 2 : ℝ) ^ A.card * (1 - (1 / 2 : ℝ)) ^ (n - A.card)) < 1 := by
    have hlt :
        (∑ A : Finset (Fin n),
          if (f ∩ A.powerset).card = 0 then (0 : ℝ)
          else (1 / 2 : ℝ) ^ A.card * (1 - (1 / 2 : ℝ)) ^ (n - A.card)) <
        ∑ _A : Finset (Fin n), (1 / 2 : ℝ) ^ n := by
      apply Finset.sum_lt_sum
      · intro A _
        split_ifs
        · positivity
        · have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
          have : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
          rw [this, ← pow_add, Nat.add_sub_of_le hle]
      · refine ⟨∅, Finset.mem_univ _, ?_⟩
        have hempty : f ∩ (∅ : Finset (Fin n)).powerset = ∅ := by
          ext B
          simp only [Finset.mem_inter, Finset.mem_powerset, Finset.subset_empty, f,
            Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨_, hB⟩ rfl
          simp at hB
        rw [hempty, Finset.card_empty, if_pos rfl]
        positivity
    calc
      (∑ A : Finset (Fin n),
        if (f ∩ A.powerset).card = 0 then (0 : ℝ)
        else (1 / 2 : ℝ) ^ A.card * (1 - (1 / 2 : ℝ)) ^ (n - A.card))
          < ∑ _A : Finset (Fin n), (1 / 2 : ℝ) ^ n := hlt
      _ = ((Finset.univ : Finset (Finset (Fin n))).card : ℝ) * (1 / 2 : ℝ) ^ n := by
          simp
      _ = 1 := by
          simp only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow,
            Nat.cast_ofNat]
          rw [← mul_pow]
          norm_num
  set u : ℝ := (1 / 2 : ℝ) / (c * Real.log (n : ℝ))
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hu_pos : 0 < u := div_pos (by norm_num) (mul_pos hc hlog_pos)
  have hu_ge : 1 / (6 * c * (M : ℝ)) ≤ u := by
    have hlog_le : Real.log (n : ℝ) ≤ 3 * (M : ℝ) := by
      have hcast : (n : ℝ) = (M : ℝ) ^ 3 := by push_cast [n]; rfl
      rw [hcast, Real.log_pow]
      have h1 : Real.log (M : ℝ) ≤ (M : ℝ) :=
        (Real.log_le_sub_one_of_pos hM_pos).trans (by linarith)
      norm_num at *
      linarith
    have hden_le : c * Real.log (n : ℝ) ≤ 3 * c * (M : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_le hc.le
      linarith
    have hden_pos : 0 < c * Real.log (n : ℝ) := mul_pos hc hlog_pos
    rw [show 1 / (6 * c * (M : ℝ)) = (1 / 2 : ℝ) / (3 * c * (M : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
  have hsum_lt : ∑ B ∈ g, u ^ B.card < 1 := hbound.trans_lt hrhs
  have hempty_g : (∅ : Finset (Fin n)) ∉ g := by
    intro hmem
    have hle : u ^ (∅ : Finset (Fin n)).card ≤ ∑ B ∈ g, u ^ B.card :=
      Finset.single_le_sum (fun B _ => pow_nonneg hu_pos.le B.card) hmem
    simp only [Finset.card_empty, pow_zero] at hle
    linarith
  let S : Finset (Fin n) := Finset.univ.filter (fun x => ({x} : Finset (Fin n)) ∈ g)
  let g1 : Finset (Finset (Fin n)) := S.image (fun x => ({x} : Finset (Fin n)))
  let g2 : Finset (Finset (Fin n)) := (Finset.univ \ S).powersetCard 2
  have hg1_sub : g1 ⊆ g := by
    intro B hB
    rw [Finset.mem_image] at hB
    rcases hB with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.1 hx).2
  have hg2_sub : g2 ⊆ g := by
    intro B hB
    rw [Finset.mem_powersetCard] at hB
    rcases hB with ⟨hB_sub, hB_card⟩
    have hBf : B ∈ f := Finset.mem_powersetCard.2 ⟨Finset.subset_univ B, hB_card⟩
    obtain ⟨B', hB'g, hB'sub⟩ := hcov B hBf
    have hB'le : B'.card ≤ 2 := hB_card ▸ Finset.card_le_card hB'sub
    have hB'ne0 : B'.card ≠ 0 := by
      intro hc0
      rw [Finset.card_eq_zero] at hc0
      subst hc0
      exact hempty_g hB'g
    have hB'ne1 : B'.card ≠ 1 := by
      intro hc1
      rw [Finset.card_eq_one] at hc1
      rcases hc1 with ⟨x, rfl⟩
      have hxB : x ∈ B := hB'sub (Finset.mem_singleton_self x)
      have hxnotS : x ∉ S := (Finset.mem_sdiff.1 (hB_sub hxB)).2
      exact hxnotS (Finset.mem_filter.2 ⟨Finset.mem_univ x, hB'g⟩)
    have hB'eq2 : B'.card = 2 := by omega
    have hEq : B' = B := Finset.eq_of_subset_of_card_le hB'sub (by omega)
    exact hEq ▸ hB'g
  have hdisj : Disjoint g1 g2 := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    rw [Finset.mem_image] at hB1
    rcases hB1 with ⟨x, _, rfl⟩
    rw [Finset.mem_powersetCard] at hB2
    have := hB2.2
    simp at this
  have hsum_split : (∑ B ∈ g1, u ^ B.card) + (∑ B ∈ g2, u ^ B.card) < 1 := by
    have hsub : g1 ∪ g2 ⊆ g := Finset.union_subset hg1_sub hg2_sub
    have h1 : ∑ B ∈ g1 ∪ g2, u ^ B.card ≤ ∑ B ∈ g, u ^ B.card :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun B _ _ => pow_nonneg hu_pos.le B.card)
    rw [Finset.sum_union hdisj] at h1
    linarith
  have hg1_sum : ∑ B ∈ g1, u ^ B.card = (S.card : ℝ) * u := by
    rw [Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)]
    simp [Finset.sum_const, nsmul_eq_mul]
  let m : ℕ := (Finset.univ \ S).card
  have hm_eq : m = n - S.card := by
    rw [show m = (Finset.univ \ S).card from rfl, Finset.card_sdiff]
    simp
  have hg2_sum : ∑ B ∈ g2, u ^ B.card = (m.choose 2 : ℝ) * u ^ 2 := by
    have hconst : ∀ B ∈ g2, u ^ B.card = u ^ 2 := fun B hB => by
      rw [(Finset.mem_powersetCard.1 hB).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast Finset.card_powersetCard 2 (Finset.univ \ S)
  rw [hg1_sum, hg2_sum] at hsum_split
  have hSu_lt : (S.card : ℝ) * u < 1 := by
    have : 0 ≤ (m.choose 2 : ℝ) * u ^ 2 := by positivity
    linarith
  have hS_lt : (S.card : ℝ) < 6 * c * (M : ℝ) := by
    have h1 : (S.card : ℝ) * (1 / (6 * c * (M : ℝ))) ≤ (S.card : ℝ) * u :=
      mul_le_mul_of_nonneg_left hu_ge (Nat.cast_nonneg _)
    have h6pos : 0 < 6 * c * (M : ℝ) := by positivity
    have h2 : (S.card : ℝ) * (1 / (6 * c * (M : ℝ))) < 1 := lt_of_le_of_lt h1 hSu_lt
    rwa [mul_one_div, div_lt_one h6pos] at h2
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  have hS_lt_half : (S.card : ℝ) < (M : ℝ) ^ 3 / 2 := by
    have h1 : 6 * c * (M : ℝ) ≤ (M : ℝ) ^ 2 / 4 := by nlinarith
    have h2 : (M : ℝ) ^ 2 / 4 ≤ (M : ℝ) ^ 3 / 2 := by nlinarith
    linarith
  have hm_gt : (M : ℝ) ^ 3 / 2 < (m : ℝ) := by
    have hScard_le : S.card ≤ n := by simpa using Finset.card_le_univ S
    have hcast : (m : ℝ) = (M : ℝ) ^ 3 - (S.card : ℝ) := by
      rw [hm_eq, Nat.cast_sub hScard_le]
      push_cast [n]
      rfl
    linarith
  have hm1_gt : (M : ℝ) ^ 3 / 4 < (m : ℝ) - 1 := by
    have hM2R : (4 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    have : (1 : ℝ) ≤ (M : ℝ) ^ 3 / 4 := by nlinarith
    linarith
  have hm_choose_ge : (M : ℝ) ^ 6 / 16 ≤ (m.choose 2 : ℝ) := by
    have h2ch : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have hm1_ge : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_gt
      simp at hm_gt
      nlinarith
    have h2chR : 2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      have := congrArg (Nat.cast : ℕ → ℝ) h2ch
      push_cast [Nat.cast_sub hm1_ge] at this
      exact this
    have hmul : (M : ℝ) ^ 3 / 2 * ((M : ℝ) ^ 3 / 4) ≤ (m : ℝ) * ((m : ℝ) - 1) :=
      mul_le_mul hm_gt.le hm1_gt.le (by positivity) (by positivity)
    linarith
  have hu2_ge : 1 / (36 * c ^ 2 * (M : ℝ) ^ 2) ≤ u ^ 2 := by
    have hsq : (1 / (6 * c * (M : ℝ))) ^ 2 ≤ u ^ 2 :=
      pow_le_pow_left₀ (by positivity) hu_ge 2
    linarith [show (1 / (6 * c * (M : ℝ))) ^ 2 = 1 / (36 * c ^ 2 * (M : ℝ) ^ 2) by ring]
  have hprod_ge : 1 ≤ (m.choose 2 : ℝ) * u ^ 2 := by
    have h1 : (M : ℝ) ^ 6 / 16 * (1 / (36 * c ^ 2 * (M : ℝ) ^ 2)) ≤ (m.choose 2 : ℝ) * u ^ 2 :=
      mul_le_mul hm_choose_ge hu2_ge (by positivity) (by positivity)
    have h2 : (M : ℝ) ^ 6 / 16 * (1 / (36 * c ^ 2 * (M : ℝ) ^ 2)) =
        (M : ℝ) ^ 4 / (576 * c ^ 2) := by
      field_simp
      ring
    have h3 : 576 * c ^ 2 ≤ (M : ℝ) ^ 4 := by
      have hsq : (24 * c) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hMc 2
      have hM24 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 4 := by nlinarith
      linarith
    have h4 : 1 ≤ (M : ℝ) ^ 4 / (576 * c ^ 2) := (one_le_div (by positivity)).2 h3
    linarith
  have hSu_nonneg : 0 ≤ (S.card : ℝ) * u := by positivity
  linarith
