import OMAStatements.S_mo_285791

open scoped BigOperators

private lemma antitone_tail_block_sum {d M K s r : ℕ} (hs : 0 < s) (hK : 0 < K)
    (hMd : M < d) (hr : d ≤ M + r * s) {f : Fin d → ℝ}
    (hf_anti : Antitone f) (hf_nonneg : ∀ i, 0 ≤ f i)
    (hf_M : f ⟨M, hMd⟩ ≤ 1 / ((K : ℝ) * (s : ℝ))) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => M ≤ i.1),
      (f ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ - f i) ≤ 1 / (K : ℝ) := by
  let u : ℕ → ℝ := fun k => if hk : M + k * s < d then f ⟨M + k * s, hk⟩ else 0
  have hu_anti : ∀ k, u (k + 1) ≤ u k := by
    intro k
    dsimp only [u]
    split_ifs with h1 h2 h2
    · exact hf_anti (Fin.mk_le_mk.2 (by nlinarith))
    · exfalso; apply h2; nlinarith
    · exact hf_nonneg _
    · exact le_rfl
  have hterm : ∀ i : Fin d, M ≤ i.1 →
      f ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ - f i ≤
        u ((i.1 - M) / s) - u ((i.1 - M) / s + 1) := by
    intro i hi
    set k := (i.1 - M) / s
    set j := (i.1 - M) % s
    have hkj : k * s + j = i.1 - M := by
      have := Nat.div_add_mod (i.1 - M) s
      rw [Nat.mul_comm] at this
      exact this
    have hMks_le : M + k * s ≤ i.1 := by omega
    have hMks_lt : M + k * s < d := lt_of_le_of_lt hMks_le i.isLt
    have hmin : (⟨min (d - 1) (M + k * s), by omega⟩ : Fin d) = ⟨M + k * s, hMks_lt⟩ := by
      ext; dsimp; omega
    rw [hmin]
    have huk : u k = f ⟨M + k * s, hMks_lt⟩ := dif_pos hMks_lt
    have huk1 : u (k + 1) ≤ f i := by
      dsimp only [u]
      split_ifs with hk1
      · apply hf_anti
        change i.1 ≤ M + (k + 1) * s
        have : (k + 1) * s = k * s + s := by ring
        have hj_lt : j < s := Nat.mod_lt _ hs
        omega
      · exact hf_nonneg i
    linarith only [huk, huk1]
  let S_tail : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => M ≤ i.1)
  let ψ : Fin d → Fin r × Fin s := fun i =>
    (⟨min (r - 1) ((i.1 - M) / s), by
      have : 0 < r := by
        by_contra hr0
        have hr_eq : r = 0 := by omega
        rw [hr_eq, zero_mul, add_zero] at hr
        omega
      omega⟩,
     ⟨(i.1 - M) % s, Nat.mod_lt _ hs⟩)
  have hψ_fst : ∀ i ∈ S_tail, (ψ i).1.1 = (i.1 - M) / s := by
    intro i hi
    have hiM : M ≤ i.1 := (Finset.mem_filter.1 hi).2
    have hdiv_lt : (i.1 - M) / s < r := by
      by_contra hge
      have hle : r ≤ (i.1 - M) / s := le_of_not_gt hge
      have hmul : r * s ≤ ((i.1 - M) / s) * s := Nat.mul_le_mul_right s hle
      have hdm : ((i.1 - M) / s) * s ≤ i.1 - M := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le (i.1 - M) s
      have hi_lt : i.1 < d := i.isLt
      omega
    dsimp only [ψ]
    omega
  have hψ_inj : Set.InjOn ψ S_tail := by
    intro a ha b hb hab
    have haM : M ≤ a.1 := (Finset.mem_filter.1 ha).2
    have hbM : M ≤ b.1 := (Finset.mem_filter.1 hb).2
    have hfst : (a.1 - M) / s = (b.1 - M) / s := by
      have h1 := hψ_fst a ha
      have h2 := hψ_fst b hb
      have h3 : (ψ a).1.1 = (ψ b).1.1 := congrArg (fun x => x.1.1) hab
      omega
    have hsnd : (a.1 - M) % s = (b.1 - M) % s := congrArg (fun x => x.2.1) hab
    have hda := Nat.div_add_mod (a.1 - M) s
    have hdb := Nat.div_add_mod (b.1 - M) s
    ext
    calc
      a.1 = M + (a.1 - M) := by omega
      _ = M + (s * ((a.1 - M) / s) + (a.1 - M) % s) := by rw [hda]
      _ = M + (s * ((b.1 - M) / s) + (b.1 - M) % s) := by rw [hfst, hsnd]
      _ = M + (b.1 - M) := by rw [hdb]
      _ = b.1 := by omega
  calc
    ∑ i ∈ S_tail, (f ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ - f i)
      ≤ ∑ i ∈ S_tail, (u ((i.1 - M) / s) - u ((i.1 - M) / s + 1)) := by
          apply Finset.sum_le_sum
          intro i hi
          exact hterm i (Finset.mem_filter.1 hi).2
    _ = ∑ i ∈ S_tail, (u (ψ i).1.1 - u ((ψ i).1.1 + 1)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hψ_fst i hi]
    _ = ∑ x ∈ S_tail.image ψ, (u x.1.1 - u (x.1.1 + 1)) := by
          symm
          exact Finset.sum_image (fun a ha b hb hab => hψ_inj ha hb hab)
    _ ≤ ∑ x : Fin r × Fin s, (u x.1.1 - u (x.1.1 + 1)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro x _ _
          linarith only [hu_anti x.1.1]
    _ = (s : ℝ) * ∑ k : Fin r, (u k.1 - u (k.1 + 1)) := by
          rw [Fintype.sum_prod_type]
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
    _ = (s : ℝ) * ∑ k ∈ Finset.range r, (u k - u (k + 1)) := by
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun k => u k - u (k + 1)) r
    _ = (s : ℝ) * (u 0 - u r) := by
          rw [Finset.sum_range_sub' u r]
    _ = (s : ℝ) * f ⟨M, hMd⟩ := by
          have hu0 : u 0 = f ⟨M, hMd⟩ := by
            have h0 : M + 0 * s < d := by omega
            dsimp only [u]
            rw [dif_pos h0]
            congr 1
            ext
            simp
          have hur : u r = 0 := by
            dsimp only [u]
            exact dif_neg (by omega)
          rw [hu0, hur, sub_zero]
    _ ≤ (s : ℝ) * (1 / ((K : ℝ) * (s : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hf_M (by positivity)
    _ = 1 / (K : ℝ) := by
          have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          field_simp

private lemma floor_mul_eq_imp_abs_sub_le {x y : ℝ} {B : ℕ} (hB : 0 < B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hfl : ⌊x * (B : ℝ)⌋₊ = ⌊y * (B : ℝ)⌋₊) :
    |x - y| ≤ 1 / (B : ℝ) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hB
  set n := ⌊x * (B : ℝ)⌋₊
  have hx1 : (n : ℝ) ≤ x * (B : ℝ) := Nat.floor_le (by positivity)
  have hx2 : x * (B : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hy1 : (n : ℝ) ≤ y * (B : ℝ) := by
    rw [hfl]
    exact Nat.floor_le (by positivity)
  have hy2 : y * (B : ℝ) < (n : ℝ) + 1 := by
    rw [hfl]
    exact Nat.lt_floor_add_one _
  have hmul : |x - y| * (B : ℝ) ≤ 1 := by
    rw [← abs_of_pos hB_pos, ← abs_mul, sub_mul]
    rw [abs_le]
    constructor <;> linarith only [hx1, hx2, hy1, hy2]
  exact (le_div_iff₀ hB_pos).2 hmul

theorem OMA.solution : type_of% @OMA.S_mo_285791.main := by
  intro ε hε ⟨t, ht, hD⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (max (16 / ε) 1)
  have hK_eps : 16 / ε ≤ (K : ℝ) := le_trans (le_max_left _ _) hK
  have hK_one_real : (1 : ℝ) ≤ (K : ℝ) := le_trans (le_max_right _ _) hK
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le zero_lt_one hK_one_real
    exact Nat.cast_pos.1 this
  let C : ℝ := 16 / ε + 3
  have hC_pos : 0 < C := by positivity
  let α : ℝ := t / (((K : ℝ) + 2) * 8)
  have hα_pos : 0 < α := by positivity
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (max (120 * 16 * C / α ^ 5 + 1) ((K : ℝ) + 2))
  have hm₀_bound : 120 * 16 * C / α ^ 5 < (m₀ : ℝ) := by
    have h1 := le_trans (le_max_left _ _) hm₀
    linarith only [h1]
  have hm₀_K2 : K + 2 ≤ m₀ := by
    have h1 : ((K + 2 : ℕ) : ℝ) ≤ (m₀ : ℝ) := by
      push_cast
      exact le_trans (le_max_right _ _) hm₀
    exact Nat.cast_le.1 h1
  have hm₀_ge2 : 2 ≤ m₀ := by omega
  obtain ⟨d, N, p, hd_ge, hN_exp, hp_props, hp_sep⟩ := hD (m₀ ^ 4)
  let s : ℕ := d.sqrt
  let m : ℕ := s.sqrt
  let M : ℕ := K * s
  let r : ℕ := (d - M) / s + 1
  let B : ℕ := Nat.ceil (16 * (d : ℝ) / ε) + 1
  have hs_ge_m0sq : m₀ ^ 2 ≤ s := by
    rw [Nat.le_sqrt]
    calc
      m₀ ^ 2 * m₀ ^ 2 = m₀ ^ 4 := by ring
      _ ≤ d := hd_ge
  have hm_ge_m0 : m₀ ≤ m := by
    rw [Nat.le_sqrt]
    calc
      m₀ * m₀ = m₀ ^ 2 := by ring
      _ ≤ s := hs_ge_m0sq
  have hm_ge2 : 2 ≤ m := le_trans hm₀_ge2 hm_ge_m0
  have hm_ge_K2 : K + 2 ≤ m := le_trans hm₀_K2 hm_ge_m0
  have hm_sq_le_s : m ^ 2 ≤ s := by
    calc
      m ^ 2 = m * m := by ring
      _ ≤ s := Nat.sqrt_le s
  have hs_lt_m1sq : s < (m + 1) ^ 2 := Nat.sqrt_lt'.1 (Nat.lt_succ_self m)
  have hs_sq_le_d : s ^ 2 ≤ d := by
    calc
      s ^ 2 = s * s := by ring
      _ ≤ d := Nat.sqrt_le d
  have hd_lt_s1sq : d < (s + 1) ^ 2 := Nat.sqrt_lt'.1 (Nat.lt_succ_self s)
  have hm4_le_d : m ^ 4 ≤ d := by
    calc
      m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ ≤ s ^ 2 := Nat.pow_le_pow_left hm_sq_le_s 2
      _ ≤ d := hs_sq_le_d
  have hd_lt_m1_4 : d < (m + 1) ^ 4 := by
    calc
      d < (s + 1) ^ 2 := hd_lt_s1sq
      _ ≤ ((m + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hs_lt_m1sq 2
      _ = (m + 1) ^ 4 := by ring
  have hs_pos : 0 < s := by nlinarith only [hm_sq_le_s, hm_ge2]
  have hK_lt_s : K < s := by
    have : m ≤ m ^ 2 := by nlinarith only [hm_ge2]
    omega
  have hM_lt_d : M < d := by
    have h1 : K * s < s * s := Nat.mul_lt_mul_of_pos_right hK_lt_s hs_pos
    have h2 : s * s = s ^ 2 := by ring
    omega
  have hr_ge : d ≤ M + r * s := by
    have hdiv := Nat.div_add_mod (d - M) s
    have hmod := Nat.mod_lt (d - M) hs_pos
    have hmul : r * s = s * ((d - M) / s) + s := by
      dsimp only [r]
      ring
    omega
  have hr_le : r ≤ (m + 1) ^ 2 + 2 := by
    have hd_le_ss2 : d ≤ s * (s + 2) := by
      have : (s + 1) ^ 2 = s * (s + 2) + 1 := by ring
      omega
    have hdiv_le : (d - M) / s ≤ s + 2 := by
      calc
        (d - M) / s ≤ d / s := Nat.div_le_div_right (Nat.sub_le d M)
        _ ≤ (s * (s + 2)) / s := Nat.div_le_div_right hd_le_ss2
        _ = s + 2 := Nat.mul_div_cancel_left (s + 2) hs_pos
    dsimp only [r]
    omega
  have hB_pos : 0 < B := Nat.succ_pos _
  have hB_ge : 16 * (d : ℝ) / ε ≤ (B : ℝ) := by
    have hceil : 16 * (d : ℝ) / ε ≤ (Nat.ceil (16 * (d : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have hB_eq : (B : ℝ) = (Nat.ceil (16 * (d : ℝ) / ε) : ℝ) + 1 := by simp [B]
    linarith only [hceil, hB_eq]
  have hB1_lt_exp : (B + 1 : ℝ) < Real.exp (α * (m : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hm0_le_m : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm_ge_m0
    have hceil_lt : (Nat.ceil (16 * (d : ℝ) / ε) : ℝ) < 16 * (d : ℝ) / ε + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hB1_lt_Cd : (B + 1 : ℝ) < C * (d : ℝ) := by
      have hB_cast : (B + 1 : ℝ) = (Nat.ceil (16 * (d : ℝ) / ε) : ℝ) + 2 := by
        simp [B]; ring
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      have hC_eq : C * (d : ℝ) = 16 * (d : ℝ) / ε + 3 * (d : ℝ) := by
        dsimp only [C]; ring
      linarith only [hB_cast, hceil_lt, hd_ge1, hC_eq]
    have hd_real_le : (d : ℝ) ≤ ((m : ℝ) + 1) ^ 4 := by
      exact_mod_cast (le_of_lt hd_lt_m1_4)
    have hm1_4 : ((m : ℝ) + 1) ^ 4 ≤ 16 * (m : ℝ) ^ 4 := by
      have h2m : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith only [hm_ge1]
      calc
        ((m : ℝ) + 1) ^ 4 ≤ (2 * (m : ℝ)) ^ 4 := by gcongr
        _ = 16 * (m : ℝ) ^ 4 := by ring
    have hpoly_lt : 16 * C * (m : ℝ) ^ 4 < (α * (m : ℝ)) ^ 5 / (Nat.factorial 5 : ℝ) := by
      have hfact : (Nat.factorial 5 : ℝ) = 120 := by norm_num
      have h5 : (120 : ℝ) * 16 * C < α ^ 5 * (m : ℝ) := by
        have hlt : 120 * 16 * C / α ^ 5 < (m : ℝ) := lt_of_lt_of_le hm₀_bound hm0_le_m
        simpa only [mul_comm] using (div_lt_iff₀ (pow_pos hα_pos 5)).1 hlt
      have hm4_pos : (0 : ℝ) < (m : ℝ) ^ 4 := pow_pos hm_pos 4
      rw [hfact, lt_div_iff₀ (by norm_num : (0 : ℝ) < 120)]
      calc
        16 * C * (m : ℝ) ^ 4 * 120 = (120 * 16 * C) * (m : ℝ) ^ 4 := by ring
        _ < (α ^ 5 * (m : ℝ)) * (m : ℝ) ^ 4 := mul_lt_mul_of_pos_right h5 hm4_pos
        _ = (α * (m : ℝ)) ^ 5 := by ring
    have hexp := Real.pow_div_factorial_le_exp (α * (m : ℝ)) (by positivity) 5
    calc
      (B + 1 : ℝ) < C * (d : ℝ) := hB1_lt_Cd
      _ ≤ C * ((m : ℝ) + 1) ^ 4 := mul_le_mul_of_nonneg_left hd_real_le hC_pos.le
      _ ≤ C * (16 * (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hm1_4 hC_pos.le
      _ = 16 * C * (m : ℝ) ^ 4 := by ring
      _ < (α * (m : ℝ)) ^ 5 / (Nat.factorial 5 : ℝ) := hpoly_lt
      _ ≤ Real.exp (α * (m : ℝ)) := hexp
  have hexp_bound : α * (m : ℝ) * ((M + r : ℕ) : ℝ) < t * (d : ℝ) := by
    have hMr_nat : M + r ≤ (K + 1) * (m + 1) ^ 2 + 2 := by
      have hM_le : M ≤ K * (m + 1) ^ 2 := Nat.mul_le_mul_left K (le_of_lt hs_lt_m1sq)
      dsimp only [M] at hM_le ⊢
      linarith only [hM_le, hr_le]
    have hMr_real : ((M + r : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 + 2 := by
      exact_mod_cast hMr_nat
    have hm_ge2_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    have hK_ge1_real : (1 : ℝ) ≤ (K : ℝ) := hK_one_real
    have hm1_sq : ((m : ℝ) + 1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith only [hm_ge2_real]
    have hMr_lt : ((M + r : ℕ) : ℝ) < ((K : ℝ) + 2) * 8 * (m : ℝ) ^ 3 := by
      have h1 : ((K : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 + 2 ≤
          ((K : ℝ) + 1) * (4 * (m : ℝ) ^ 2) + 2 := by
        nlinarith only [hm1_sq, hK_ge1_real]
      have h2 : ((K : ℝ) + 1) * (4 * (m : ℝ) ^ 2) + 2 ≤ (4 * (K : ℝ) + 5) * (m : ℝ) ^ 2 := by
        nlinarith only [hm_ge2_real]
      have h3 : (4 * (K : ℝ) + 5) * (m : ℝ) ^ 2 < ((K : ℝ) + 2) * 8 * (m : ℝ) ^ 3 := by
        have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by nlinarith only [hm_ge2_real]
        have hk_m : 4 * (K : ℝ) + 5 < ((K : ℝ) + 2) * 8 * (m : ℝ) := by
          nlinarith only [hm_ge2_real, hK_ge1_real]
        calc
          (4 * (K : ℝ) + 5) * (m : ℝ) ^ 2 < (((K : ℝ) + 2) * 8 * (m : ℝ)) * (m : ℝ) ^ 2 :=
            mul_lt_mul_of_pos_right hk_m hm2_pos
          _ = ((K : ℝ) + 2) * 8 * (m : ℝ) ^ 3 := by ring
      linarith only [hMr_real, h1, h2, h3]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_ge2_real]
    have hm4_le_d_real : (m : ℝ) ^ 4 ≤ (d : ℝ) := by exact_mod_cast hm4_le_d
    have h_mMr : (m : ℝ) * ((M + r : ℕ) : ℝ) < ((K : ℝ) + 2) * 8 * (m : ℝ) ^ 4 := by
      calc
        (m : ℝ) * ((M + r : ℕ) : ℝ) < (m : ℝ) * (((K : ℝ) + 2) * 8 * (m : ℝ) ^ 3) :=
          mul_lt_mul_of_pos_left hMr_lt hm_pos
        _ = ((K : ℝ) + 2) * 8 * (m : ℝ) ^ 4 := by ring
    have hK2_pos : (0 : ℝ) < ((K : ℝ) + 2) * 8 := by positivity
    dsimp only [α]
    calc
      t / (((K : ℝ) + 2) * 8) * (m : ℝ) * ((M + r : ℕ) : ℝ)
        = t * ((m : ℝ) * ((M + r : ℕ) : ℝ)) / (((K : ℝ) + 2) * 8) := by ring
      _ < t * (((K : ℝ) + 2) * 8 * (m : ℝ) ^ 4) / (((K : ℝ) + 2) * 8) := by
          apply div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h_mMr ht) hK2_pos
      _ = t * (m : ℝ) ^ 4 := by field_simp
      _ ≤ t * (d : ℝ) := mul_le_mul_of_nonneg_left hm4_le_d_real ht.le
  have hp_le_one : ∀ a : Fin N, ∀ i : Fin d, p a i ≤ 1 := by
    intro a i
    calc
      p a i ≤ ∑ j : Fin d, p a j :=
        Finset.single_le_sum (fun j _ => (hp_props a).2.1 j) (Finset.mem_univ i)
      _ = 1 := (hp_props a).2.2
  have hp_M_bound : ∀ a : Fin N, p a ⟨M, hM_lt_d⟩ ≤ 1 / ((K : ℝ) * (s : ℝ)) := by
    intro a
    let f_inj : Fin (M + 1) → Fin d := fun j => ⟨j.1, by omega⟩
    have hf_inj : Function.Injective f_inj := by
      intro x y hxy
      exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) hxy)
    have hsum_le : ((M + 1 : ℕ) : ℝ) * p a ⟨M, hM_lt_d⟩ ≤ 1 := by
      calc
        ((M + 1 : ℕ) : ℝ) * p a ⟨M, hM_lt_d⟩
          = ∑ _j : Fin (M + 1), p a ⟨M, hM_lt_d⟩ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin (M + 1), p a (f_inj j) := by
              apply Finset.sum_le_sum
              intro j _
              exact (hp_props a).1 (Fin.mk_le_mk.2 (by omega))
        _ = ∑ i ∈ Finset.univ.image f_inj, p a i := by
              symm
              exact Finset.sum_image (fun x _ y _ hxy => hf_inj hxy)
        _ ≤ ∑ i : Fin d, p a i :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun i _ _ => (hp_props a).2.1 i)
        _ = 1 := (hp_props a).2.2
    have hM_pos : (0 : ℝ) < ((K : ℝ) * (s : ℝ)) := by positivity
    have hM_le : (K : ℝ) * (s : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
      have hM_cast : (M : ℝ) = (K : ℝ) * (s : ℝ) := by simp [M]
      have hMp : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by simp
      linarith only [hM_cast, hMp]
    have hp_nonneg : 0 ≤ p a ⟨M, hM_lt_d⟩ := (hp_props a).2.1 ⟨M, hM_lt_d⟩
    have hmul : ((K : ℝ) * (s : ℝ)) * p a ⟨M, hM_lt_d⟩ ≤ 1 := by
      calc
        ((K : ℝ) * (s : ℝ)) * p a ⟨M, hM_lt_d⟩
          ≤ ((M + 1 : ℕ) : ℝ) * p a ⟨M, hM_lt_d⟩ := mul_le_mul_of_nonneg_right hM_le hp_nonneg
        _ ≤ 1 := hsum_le
    exact (le_div_iff₀ hM_pos).2 (by linarith only [hmul])
  let enc : Fin N → (Fin M → Fin (B + 1)) × (Fin r → Fin (B + 1)) := fun a =>
    (fun i => ⟨⌊p a ⟨i.1, lt_trans i.isLt hM_lt_d⟩ * (B : ℝ)⌋₊, by
        rw [Nat.floor_lt (mul_nonneg ((hp_props a).2.1 _) (Nat.cast_nonneg B))]
        have h1 := hp_le_one a ⟨i.1, lt_trans i.isLt hM_lt_d⟩
        have hB_nonneg : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
        have hmul : p a ⟨i.1, lt_trans i.isLt hM_lt_d⟩ * (B : ℝ) ≤ (B : ℝ) := by
          simpa using mul_le_mul_of_nonneg_right h1 hB_nonneg
        have hcast : ((B + 1 : ℕ) : ℝ) = (B : ℝ) + 1 := by simp
        linarith only [hmul, hcast]⟩,
     fun k => ⟨⌊p a ⟨min (d - 1) (M + k.1 * s), by omega⟩ * (B : ℝ)⌋₊, by
        rw [Nat.floor_lt (mul_nonneg ((hp_props a).2.1 _) (Nat.cast_nonneg B))]
        have h1 := hp_le_one a ⟨min (d - 1) (M + k.1 * s), by omega⟩
        have hB_nonneg : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
        have hmul : p a ⟨min (d - 1) (M + k.1 * s), by omega⟩ * (B : ℝ) ≤ (B : ℝ) := by
          simpa using mul_le_mul_of_nonneg_right h1 hB_nonneg
        have hcast : ((B + 1 : ℕ) : ℝ) = (B : ℝ) + 1 := by simp
        linarith only [hmul, hcast]⟩)
  have henc_inj : Function.Injective enc := by
    intro a b hab
    by_contra hne
    have hsep := hp_sep a b hne
    have hhead : ∀ i : Fin M,
        ⌊p a ⟨i.1, lt_trans i.isLt hM_lt_d⟩ * (B : ℝ)⌋₊ =
          ⌊p b ⟨i.1, lt_trans i.isLt hM_lt_d⟩ * (B : ℝ)⌋₊ := by
      intro i
      have hcon := congrFun (congrArg Prod.fst hab) i
      exact congrArg Fin.val hcon
    have htail : ∀ k : Fin r,
        ⌊p a ⟨min (d - 1) (M + k.1 * s), by omega⟩ * (B : ℝ)⌋₊ =
          ⌊p b ⟨min (d - 1) (M + k.1 * s), by omega⟩ * (B : ℝ)⌋₊ := by
      intro k
      have hcon := congrFun (congrArg Prod.snd hab) k
      exact congrArg Fin.val hcon
    have hinvB : 1 / (B : ℝ) ≤ ε / (16 * (d : ℝ)) := by
      have hd_pos_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
      have h16d_pos : (0 : ℝ) < 16 * (d : ℝ) / ε := by positivity
      calc
        1 / (B : ℝ) ≤ 1 / (16 * (d : ℝ) / ε) := one_div_le_one_div_of_le h16d_pos hB_ge
        _ = ε / (16 * (d : ℝ)) := by rw [one_div_div]
    have hK_inv : 1 / (K : ℝ) ≤ ε / 16 := by
      have h16e_pos : (0 : ℝ) < 16 / ε := by positivity
      calc
        1 / (K : ℝ) ≤ 1 / (16 / ε) := one_div_le_one_div_of_le h16e_pos hK_eps
        _ = ε / 16 := by rw [one_div_div]
    let S_head : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i.1 < M)
    let S_tail : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => M ≤ i.1)
    have h_head_sum : ∑ i ∈ S_head, |p a i - p b i| ≤ ε / 16 := by
      calc
        ∑ i ∈ S_head, |p a i - p b i|
          ≤ ∑ _i ∈ S_head, (ε / (16 * (d : ℝ))) := by
              apply Finset.sum_le_sum
              intro i hi
              have hiM : i.1 < M := (Finset.mem_filter.1 hi).2
              have hfl := hhead ⟨i.1, hiM⟩
              have hle := floor_mul_eq_imp_abs_sub_le hB_pos
                ((hp_props a).2.1 i) ((hp_props b).2.1 i) hfl
              exact le_trans hle hinvB
        _ = (S_head.card : ℝ) * (ε / (16 * (d : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * (ε / (16 * (d : ℝ))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast (Finset.card_le_univ S_head).trans_eq (Fintype.card_fin d)
        _ = ε / 16 := by
              have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
              field_simp
    have h_tail_center_sum :
        ∑ i ∈ S_tail, |p a ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ -
            p b ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩| ≤ ε / 16 := by
      calc
        ∑ i ∈ S_tail, |p a ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ -
            p b ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩|
          ≤ ∑ _i ∈ S_tail, (ε / (16 * (d : ℝ))) := by
              apply Finset.sum_le_sum
              intro i hi
              have hiM : M ≤ i.1 := (Finset.mem_filter.1 hi).2
              have hk_lt : (i.1 - M) / s < r := by
                by_contra hge
                have hle : r ≤ (i.1 - M) / s := le_of_not_gt hge
                have hmul : r * s ≤ ((i.1 - M) / s) * s := Nat.mul_le_mul_right s hle
                have hdm : ((i.1 - M) / s) * s ≤ i.1 - M := by
                  rw [Nat.mul_comm]
                  exact Nat.mul_div_le (i.1 - M) s
                have : i.1 < d := i.isLt
                omega
              have hfl := htail ⟨(i.1 - M) / s, hk_lt⟩
              have hle := floor_mul_eq_imp_abs_sub_le hB_pos
                ((hp_props a).2.1 _) ((hp_props b).2.1 _) hfl
              exact le_trans hle hinvB
        _ = (S_tail.card : ℝ) * (ε / (16 * (d : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * (ε / (16 * (d : ℝ))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast (Finset.card_le_univ S_tail).trans_eq (Fintype.card_fin d)
        _ = ε / 16 := by
              have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
              field_simp
    have h_tail_a :
        ∑ i ∈ S_tail, (p a ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ - p a i) ≤
          ε / 16 :=
      le_trans (antitone_tail_block_sum hs_pos hK_pos hM_lt_d hr_ge
        (hp_props a).1 (hp_props a).2.1 (hp_M_bound a)) hK_inv
    have h_tail_b :
        ∑ i ∈ S_tail, (p b ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ - p b i) ≤
          ε / 16 :=
      le_trans (antitone_tail_block_sum hs_pos hK_pos hM_lt_d hr_ge
        (hp_props b).1 (hp_props b).2.1 (hp_M_bound b)) hK_inv
    have h_tail_sum : ∑ i ∈ S_tail, |p a i - p b i| ≤ 3 * (ε / 16) := by
      have h_tri : ∀ i ∈ S_tail, |p a i - p b i| ≤
          (p a ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ - p a i) +
          |p a ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ -
            p b ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩| +
          (p b ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ - p b i) := by
        intro i hi
        have hiM : M ≤ i.1 := (Finset.mem_filter.1 hi).2
        set i₀ : Fin d := ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩
        have hi₀_le : i₀ ≤ i := by
          change min (d - 1) (M + ((i.1 - M) / s) * s) ≤ i.1
          have := Nat.div_mul_le_self (i.1 - M) s
          omega
        have ha_diff : 0 ≤ p a i₀ - p a i := sub_nonneg.2 ((hp_props a).1 hi₀_le)
        have hb_diff : 0 ≤ p b i₀ - p b i := sub_nonneg.2 ((hp_props b).1 hi₀_le)
        rw [abs_le]
        constructor
        · have hneg := neg_abs_le (p a i₀ - p b i₀)
          linarith only [hneg, ha_diff, hb_diff]
        · have hpos := le_abs_self (p a i₀ - p b i₀)
          linarith only [hpos, ha_diff, hb_diff]
      calc
        ∑ i ∈ S_tail, |p a i - p b i|
          ≤ ∑ i ∈ S_tail,
              ((p a ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ - p a i) +
              |p a ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ -
                p b ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩| +
              (p b ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ - p b i)) :=
              Finset.sum_le_sum h_tri
        _ = (∑ i ∈ S_tail, (p a ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ - p a i)) +
            (∑ i ∈ S_tail, |p a ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ -
              p b ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩|) +
            (∑ i ∈ S_tail, (p b ⟨min (d - 1) (M + ((i.1 - M) / s) * s), by omega⟩ - p b i)) := by
              simp only [Finset.sum_add_distrib]
        _ ≤ ε / 16 + ε / 16 + ε / 16 := by
              linarith only [h_tail_a, h_tail_center_sum, h_tail_b]
        _ = 3 * (ε / 16) := by ring
    have hsplit : ∑ i : Fin d, |p a i - p b i| =
        (∑ i ∈ S_head, |p a i - p b i|) + (∑ i ∈ S_tail, |p a i - p b i|) := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
        (fun i : Fin d => i.1 < M) (fun i => |p a i - p b i|)
      have hnot : Finset.univ.filter (fun i : Fin d => ¬ i.1 < M) = S_tail := by
        ext i
        simp [S_tail]
      rw [hnot] at h
      exact h.symm
    linarith only [hsep, hsplit, h_head_sum, h_tail_sum, hε]
  have hcard : N ≤ (B + 1) ^ (M + r) := by
    have hle := Fintype.card_le_of_injective enc henc_inj
    simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_add] using hle
  have hN_real : (N : ℝ) ≤ (B + 1 : ℝ) ^ (M + r) := by
    exact_mod_cast hcard
  have hpow_lt : (B + 1 : ℝ) ^ (M + r) < Real.exp (α * (m : ℝ) * ((M + r : ℕ) : ℝ)) := by
    have hMr_pos : 0 < M + r := Nat.add_pos_right M (Nat.succ_pos _)
    have hpow : (B + 1 : ℝ) ^ (M + r) < (Real.exp (α * (m : ℝ))) ^ (M + r) :=
      pow_lt_pow_left₀ hB1_lt_exp (by positivity) (Nat.ne_of_gt hMr_pos)
    rwa [← Real.exp_nat_mul, mul_comm] at hpow
  have hexp_lt : Real.exp (α * (m : ℝ) * ((M + r : ℕ) : ℝ)) < Real.exp (t * (d : ℝ)) :=
    Real.exp_lt_exp.2 hexp_bound
  linarith only [hN_exp, hN_real, hpow_lt, hexp_lt]
