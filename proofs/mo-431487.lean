import OMAStatements.S_mo_431487

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma dist_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, norm_fin1]
  rfl

private lemma boxSum_const_on_Ioo {N : ℕ} (a b : Fin N → Fin 1 → ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin 1)) {u v : ℝ}
    (hno : ∀ j : Fin N, a j 0 ∉ Set.Ioo u v ∧ b j 0 ∉ Set.Ioo u v)
    {x₁ x₂ : EuclideanSpace ℝ (Fin 1)} (hx1 : x₁ 0 ∈ Set.Ioo u v) (hx2 : x₂ 0 ∈ Set.Ioo u v) :
    OMA.S_mo_431487.boxSum a b k x₁ = OMA.S_mo_431487.boxSum a b k x₂ := by
  unfold OMA.S_mo_431487.boxSum
  refine Finset.sum_congr rfl fun j _ => ?_
  have ha := (hno j).1
  have hb := (hno j).2
  have ha_le : a j 0 ≤ u ∨ v ≤ a j 0 := by
    by_cases h1 : u < a j 0
    · right; exact not_lt.mp fun h2 => ha ⟨h1, h2⟩
    · left; exact not_lt.mp h1
  have hb_le : b j 0 ≤ u ∨ v ≤ b j 0 := by
    by_cases h1 : u < b j 0
    · right; exact not_lt.mp fun h2 => hb ⟨h1, h2⟩
    · left; exact not_lt.mp h1
  have hiff : (∀ i : Fin 1, x₁ i ∈ Set.Icc (a j i) (b j i)) ↔
      (∀ i : Fin 1, x₂ i ∈ Set.Icc (a j i) (b j i)) := by
    simp only [Fin.forall_fin_one, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩
    · refine ⟨?_, ?_⟩
      · rcases ha_le with hau | hav
        · exact le_trans hau hx2.1.le
        · exfalso; linarith [hx1.2]
      · rcases hb_le with hbu | hbv
        · exfalso; linarith [hx1.1]
        · exact le_trans hx2.2.le hbv
    · refine ⟨?_, ?_⟩
      · rcases ha_le with hau | hav
        · exact le_trans hau hx1.1.le
        · exfalso; linarith [hx2.2]
      · rcases hb_le with hbu | hbv
        · exfalso; linarith [hx2.1]
        · exact le_trans hx1.2.le hbv
  exact if_congr hiff rfl rfl

private lemma exists_avoiding_interval (N : ℕ) (a b : Fin N → Fin 1 → ℝ) :
    ∃ u v : ℝ, 0 ≤ u ∧ v ≤ 1 ∧ v - u = 1 / ((2 * N + 1 : ℕ) : ℝ) ∧
      ∀ j : Fin N, a j 0 ∉ Set.Ioo u v ∧ b j 0 ∉ Set.Ioo u v := by
  let M : ℕ := 2 * N + 1
  let J : Fin M → Set ℝ := fun i =>
    Set.Ioo ((i.val : ℝ) / (M : ℝ)) (((i.val : ℝ) + 1) / (M : ℝ))
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hdisj : Pairwise (fun i₁ i₂ : Fin M => Disjoint (J i₁) (J i₂)) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_iff_forall_ne]
    intro x hx1 y hy2 hxy
    subst hxy
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hi : ((i₁.val : ℝ) + 1) ≤ (i₂.val : ℝ) := by exact_mod_cast hlt
      have h1 : x < ((i₁.val : ℝ) + 1) / M := hx1.2
      have h2 : (i₂.val : ℝ) / M < x := hy2.1
      have h3 : ((i₁.val : ℝ) + 1) / M ≤ (i₂.val : ℝ) / M := div_le_div_of_nonneg_right hi hMpos.le
      linarith
    · have hi : ((i₂.val : ℝ) + 1) ≤ (i₁.val : ℝ) := by exact_mod_cast hlt
      have h1 : x < ((i₂.val : ℝ) + 1) / M := hy2.2
      have h2 : (i₁.val : ℝ) / M < x := hx1.1
      have h3 : ((i₂.val : ℝ) + 1) / M ≤ (i₁.val : ℝ) / M := div_le_div_of_nonneg_right hi hMpos.le
      linarith
  let hit : ℝ → Finset (Fin M) := fun p => by classical exact Finset.univ.filter (fun i => p ∈ J i)
  have hhit_le : ∀ p : ℝ, (hit p).card ≤ 1 := by
    intro p
    refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
    classical
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hi₁ hi₂
  let bad : Finset (Fin M) := by
    classical
    exact Finset.univ.biUnion (fun j : Fin N => hit (a j 0) ∪ hit (b j 0))
  have hbad_le : bad.card ≤ 2 * N := by
    calc bad.card
        ≤ ∑ j : Fin N, (hit (a j 0) ∪ hit (b j 0)).card := Finset.card_biUnion_le
      _ ≤ ∑ j : Fin N, ((hit (a j 0)).card + (hit (b j 0)).card) :=
          Finset.sum_le_sum fun j _ => Finset.card_union_le _ _
      _ ≤ ∑ _j : Fin N, (1 + 1) :=
          Finset.sum_le_sum fun j _ => add_le_add (hhit_le _) (hhit_le _)
      _ = 2 * N := by simp [mul_comm]
  have hcard : bad.card < (Finset.univ : Finset (Fin M)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨(i₀.val : ℝ) / M, ((i₀.val : ℝ) + 1) / M, div_nonneg (Nat.cast_nonneg _) hMpos.le,
    ?_, ?_, ?_⟩
  · rw [div_le_one hMpos]
    exact_mod_cast Nat.succ_le_of_lt i₀.isLt
  · ring
  · intro j
    classical
    simp only [bad, hit, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_union,
      Finset.mem_filter, true_and, not_exists, not_or] at hi₀
    exact hi₀ j

theorem OMA.solution : type_of% @OMA.S_mo_431487.main := by
  intro h
  obtain ⟨r, hr, hω⟩ := h 1 zero_lt_one 1 1 Nat.one_pos Nat.one_pos
  let α : ℝ := min (r / 2) (1 / 2)
  have hα_pos : 0 < α := lt_min (half_pos hr) (by norm_num)
  have hα_le_half : α ≤ 1 / 2 := min_le_right _ _
  have hα_lt_r : α < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  let ω : ℝ → ℝ := fun t => (max t 0) ^ α
  have hω0 : ω 0 = 0 := by
    dsimp [ω]
    rw [max_self, Real.zero_rpow (ne_of_gt hα_pos)]
  have hω_mono : MonotoneOn ω (Set.Ici 0) := by
    intro x hx y hy hxy
    dsimp [ω]
    rw [max_eq_left hx, max_eq_left hy]
    exact Real.rpow_le_rpow hx hxy hα_pos.le
  have hω_cont : ContinuousWithinAt ω (Set.Ici 0) 0 := by
    have hc : Continuous ω :=
      (continuous_id.max continuous_const).rpow_const fun _ => Or.inr hα_pos.le
    exact hc.continuousWithinAt
  obtain ⟨c, hc, N₀, hN⟩ := hω ω hω0 hω_mono hω_cont
  have hrα : 0 < r - α := sub_pos.mpr hα_lt_r
  obtain ⟨K, hK⟩ := exists_nat_gt ((c * 2 * (36 : ℝ) ^ α) ^ (1 / (r - α)))
  let N : ℕ := max N₀ (max 1 K)
  have hN0 : N₀ ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hNK : K ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hNpos : 0 < N := by omega
  let L : ℝ := 1 / (12 * ((2 * N + 1 : ℕ) : ℝ))
  have hL_pos : 0 < L := by positivity
  let f : ↥(OMA.S_mo_431487.cube 1 1) → EuclideanSpace ℝ (Fin 1) := fun x =>
    (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => (1 / 2) * L ^ α * Real.sin (x.val 0 / L))
  have hf_mod : ∀ x y : ↥(OMA.S_mo_431487.cube 1 1), dist (f x) (f y) ≤ ω (dist x y) := by
    intro x y
    have hdist_xy : dist x y = |x.val 0 - y.val 0| := dist_fin1 x.val y.val
    have hdist_f : dist (f x) (f y) =
        (1 / 2) * L ^ α * |Real.sin (x.val 0 / L) - Real.sin (y.val 0 / L)| := by
      have hsub : (f x).ofLp 0 - (f y).ofLp 0 =
          (1 / 2) * L ^ α * (Real.sin (x.val 0 / L) - Real.sin (y.val 0 / L)) := by
        change (1 / 2) * L ^ α * Real.sin (x.val 0 / L) -
          (1 / 2) * L ^ α * Real.sin (y.val 0 / L) = _
        ring
      rw [dist_fin1, hsub, abs_mul, abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hL_pos α))]
    rw [hdist_f, hdist_xy]
    dsimp [ω]
    rw [max_eq_left (abs_nonneg _)]
    by_cases hle : |x.val 0 - y.val 0| ≤ L
    · have hsin : |Real.sin (x.val 0 / L) - Real.sin (y.val 0 / L)| ≤
          |x.val 0 - y.val 0| / L :=
        (Real.abs_sin_sub_sin_le (x.val 0 / L) (y.val 0 / L)).trans_eq
          (by rw [← sub_div, abs_div, abs_of_pos hL_pos])
      by_cases hd0 : |x.val 0 - y.val 0| = 0
      · rw [hd0] at hsin ⊢
        simp only [zero_div, abs_nonpos_iff] at hsin
        rw [hsin]
        simp [Real.zero_rpow (ne_of_gt hα_pos)]
      · have hd_pos : 0 < |x.val 0 - y.val 0| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0)
        calc (1 / 2) * L ^ α * |Real.sin (x.val 0 / L) - Real.sin (y.val 0 / L)|
            ≤ 1 * L ^ α * (|x.val 0 - y.val 0| / L) := by
              gcongr; norm_num
          _ = (|x.val 0 - y.val 0| / L) ^ (1 - α) * |x.val 0 - y.val 0| ^ α := by
              rw [Real.div_rpow hd_pos.le hL_pos.le]
              have hL1 : L ^ (1 - α) * L ^ α = L := by
                rw [← Real.rpow_add hL_pos]; simp
              have hd1 : |x.val 0 - y.val 0| ^ (1 - α) * |x.val 0 - y.val 0| ^ α =
                  |x.val 0 - y.val 0| := by
                rw [← Real.rpow_add hd_pos]; simp
              field_simp
              nlinarith [hL1, hd1]
          _ ≤ 1 * |x.val 0 - y.val 0| ^ α := by
              gcongr
              exact Real.rpow_le_one (div_nonneg hd_pos.le hL_pos.le)
                ((div_le_one hL_pos).mpr hle) (by linarith)
          _ = |x.val 0 - y.val 0| ^ α := one_mul _
    · replace hle : L < |x.val 0 - y.val 0| := lt_of_not_ge hle
      have hsin : |Real.sin (x.val 0 / L) - Real.sin (y.val 0 / L)| ≤ 2 := by
        calc |Real.sin (x.val 0 / L) - Real.sin (y.val 0 / L)|
            ≤ |Real.sin (x.val 0 / L)| + |Real.sin (y.val 0 / L)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          _ = 2 := by norm_num
      calc (1 / 2) * L ^ α * |Real.sin (x.val 0 / L) - Real.sin (y.val 0 / L)|
          ≤ (1 / 2) * L ^ α * 2 := by gcongr
        _ = L ^ α := by ring
        _ ≤ |x.val 0 - y.val 0| ^ α := Real.rpow_le_rpow hL_pos.le hle.le hα_pos.le
  have hf_unif : UniformContinuous f := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := (Metric.continuousWithinAt_iff.mp hω_cont) ε hε
    refine ⟨δ, hδ, fun {x y} hxy => ?_⟩
    have hdist_mem : dist x y ∈ Set.Ici (0 : ℝ) := dist_nonneg
    have hzero : dist (dist x y) 0 < δ := by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hxy
    have hb : |ω (dist x y)| < ε := by
      simpa [hω0, Real.dist_eq] using hδ_bound hdist_mem hzero
    exact lt_of_le_of_lt (hf_mod x y) (lt_of_le_of_lt (le_abs_self _) hb)
  obtain ⟨a, b, k, δ, hδ_lt, hδ_bound⟩ := hN N hN0 hNpos f hf_unif hf_mod
  obtain ⟨u, v, hu0, hv1, huv_len, hno⟩ := exists_avoiding_interval N a b
  let mInt : ℤ := Int.floor ((u / L - Real.pi / 2) / (2 * Real.pi)) + 1
  have hm1 : (u / L - Real.pi / 2) / (2 * Real.pi) < mInt := by
    push_cast [mInt]; exact Int.lt_floor_add_one _
  have hm2 : (mInt : ℝ) - 1 ≤ (u / L - Real.pi / 2) / (2 * Real.pi) := by
    push_cast [mInt]; simpa using Int.floor_le ((u / L - Real.pi / 2) / (2 * Real.pi))
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hx1_gt : u / L < 2 * Real.pi * mInt + Real.pi / 2 := by
    have := (div_lt_iff₀ h2pi_pos).mp hm1
    linarith
  have hx2_lt : 2 * Real.pi * mInt + 3 * Real.pi / 2 < v / L := by
    have h1 : 2 * Real.pi * (mInt - 1) ≤ u / L - Real.pi / 2 := by
      have := (le_div_iff₀ h2pi_pos).mp hm2
      linarith
    have hvu : v / L - u / L = 12 := by
      rw [← sub_div, huv_len]
      dsimp [L]
      field_simp
    have hpi : 3 * Real.pi < 12 := by linarith [Real.pi_lt_four]
    linarith
  let x1R : ℝ := L * (2 * Real.pi * mInt + Real.pi / 2)
  let x2R : ℝ := L * (2 * Real.pi * mInt + 3 * Real.pi / 2)
  have hx1_mem : x1R ∈ Set.Ioo u v := by
    constructor
    · rw [← div_lt_iff₀' hL_pos]; exact hx1_gt
    · rw [← lt_div_iff₀' hL_pos]; linarith [Real.pi_pos]
  have hx2_mem : x2R ∈ Set.Ioo u v := by
    constructor
    · rw [← div_lt_iff₀' hL_pos]; linarith [Real.pi_pos]
    · rw [← lt_div_iff₀' hL_pos]; exact hx2_lt
  have hx1_cube : (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => x1R) ∈ OMA.S_mo_431487.cube 1 1 := by
    intro i; fin_cases i
    change x1R ∈ Set.Icc (-1 : ℝ) 1
    exact ⟨by linarith [hx1_mem.1], by linarith [hx1_mem.2]⟩
  have hx2_cube : (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => x2R) ∈ OMA.S_mo_431487.cube 1 1 := by
    intro i; fin_cases i
    change x2R ∈ Set.Icc (-1 : ℝ) 1
    exact ⟨by linarith [hx2_mem.1], by linarith [hx2_mem.2]⟩
  let x1 : ↥(OMA.S_mo_431487.cube 1 1) := ⟨_, hx1_cube⟩
  let x2 : ↥(OMA.S_mo_431487.cube 1 1) := ⟨_, hx2_cube⟩
  have hbox_eq : OMA.S_mo_431487.boxSum a b k x1.val = OMA.S_mo_431487.boxSum a b k x2.val :=
    boxSum_const_on_Ioo a b k hno (by simpa [x1] using hx1_mem) (by simpa [x2] using hx2_mem)
  have hb1 := hδ_bound x1
  have hb2 := hδ_bound x2
  have hsin1 : Real.sin (x1.val 0 / L) = 1 := by
    have hdiv : x1.val 0 / L = Real.pi / 2 + mInt * (2 * Real.pi) := by
      simp [x1, x1R, hL_pos.ne']
      ring
    rw [hdiv, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  have hsin2 : Real.sin (x2.val 0 / L) = -1 := by
    have hdiv : x2.val 0 / L = -(Real.pi / 2) + ((mInt + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      simp [x2, x2R, hL_pos.ne']
      push_cast
      ring
    rw [hdiv, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  have hdiff_f : ‖f x1 - f x2‖ = L ^ α := by
    rw [← dist_eq_norm, dist_fin1]
    simp only [f, hsin1, hsin2]
    change |(1 / 2 * L ^ α * 1) - (1 / 2 * L ^ α * (-1))| = L ^ α
    have hpos : 0 < L ^ α := Real.rpow_pos_of_pos hL_pos α
    have heq : (1 / 2) * L ^ α * 1 - (1 / 2) * L ^ α * (-1) = L ^ α := by ring
    rw [heq, abs_of_pos hpos]
  have hL_le_2delta : L ^ α ≤ 2 * δ := by
    calc L ^ α = ‖f x1 - f x2‖ := hdiff_f.symm
      _ = ‖(OMA.S_mo_431487.boxSum a b k x2.val - f x2) -
            (OMA.S_mo_431487.boxSum a b k x1.val - f x1)‖ := by
          rw [hbox_eq]; abel_nf
      _ ≤ ‖OMA.S_mo_431487.boxSum a b k x2.val - f x2‖ +
            ‖OMA.S_mo_431487.boxSum a b k x1.val - f x1‖ := norm_sub_le _ _
      _ ≤ δ + δ := add_le_add hb2 hb1
      _ = 2 * δ := by ring
  have h36N : 1 / (36 * (N : ℝ)) ≤ L := by
    dsimp [L]
    have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hle : 12 * ((2 * N + 1 : ℕ) : ℝ) ≤ 36 * (N : ℝ) := by
      push_cast
      linarith
    exact one_div_le_one_div_of_le (by positivity) hle
  have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hlower : (1 / 2) * (36 * (N : ℝ)) ^ (-α) ≤ δ := by
    have h1 : (1 / (36 * (N : ℝ))) ^ α ≤ L ^ α :=
      Real.rpow_le_rpow (by positivity) h36N hα_pos.le
    have h2 : (36 * (N : ℝ)) ^ (-α) = (1 / (36 * (N : ℝ))) ^ α := by
      rw [Real.rpow_neg (by positivity), one_div, Real.inv_rpow (by positivity)]
    linarith
  have hpow_K : c * 2 * (36 : ℝ) ^ α ≤ (N : ℝ) ^ (r - α) := by
    have hbase_nonneg : 0 ≤ c * 2 * (36 : ℝ) ^ α := by positivity
    have hK_le_N : (K : ℝ) ≤ N := by exact_mod_cast hNK
    have h1 : (c * 2 * (36 : ℝ) ^ α) ^ (1 / (r - α)) ≤ N := le_trans hK.le hK_le_N
    have h2 := Real.rpow_le_rpow (by positivity) h1 hrα.le
    rwa [← Real.rpow_mul hbase_nonneg, one_div_mul_cancel hrα.ne', Real.rpow_one] at h2
  have hupper : c * (N : ℝ) ^ (-r) ≤ (1 / 2) * (36 * (N : ℝ)) ^ (-α) := by
    rw [Real.mul_rpow (by norm_num) hNposR.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 36),
      Real.rpow_neg hNposR.le, Real.rpow_neg hNposR.le]
    have h36pos : (0 : ℝ) < (36 : ℝ) ^ α := by positivity
    have hNrpos : (0 : ℝ) < (N : ℝ) ^ r := by positivity
    have hNαpos : (0 : ℝ) < (N : ℝ) ^ α := by positivity
    have hsplit : (N : ℝ) ^ r = (N : ℝ) ^ (r - α) * (N : ℝ) ^ α := by
      rw [← Real.rpow_add hNposR]
      ring_nf
    rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div]
    have hLhs : c * (1 / (N : ℝ) ^ r) = c / (N : ℝ) ^ r := by ring
    have hRhs : 1 / 2 * (1 / (36 : ℝ) ^ α * (1 / (N : ℝ) ^ α)) =
        1 / (2 * (36 : ℝ) ^ α * (N : ℝ) ^ α) := by ring
    rw [hLhs, hRhs, div_le_div_iff₀ hNrpos (by positivity), one_mul, hsplit]
    calc c * (2 * (36 : ℝ) ^ α * (N : ℝ) ^ α)
        = (c * 2 * (36 : ℝ) ^ α) * (N : ℝ) ^ α := by ring
      _ ≤ (N : ℝ) ^ (r - α) * (N : ℝ) ^ α := mul_le_mul_of_nonneg_right hpow_K hNαpos.le
  linarith
