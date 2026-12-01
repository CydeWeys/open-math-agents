import OMAStatements.S_mo_473489

open Filter MeasureTheory
open scoped ENNReal Topology

private noncomputable def counterF (t : ℝ) : ℝ :=
  if t < 1 then 1
  else ((4 : ℝ)⁻¹) ^ (2 ^ Nat.log 2 (Nat.log 2 ⌊t⌋₊ + 1) - 1)

private lemma counterF_pos (t : ℝ) : 0 < counterF t := by
  unfold counterF
  split_ifs <;> positivity

private lemma counterF_antitone : Antitone counterF := by
  intro s t hst
  unfold counterF
  split_ifs with ht hs hs
  · exact le_rfl
  · linarith
  · exact pow_le_one₀ (by positivity) (by norm_num)
  · push Not at hs ht
    apply pow_le_pow_of_le_one (by positivity) (by norm_num)
    apply Nat.sub_le_sub_right
    apply Nat.pow_le_pow_right (by norm_num)
    apply Nat.log_mono_right
    apply Nat.succ_le_succ
    apply Nat.log_mono_right
    exact Nat.floor_mono hst

private lemma counterF_eq_on_Ico (k : ℕ) {t : ℝ}
    (ht1 : (2 : ℝ) ^ (2 ^ k - 1) ≤ t) (ht2 : t < (2 : ℝ) ^ (2 ^ (k + 1) - 1)) :
    counterF t = ((4 : ℝ)⁻¹) ^ (2 ^ k - 1) := by
  have hge1 : 1 ≤ t := le_trans (one_le_pow₀ (by norm_num)) ht1
  have hnot : ¬ t < 1 := not_lt.mpr hge1
  unfold counterF
  rw [if_neg hnot]
  have hf1 : 2 ^ (2 ^ k - 1) ≤ ⌊t⌋₊ := by
    exact_mod_cast (Nat.le_floor (by exact_mod_cast ht1))
  have hf2 : ⌊t⌋₊ < 2 ^ (2 ^ (k + 1) - 1) := by
    rw [Nat.floor_lt (by linarith)]
    exact_mod_cast ht2
  have hlog1_lo : 2 ^ k - 1 ≤ Nat.log 2 ⌊t⌋₊ := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (lt_of_lt_of_le (by positivity) hf1).ne']
    exact hf1
  have hlog1_hi : Nat.log 2 ⌊t⌋₊ < 2 ^ (k + 1) - 1 := by
    rw [Nat.log_lt_iff_lt_pow (by norm_num) (lt_of_lt_of_le (by positivity) hf1).ne']
    exact hf2
  have hk_pow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hlog2 : Nat.log 2 (Nat.log 2 ⌊t⌋₊ + 1) = k := by
    apply le_antisymm
    · rw [← Nat.lt_succ_iff, Nat.log_lt_iff_lt_pow (by norm_num) (by positivity)]
      omega
    · rw [Nat.le_log_iff_pow_le (by norm_num) (by positivity)]
      omega
  rw [hlog2]

theorem OMA.solution : type_of% @OMA.S_mo_473489.main := by
  intro H
  have hf_pos : ∀ t : ℝ, 0 ≤ t → 0 < counterF t := fun t _ => counterF_pos t
  have hf_anti : AntitoneOn counterF (Set.Ici 0) := counterF_antitone.antitoneOn _
  have hf_int : (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (counterF t)) = ⊤ := by
    let x : ℕ → ℝ := fun k => (2 : ℝ) ^ (2 ^ k - 1)
    have hx_mono : Monotone x := by
      intro a b hab
      apply pow_le_pow_right₀ (by norm_num)
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hab) 1
    have hdisj : Pairwise (fun i j => Disjoint (Set.Ico (x i) (x (i + 1))) (Set.Ico (x j) (x (j + 1)))) := by
      intro i j hij
      rw [Set.disjoint_iff]
      intro t ⟨hti, htj⟩
      rcases lt_or_gt_of_ne hij with hij | hij
      · have hle : x (i + 1) ≤ x j := hx_mono hij
        linarith [hti.2, htj.1]
      · have hle : x (j + 1) ≤ x i := hx_mono hij
        linarith [hti.1, htj.2]
    have hsub : (⋃ k : ℕ, Set.Ico (x k) (x (k + 1))) ⊆ Set.Ici (0 : ℝ) := by
      intro t ht
      rw [Set.mem_iUnion] at ht
      rcases ht with ⟨k, hk1, _⟩
      exact le_trans (by positivity) hk1
    have hle_sum :
        (∑' k : ℕ, ∫⁻ t in Set.Ico (x k) (x (k + 1)), ENNReal.ofReal (counterF t)) ≤
          ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (counterF t) := by
      rw [← lintegral_iUnion (fun k => measurableSet_Ico) hdisj]
      exact lintegral_mono_set hsub
    have hterm : ∀ k : ℕ, (1 : ℝ≥0∞) ≤
        ∫⁻ t in Set.Ico (x k) (x (k + 1)), ENNReal.ofReal (counterF t) := by
      intro k
      have hcon : Set.EqOn (fun t => ENNReal.ofReal (counterF t))
          (fun _ => ENNReal.ofReal (((4 : ℝ)⁻¹) ^ (2 ^ k - 1))) (Set.Ico (x k) (x (k + 1))) := by
        intro t ht
        dsimp
        rw [counterF_eq_on_Ico k ht.1 ht.2]
      rw [setLIntegral_congr_fun measurableSet_Ico hcon, setLIntegral_const, Real.volume_Ico]
      have hdiff : ((4 : ℝ) ^ (2 ^ k - 1)) ≤ x (k + 1) - x k := by
        dsimp [x]
        have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have hexp : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by omega
        rw [hexp, pow_add, pow_one, pow_mul]
        norm_num
        have hle : (2 : ℝ) ^ (2 ^ k - 1) ≤ (4 : ℝ) ^ (2 ^ k - 1) :=
          pow_le_pow_left₀ (by positivity) (by norm_num) _
        linarith
      rw [mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.mpr (hx_mono (Nat.le_succ k)))]
      have hmul_ge : 1 ≤ (x (k + 1) - x k) * ((4 : ℝ)⁻¹) ^ (2 ^ k - 1) := by
        have hpos : (0 : ℝ) < (4 : ℝ) ^ (2 ^ k - 1) := by positivity
        rw [inv_pow, le_mul_inv_iff₀ hpos]
        linarith
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal ((x (k + 1) - x k) * ((4 : ℝ)⁻¹) ^ (2 ^ k - 1)) :=
          ENNReal.ofReal_le_ofReal hmul_ge
    have htop : (∑' k : ℕ, (1 : ℝ≥0∞)) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    rw [← top_le_iff]
    calc ⊤ = ∑' k : ℕ, (1 : ℝ≥0∞) := htop.symm
      _ ≤ ∑' k : ℕ, ∫⁻ t in Set.Ico (x k) (x (k + 1)), ENNReal.ofReal (counterF t) :=
        ENNReal.tsum_le_tsum hterm
      _ ≤ ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (counterF t) := hle_sum
  rcases H counterF hf_pos hf_anti hf_int with ⟨h, hh_pos, _, _, hh_le, _, hh_rv⟩
  have h2 := hh_rv 2 (by norm_num)
  have hmem : Set.Ioi ((1 : ℝ) / 3) ∈ 𝓝 ((2 : ℝ)⁻¹) := Ioi_mem_nhds (by norm_num)
  have hev := h2.eventually hmem
  rw [eventually_atTop] at hev
  rcases hev with ⟨T, hT⟩
  obtain ⟨M, hM⟩ := exists_nat_gt T
  have h2M : T ≤ (2 : ℝ) ^ M := le_trans hM.le (by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le)
  have hstep : ∀ j : ℕ, ((3 : ℝ)⁻¹) ^ j * h ((2 : ℝ) ^ M) ≤ h ((2 : ℝ) ^ (M + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hgeT : T ≤ (2 : ℝ) ^ (M + j) :=
        le_trans h2M (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right M j))
      have hpos : 0 < h ((2 : ℝ) ^ (M + j)) := hh_pos _ (by positivity)
      have hdiv : (1 : ℝ) / 3 < h (2 * (2 : ℝ) ^ (M + j)) / h ((2 : ℝ) ^ (M + j)) := hT _ hgeT
      have hmul : (3 : ℝ)⁻¹ * h ((2 : ℝ) ^ (M + j)) ≤ h ((2 : ℝ) ^ (M + j + 1)) := by
        have hmul' : (1 : ℝ) / 3 * h ((2 : ℝ) ^ (M + j)) < h (2 * (2 : ℝ) ^ (M + j)) :=
          (lt_div_iff₀ hpos).mp hdiv
        have hpow : (2 : ℝ) ^ (M + j + 1) = 2 * (2 : ℝ) ^ (M + j) := by ring
        rw [hpow]
        linarith
      calc ((3 : ℝ)⁻¹) ^ (j + 1) * h ((2 : ℝ) ^ M)
          = (3 : ℝ)⁻¹ * (((3 : ℝ)⁻¹) ^ j * h ((2 : ℝ) ^ M)) := by ring
        _ ≤ (3 : ℝ)⁻¹ * h ((2 : ℝ) ^ (M + j)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ h ((2 : ℝ) ^ (M + j + 1)) := hmul
  have hbase_pos : 0 < h ((2 : ℝ) ^ M) * (3 : ℝ) ^ M := by
    have := hh_pos ((2 : ℝ) ^ M) (by positivity)
    positivity
  have hlim : Tendsto (fun k : ℕ => ((3 : ℝ) / 4) ^ (2 ^ k - 1)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ => ((3 : ℝ) / 4) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine hbase.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun k hk => ?_⟩
    have := Nat.lt_pow_self (by norm_num : 1 < 2) (n := k)
    omega
  have hmem0 : Set.Iio (h ((2 : ℝ) ^ M) * (3 : ℝ) ^ M) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hbase_pos
  have hev0 := hlim.eventually hmem0
  rw [eventually_atTop] at hev0
  rcases hev0 with ⟨K, hK⟩
  let k := max K (M + 1)
  have hkK : K ≤ k := le_max_left K (M + 1)
  have hkM : M ≤ 2 ^ k - 1 := by
    have h1 : M + 1 ≤ k := le_max_right K (M + 1)
    have h2 : k < 2 ^ k := Nat.lt_pow_self (by norm_num : 1 < 2)
    omega
  let n := 2 ^ k - 1
  have hbound_lo : ((3 : ℝ)⁻¹) ^ (n - M) * h ((2 : ℝ) ^ M) ≤ h ((2 : ℝ) ^ n) := by
    have hadd : M + (n - M) = n := Nat.add_sub_of_le hkM
    simpa [hadd] using hstep (n - M)
  have hbound_hi : h ((2 : ℝ) ^ n) ≤ ((4 : ℝ)⁻¹) ^ n := by
    have hle := hh_le ((2 : ℝ) ^ n) (by positivity)
    have hf : counterF ((2 : ℝ) ^ n) = ((4 : ℝ)⁻¹) ^ n := by
      apply counterF_eq_on_Ico k le_rfl
      apply pow_lt_pow_right₀ (by norm_num)
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega
    linarith
  have hcontra : h ((2 : ℝ) ^ M) * (3 : ℝ) ^ M ≤ ((3 : ℝ) / 4) ^ n := by
    have h1 : ((3 : ℝ)⁻¹) ^ (n - M) * h ((2 : ℝ) ^ M) ≤ ((4 : ℝ)⁻¹) ^ n := le_trans hbound_lo hbound_hi
    have h3 : (3 : ℝ) ^ n * (((3 : ℝ)⁻¹) ^ (n - M) * h ((2 : ℝ) ^ M)) = h ((2 : ℝ) ^ M) * (3 : ℝ) ^ M := by
      have hpow : (3 : ℝ) ^ n = (3 : ℝ) ^ M * (3 : ℝ) ^ (n - M) := by
        rw [← pow_add, Nat.add_sub_of_le hkM]
      rw [hpow]
      calc (3 : ℝ) ^ M * (3 : ℝ) ^ (n - M) * (((3 : ℝ)⁻¹) ^ (n - M) * h ((2 : ℝ) ^ M))
          = (3 : ℝ) ^ M * (((3 : ℝ) * (3 : ℝ)⁻¹) ^ (n - M)) * h ((2 : ℝ) ^ M) := by
            rw [mul_pow]; ring
        _ = h ((2 : ℝ) ^ M) * (3 : ℝ) ^ M := by norm_num; ring
    have h4 : (3 : ℝ) ^ n * ((4 : ℝ)⁻¹) ^ n = ((3 : ℝ) / 4) ^ n := by
      rw [← mul_pow]
      ring
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) n]
  have hlt := hK k hkK
  linarith
