import OMAStatements.S_mo_322819

namespace OMA.P_mo_322819

open scoped BigOperators ContDiff

noncomputable section

private lemma abel_sum {a : ℕ → ℂ} {z : ℂ} (S : ℕ → ℂ)
    (hS0 : S 0 = 0) (hSstep : ∀ j : ℕ, S (j + 1) - S j = z ^ (j + 1)) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), a j * z ^ (j + 1) =
      a n * S (n + 1) + ∑ j ∈ Finset.range n, (a j - a (j + 1)) * S (j + 1) := by
  induction n with
  | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, add_zero]
      have h0 := hSstep 0
      rw [hS0, sub_zero] at h0
      rw [h0]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hstep := hSstep (n + 1)
      have hz : z ^ (n + 1 + 1) = S (n + 1 + 1) - S (n + 1) := hstep.symm
      rw [hz]
      ring

private lemma geom_sum_norm_bound {z : ℂ} (hz_norm : ‖z‖ = 1) (hz1 : z ≠ 1) (m : ℕ) :
    ‖∑ i ∈ Finset.range m, z ^ (i + 1)‖ ≤ 2 / ‖z - 1‖ := by
  let S : ℂ := ∑ i ∈ Finset.range m, z ^ (i + 1)
  have hmul : (z - 1) * S = z * (z ^ m - 1) := by
    dsimp [S]
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have hle : ‖z - 1‖ * ‖S‖ ≤ 2 := by
    rw [← norm_mul, hmul, norm_mul, hz_norm, one_mul]
    calc
      ‖z ^ m - 1‖ ≤ ‖z ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ m + 1 := by simp
      _ = 2 := by rw [hz_norm, one_pow]; norm_num
  exact (le_div_iff₀' hpos).mpr hle

private lemma norm_phase (α : ℝ) : ‖OMA.S_mo_322819.phase α‖ = 1 := by
  unfold OMA.S_mo_322819.phase
  rw [show Complex.I * ((2 * Real.pi * α : ℝ) : ℂ) = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I by ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_phase_sub_one_ge (α : ℝ) :
    4 * OMA.S_mo_322819.distanceToInt α ≤ ‖OMA.S_mo_322819.phase α - 1‖ := by
  let k : ℤ := ⌊α + 1 / 2⌋
  let u : ℝ := α - (k : ℝ)
  have hu_ge : -(1 / 2) ≤ u := by
    have hle : (k : ℝ) ≤ α + 1 / 2 := Int.floor_le _
    dsimp [u]
    linarith
  have hu_le : u ≤ 1 / 2 := by
    have hlt : α + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    dsimp [u]
    linarith
  have hd_eq : OMA.S_mo_322819.distanceToInt α = |u| := rfl
  have hphase_eq : OMA.S_mo_322819.phase α = Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) := by
    unfold OMA.S_mo_322819.phase
    have hsplit : Complex.I * ((2 * Real.pi * α : ℝ) : ℂ) =
        ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      have hα : α = u + (k : ℝ) := by dsimp [u]; ring
      rw [hα]
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hdiff : Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) - 1 =
      Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) *
        (2 * Complex.I * ((Real.sin (Real.pi * u) : ℝ) : ℂ)) := by
    have haux : ∀ θ : ℝ, Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1 =
        Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by
      intro θ
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have ha : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hb : (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      rw [ha, hb, Complex.exp_zero]
    rw [show (2 * Real.pi * u : ℝ) = 2 * (Real.pi * u) by ring, haux (Real.pi * u),
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    congr 1
    push_cast
    ring
  rw [hphase_eq, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, hd_eq]
  have hpi_u : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨hu_ge, hu_le⟩
    nlinarith [Real.pi_pos]
  have hjor := Real.mul_abs_le_abs_sin hpi_u
  rw [abs_mul, abs_of_pos Real.pi_pos] at hjor
  have h4 : 2 * |u| ≤ |Real.sin (Real.pi * u)| := by
    calc
      2 * |u| = 2 / Real.pi * (Real.pi * |u|) := by
        field_simp [Real.pi_pos.ne']
      _ ≤ |Real.sin (Real.pi * u)| := hjor
  linarith

theorem main_proof :
    ∀ w : ℝ → ℂ, ContDiff ℝ ⊤ w →
      (∀ k : ℕ, ∃ M : ℝ, ∀ x : ℝ, |x| ^ k * ‖w x‖ ≤ M) →
      ∃ C : ℝ, 0 < C ∧ ∀ α X : ℝ, 0 < X →
        ‖∑ j ∈ Finset.range ⌊X⌋₊,
          w (((j : ℝ) + 1) / X) * OMA.S_mo_322819.phase α ^ (j + 1)‖ ≤
          C * (if OMA.S_mo_322819.distanceToInt α = 0 then X
            else min X (OMA.S_mo_322819.distanceToInt α)⁻¹) := by
  intro w hw _
  have hw_cont : ContinuousOn (fun t : ℝ => ‖w t‖) (Set.Icc 0 1) :=
    hw.continuous.norm.continuousOn
  obtain ⟨tB, -, htB⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hw_cont
  let B : ℝ := ‖w tB‖
  have hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w t‖ ≤ B := fun t ht => htB ht
  have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hdw_cont : Continuous (deriv w) := hw.continuous_deriv (by simp)
  obtain ⟨tK, -, htK⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    hdw_cont.norm.continuousOn
  let K : ℝ := ‖deriv w tK‖
  have hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv w t‖ ≤ K := fun t ht => htK ht
  have hK_nonneg : 0 ≤ K := le_trans (norm_nonneg _) (hK 0 ⟨le_rfl, zero_le_one⟩)
  have hw_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖w s - w t‖ ≤ K * |s - t| := by
    intro s hs t ht
    have hdiff : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ w x := fun x _ =>
      (hw.differentiable (by simp)).differentiableAt
    simpa [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hdiff hK ht hs
  let C : ℝ := max 1 (B + K)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun α X hX => ?_⟩
  let N : ℕ := ⌊X⌋₊
  let z : ℂ := OMA.S_mo_322819.phase α
  have hN_le : (N : ℝ) ≤ X := Nat.floor_le hX.le
  have htriv : ‖∑ j ∈ Finset.range N, w (((j : ℝ) + 1) / X) * z ^ (j + 1)‖ ≤ B * X := by
    calc
      ‖∑ j ∈ Finset.range N, w (((j : ℝ) + 1) / X) * z ^ (j + 1)‖
          ≤ ∑ j ∈ Finset.range N, ‖w (((j : ℝ) + 1) / X) * z ^ (j + 1)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range N, ‖w (((j : ℝ) + 1) / X)‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_pow, norm_phase, one_pow, mul_one]
      _ ≤ ∑ _j ∈ Finset.range N, B := by
          refine Finset.sum_le_sum fun j hj => hB _ ?_
          rw [Finset.mem_range] at hj
          have h1 : (0 : ℝ) ≤ ((j : ℝ) + 1) / X := by positivity
          have h2 : ((j : ℝ) + 1) / X ≤ 1 := by
            rw [div_le_one hX]
            have : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
            push_cast at this
            linarith
          exact ⟨h1, h2⟩
      _ = (N : ℝ) * B := by simp
      _ ≤ X * B := mul_le_mul_of_nonneg_right hN_le hB_nonneg
      _ = B * X := mul_comm _ _
  have hBC : B * X ≤ C * X := mul_le_mul_of_nonneg_right
    (le_trans (le_add_of_nonneg_right hK_nonneg) (le_max_right _ _)) hX.le
  by_cases hd0 : OMA.S_mo_322819.distanceToInt α = 0
  · simp only [hd0, ↓reduceIte]
    exact htriv.trans hBC
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < OMA.S_mo_322819.distanceToInt α :=
      lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0)
    rw [mul_min_of_nonneg _ _ hC_pos.le]
    refine le_min (htriv.trans hBC) ?_
    have hz_norm_ge : 4 * OMA.S_mo_322819.distanceToInt α ≤ ‖z - 1‖ := norm_phase_sub_one_ge α
    have hz1 : z ≠ 1 := by
      intro heq
      rw [heq, sub_self, norm_zero] at hz_norm_ge
      linarith
    have hinv_le : ‖z - 1‖⁻¹ ≤ (4 * OMA.S_mo_322819.distanceToInt α)⁻¹ := by
      rw [inv_le_inv₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz1)) (by positivity)]
      exact hz_norm_ge
    change ‖∑ j ∈ Finset.range N, w (((j : ℝ) + 1) / X) * z ^ (j + 1)‖ ≤
      C * (OMA.S_mo_322819.distanceToInt α)⁻¹
    cases hN : N with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
        exact mul_nonneg hC_pos.le (inv_nonneg.mpr hd_pos.le)
    | succ n =>
        let S : ℕ → ℂ := fun m => ∑ i ∈ Finset.range m, z ^ (i + 1)
        let a : ℕ → ℂ := fun j => w (((j : ℝ) + 1) / X)
        have hS0 : S 0 = 0 := by simp [S]
        have hSstep : ∀ j : ℕ, S (j + 1) - S j = z ^ (j + 1) := by
          intro j
          simp [S, Finset.sum_range_succ]
        have hSbound : ∀ m : ℕ, ‖S m‖ ≤ 2 / ‖z - 1‖ :=
          fun m => geom_sum_norm_bound (norm_phase α) hz1 m
        have hSbound' : ∀ m : ℕ, ‖S m‖ ≤ (2 * OMA.S_mo_322819.distanceToInt α)⁻¹ := by
          intro m
          calc
            ‖S m‖ ≤ 2 * ‖z - 1‖⁻¹ := by simpa [div_eq_mul_inv] using hSbound m
            _ ≤ 2 * (4 * OMA.S_mo_322819.distanceToInt α)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv_le (by norm_num)
            _ = (2 * OMA.S_mo_322819.distanceToInt α)⁻¹ := by
              field_simp [hd_pos.ne']
              ring
        have habel := abel_sum (a := a) (z := z) S hS0 hSstep n
        change ‖∑ j ∈ Finset.range (n + 1), a j * z ^ (j + 1)‖ ≤
          C * (OMA.S_mo_322819.distanceToInt α)⁻¹
        rw [habel]
        have hn_mem : ((n : ℝ) + 1) / X ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨by positivity, ?_⟩
          rw [div_le_one hX]
          have : ((n + 1 : ℕ) : ℝ) = (N : ℝ) := by rw [hN]
          push_cast at this
          linarith
        have ha_end : ‖a n * S (n + 1)‖ ≤ B * (2 * OMA.S_mo_322819.distanceToInt α)⁻¹ := by
          rw [norm_mul]
          exact mul_le_mul (hB _ hn_mem) (hSbound' (n + 1)) (norm_nonneg _) hB_nonneg
        have hsum_mid : ‖∑ j ∈ Finset.range n, (a j - a (j + 1)) * S (j + 1)‖ ≤
            K * (2 * OMA.S_mo_322819.distanceToInt α)⁻¹ := by
          calc
            ‖∑ j ∈ Finset.range n, (a j - a (j + 1)) * S (j + 1)‖
                ≤ ∑ j ∈ Finset.range n, ‖(a j - a (j + 1)) * S (j + 1)‖ := norm_sum_le _ _
            _ ≤ ∑ j ∈ Finset.range n,
                (K / X) * (2 * OMA.S_mo_322819.distanceToInt α)⁻¹ := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [Finset.mem_range] at hj
                rw [norm_mul]
                have hj0 : ((j : ℝ) + 1) / X ∈ Set.Icc (0 : ℝ) 1 := by
                  refine ⟨by positivity, ?_⟩
                  rw [div_le_one hX]
                  have : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
                    exact_mod_cast (by omega : j + 1 ≤ N)
                  push_cast at this
                  linarith
                have hj1 : (((j + 1 : ℕ) : ℝ) + 1) / X ∈ Set.Icc (0 : ℝ) 1 := by
                  refine ⟨by positivity, ?_⟩
                  rw [div_le_one hX]
                  have : ((j + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
                    exact_mod_cast (by omega : j + 2 ≤ N)
                  push_cast at this ⊢
                  linarith
                have hdiff_a : ‖a j - a (j + 1)‖ ≤ K / X := by
                  have h1 := hw_lip (((j : ℝ) + 1) / X) hj0 ((((j + 1 : ℕ) : ℝ) + 1) / X) hj1
                  have hsub : |((j : ℝ) + 1) / X - ((((j + 1 : ℕ) : ℝ) + 1) / X)| = 1 / X := by
                    push_cast
                    rw [show ((j : ℝ) + 1) / X - ((j : ℝ) + 1 + 1) / X = -(1 / X) by ring,
                      abs_neg, abs_of_pos (one_div_pos.mpr hX)]
                  rw [hsub] at h1
                  simpa [a, div_eq_mul_inv] using h1
                exact mul_le_mul hdiff_a (hSbound' (j + 1)) (norm_nonneg _) (div_nonneg hK_nonneg hX.le)
            _ = (n : ℝ) * ((K / X) * (2 * OMA.S_mo_322819.distanceToInt α)⁻¹) := by simp
            _ ≤ X * ((K / X) * (2 * OMA.S_mo_322819.distanceToInt α)⁻¹) := by
                refine mul_le_mul_of_nonneg_right ?_
                  (mul_nonneg (div_nonneg hK_nonneg hX.le) (by positivity))
                have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : n ≤ N)
                linarith
            _ = K * (2 * OMA.S_mo_322819.distanceToInt α)⁻¹ := by
                field_simp [hX.ne']
        calc
          ‖a n * S (n + 1) + ∑ j ∈ Finset.range n, (a j - a (j + 1)) * S (j + 1)‖
              ≤ ‖a n * S (n + 1)‖ + ‖∑ j ∈ Finset.range n, (a j - a (j + 1)) * S (j + 1)‖ :=
                norm_add_le _ _
          _ ≤ B * (2 * OMA.S_mo_322819.distanceToInt α)⁻¹ +
                K * (2 * OMA.S_mo_322819.distanceToInt α)⁻¹ := add_le_add ha_end hsum_mid
          _ = ((B + K) / 2) * (OMA.S_mo_322819.distanceToInt α)⁻¹ := by
                field_simp [hd_pos.ne']
          _ ≤ C * (OMA.S_mo_322819.distanceToInt α)⁻¹ := by
                refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hd_pos.le)
                have : (B + K) / 2 ≤ B + K := by linarith
                exact this.trans (le_max_right _ _)

end

end OMA.P_mo_322819

theorem OMA.solution : type_of% @OMA.S_mo_322819.main :=
  OMA.P_mo_322819.main_proof
