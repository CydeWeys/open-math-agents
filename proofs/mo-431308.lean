import OMAStatements.S_mo_431308

open OMA.S_mo_431308 MeasureTheory Set Filter
open scoped Topology

private lemma tail_zero_of_le {n : ℕ} {δ : ℝ} (hδ : 1 / ((n : ℝ) + 1) ≤ δ) :
    tail (fun n t => Set.indicator (Ico (0 : ℝ) (1 / ((n : ℝ) + 1))) (fun _ => ((n : ℂ) + 1)) t) n δ = 0 := by
  unfold tail
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have ht0 : 0 ≤ t := ht.1.1
  have htabs : δ < |t| := ht.2.1
  rw [abs_of_nonneg ht0] at htabs
  have hnot : t ∉ Ico (0 : ℝ) (1 / ((n : ℝ) + 1)) := fun h => not_lt_of_ge (hδ.trans_lt htabs).le h.2
  simp only [Set.indicator_of_notMem hnot, norm_zero]

theorem OMA.solution : type_of% @OMA.S_mo_431308.main := by
  let k : ℕ → ℝ → ℂ := fun n =>
    Set.indicator (Ico (0 : ℝ) (1 / ((n : ℝ) + 1))) (fun _ => ((n : ℂ) + 1))
  refine ⟨k, 1 / 2, ⟨?_, ?_, ⟨1, ?_⟩, ?_⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro n
    refine (integrableOn_indicator_iff measurableSet_Ico).mpr ?_
    have hvol : volume (Ico (0 : ℝ) (1 / ((n : ℝ) + 1)) ∩ Ico 0 1) ≠ ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_Ico_lt_top |>.ne
    exact integrableOn_const hvol
  · intro n
    have hsub : Ico (0 : ℝ) (1 / ((n : ℝ) + 1)) ⊆ Ico 0 1 := by
      intro t ht
      refine ⟨ht.1, ht.2.trans_le ?_⟩
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    rw [setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right hsub,
      setIntegral_const, Complex.real_smul, Measure.real_def, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal (by positivity)]
    push_cast
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    field_simp [hn]
  · intro n
    have hsub : Ico (0 : ℝ) (1 / ((n : ℝ) + 1)) ⊆ Ico 0 1 := by
      intro t ht
      refine ⟨ht.1, ht.2.trans_le ?_⟩
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have hnorm : (fun t => ‖k n t‖) =
        Set.indicator (Ico (0 : ℝ) (1 / ((n : ℝ) + 1))) (fun _ => (n : ℝ) + 1) := by
      ext t
      by_cases ht : t ∈ Ico (0 : ℝ) (1 / ((n : ℝ) + 1))
      · dsimp [k]
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht,
          show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · dsimp [k]
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, norm_zero]
    rw [hnorm, setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right hsub,
      setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal (by positivity)]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hn]
  · intro δ hδ
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine Eventually.mono (eventually_ge_atTop N) fun n hn => (tail_zero_of_le ?_).symm
    have hn_gt : 1 / δ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    rw [one_div] at hn_gt ⊢
    exact inv_le_of_inv_le₀ hδ.1 hn_gt.le
  · intro δ hδ
    refine tendsto_const_nhds.congr' ?_
    refine Eventually.mono (hδ.and (eventually_ge_atTop 1)) fun n ⟨⟨h1, _⟩, hn1⟩ => (tail_zero_of_le ?_).symm
    have hsqrt : (n : ℝ) ^ (1 / 2 : ℝ) < (n : ℝ) + 1 := by
      have h_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hsq : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < ((n : ℝ) + 1) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_nonneg]
        norm_num
        nlinarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn1]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
    have hlt : 1 / ((n : ℝ) + 1) < 1 / (n : ℝ) ^ (1 / 2 : ℝ) :=
      one_div_lt_one_div_of_lt hpow_pos hsqrt
    exact (hlt.trans h1).le
