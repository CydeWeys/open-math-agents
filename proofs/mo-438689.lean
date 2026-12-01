import OMAStatements.S_mo_438689

open Filter MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438689.main) := by
  intro H
  have hadm : OMA.S_mo_438689.IsAdmissibleSolution 1 1 1
      (fun t => Real.exp (-t)) (fun _ => 0) (fun t => 1 - Real.exp (-t)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _
      refine ⟨?_, ?_, ?_⟩
      · exact (hasDerivAt_neg t).exp.congr_deriv (by ring)
      · simpa using hasDerivAt_const t (0 : ℝ)
      · exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_neg t).exp).congr_deriv (by ring)
    · intro t ht
      refine ⟨Real.exp_nonneg _, le_rfl, ?_⟩
      linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 ht)]
    · simp
    · have hexp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero
      rw [nhds_prod_eq, nhds_prod_eq]
      refine hexp.prodMk (tendsto_const_nhds.prodMk ?_)
      simpa using tendsto_const_nhds.sub hexp
    · simpa using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
    · exact integrableOn_zero
  have heq := H 1 1 1 one_pos one_pos one_pos
    (fun t => Real.exp (-t)) (fun _ => 0) (fun t => 1 - Real.exp (-t)) hadm
  have hint : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := integral_exp_neg_Ioi_zero
  rw [hint] at heq
  simp at heq
