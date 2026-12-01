import OMAStatements.S_mo_395137
import Mathlib

open OMA.S_mo_395137 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_395137.main := by
  intro u hu1 _ hcont_t hcont_xx hpos hpde
  let g : ℝ → ℝ := fun t => deriv (fun x => deriv (fun y => u t y) x) 0
  let h : ℝ → ℝ := fun t => deriv (fun s => u s 0) t
  have h1_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, deriv (fun y => u 1 y) x = 0 := by
    intro x hx
    have heq : (fun y => u 1 y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => hu1 y hy
    rw [heq.deriv_eq, deriv_const]
  have hg1 : g 1 = 0 := by
    have heq : (fun x => deriv (fun y => u 1 y) x) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) h1_deriv
    dsimp [g]
    rw [heq.deriv_eq, deriv_const]
  have heq_exp : ∀ t ∈ Set.Ioo (0 : ℝ) 1, -g t = Real.exp (2 * h t) := by
    intro t ht
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hlog := hpde t ht 0 h0
    have hgt := hpos t ht 0 h0
    dsimp [g, h]
    rw [hlog, Real.exp_log hgt]
  haveI : (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨by norm_num, le_rfl⟩
  have htend1 : Tendsto (fun t => -g t) (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)) (𝓝 (-g 1)) :=
    hcont_xx.neg.continuousWithinAt.tendsto
  have htend2 : Tendsto (fun t => Real.exp (2 * h t))
      (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)) (𝓝 (Real.exp (2 * h 1))) :=
    (Real.continuous_exp.comp (continuous_const.mul hcont_t)).continuousWithinAt.tendsto
  have htend2' : Tendsto (fun t => -g t)
      (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)) (𝓝 (Real.exp (2 * h 1))) :=
    htend2.congr' (eventually_nhdsWithin_of_forall fun t ht => (heq_exp t ht).symm)
  have heq : -g 1 = Real.exp (2 * h 1) := tendsto_nhds_unique htend1 htend2'
  rw [hg1, neg_zero] at heq
  exact (Real.exp_pos (2 * h 1)).ne heq
