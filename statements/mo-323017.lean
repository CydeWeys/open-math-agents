import Mathlib

namespace OMA.S_mo_323017

open MeasureTheory

def thueMorse : ℕ → ℝ
  | 0 => 1
  | n + 1 => if (n + 1) % 2 = 0 then thueMorse ((n + 1) / 2) else -thueMorse ((n + 1) / 2)

noncomputable def G (N : ℕ) (q : AddCircle (2 * Real.pi)) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (thueMorse n : ℂ) * fourier (n : ℤ) q

noncomputable def S (N : ℕ) (q : AddCircle (2 * Real.pi)) : ℝ :=
  (N : ℝ)⁻¹ * ‖G N q‖ ^ 2

noncomputable def muN (N : ℕ) : Measure (AddCircle (2 * Real.pi)) :=
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  AddCircle.haarAddCircle.withDensity (fun q => ENNReal.ofReal (S N q))

theorem main :
    ∃ μ : ProbabilityMeasure (AddCircle (2 * Real.pi)),
      ∀ f : C(AddCircle (2 * Real.pi), ℝ),
        Filter.Tendsto (fun N => ∫ q, f q ∂(muN N)) Filter.atTop
          (nhds (∫ q, f q ∂(μ : Measure (AddCircle (2 * Real.pi))))) := by
  sorry

end OMA.S_mo_323017
