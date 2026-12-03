import Mathlib

namespace OMA.S_mo_357204

noncomputable def besselJ (ν : ℂ) (z : ℝ) : ℂ :=
  ∑' k : ℕ, ((-1 : ℂ) ^ k / ((Nat.factorial k : ℂ) * Complex.Gamma (ν + (k : ℂ) + 1))) *
    ((z / 2 : ℝ) : ℂ) ^ (ν + (2 * k : ℂ))

noncomputable def hankelH1 (ν : ℂ) (z : ℝ) : ℂ :=
  (besselJ (-ν) z - Complex.exp (-Complex.I * Real.pi * ν) * besselJ ν z) /
    (Complex.I * Complex.sin (Real.pi * ν))

theorem main :
    ∀ (z θ : ℝ), 0 < z → Real.pi / 3 < θ → θ < Real.pi / 2 →
      Filter.Tendsto
        (fun r : ℝ =>
          let ν : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
          hankelH1 ν z / besselJ ν z)
        Filter.atTop (nhds (2 : ℂ)) := by
  sorry

end OMA.S_mo_357204
