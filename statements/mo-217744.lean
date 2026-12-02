import Mathlib

namespace OMA.S_mo_217744

noncomputable def studentDensity (v x : ℝ) : ℝ :=
  (1 + x ^ 2) ^ (-(v + 1) / 2)

noncomputable def charFun (v t : ℝ) : ℂ :=
  ((∫ x : ℝ, studentDensity v x : ℝ)⁻¹ : ℂ) *
    ∫ x : ℝ, (studentDensity v x : ℂ) * Complex.exp (Complex.I * t * x)

noncomputable def charExp (v t : ℝ) : ℝ :=
  -Real.log (charFun v t).re

noncomputable def blumenthalGetoorIndex (v : ℝ) : ℝ :=
  sInf {p : ℝ | 0 < p ∧
    Filter.Tendsto (fun t : ℝ => charExp v t / |t| ^ p) (Filter.cocompact ℝ) (nhds 0)}

theorem main : ∀ v : ℝ, 0 < v → blumenthalGetoorIndex v = 1 := by
  sorry

end OMA.S_mo_217744
