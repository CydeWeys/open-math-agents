import Mathlib

/-!
# Algebraically independent irrational numbers with rational power

Source: https://mathoverflow.net/questions/472302

Question (MathOverflow 472302, Ali Taghavi). Are there two algebraically independent irrational
numbers `α, β` such that `α ^ β` is a rational number?

`main` states the affirmative answer in `ℝ` using `Irrational`, `AlgebraicIndependent ℚ ![α, β]`,
and real exponentiation `Real.rpow` (`α ^ β`).
-/

namespace OMA.S_mo_472302

/-- There exist two algebraically independent irrational real numbers `α` and `β` whose real power
`α ^ β` is rational. -/
theorem main :
    ∃ alpha beta : ℝ,
      Irrational alpha ∧ Irrational beta ∧
      AlgebraicIndependent ℚ ![alpha, beta] ∧
      ∃ q : ℚ, alpha ^ beta = (q : ℝ) := by
  sorry

end OMA.S_mo_472302
