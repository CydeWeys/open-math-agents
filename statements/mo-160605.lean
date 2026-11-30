import Mathlib

/-!
# Absolute convergence of logarithm of power series with strictly decreasing probability coefficients

Source: https://mathoverflow.net/questions/160605

Let `G(z) = ∑_{i=0}^∞ p_i z^i` be a probability generating function with `0 ≤ p_i ≤ 1`,
`∑_{i=0}^∞ p_i = 1`, and `p_0 > p_1 > p_2 > ⋯`. If `ln G(z) = ∑_{i=0}^∞ q_i z^i` for `|z| ≤ 1`,
then `∑_{i=0}^∞ |q_i| < ∞`.
-/

namespace OMA.S_mo_160605

theorem main :
    ∀ (p q : ℕ → ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      HasSum p 1 →
      StrictAnti p →
      (∀ x : ℝ, |x| ≤ 1 →
        HasSum (fun i => q i * x ^ i) (Real.log (∑' i, p i * x ^ i))) →
      Summable (fun i => |q i|) := by
  sorry

end OMA.S_mo_160605
