import Mathlib

/-!
# Boundedness of moments under bounded spectral norm linear transformations

Source: https://mathoverflow.net/questions/440706 (user111111, 14 Feb 2023)

## The problem (as the source states it)

Suppose the random vector $y = (Y_1, \dots, Y_p)^\top$ satisfies $\mathbb{E}(Y_i) = 0$,
$\mathbb{E}(Y_i^2) = 1$, $\mathrm{Cov}(Y_i, Y_j) = 0$ for $i \neq j$, and
$\sup_{p \ge 1} \mathbb{E}(Y_i^m) < \infty$ for every $m \ge 1$ and $1 \le i \le p$.
Suppose $A_p$ is a $p \times p$ matrix with $\sup_{p \ge 1} \|A_p\|_2 < \infty$, and set
$\tilde{y} = A_p y$. Does $\sup_{p \ge 1} \mathbb{E}(\tilde{Y}_i^m) < \infty$ hold for every
$m \ge 1$ and $1 \le i \le p$?

## Formalization notes

* Index $p$ ranges over `ℕ` via `Fin (p + 1)`, so dimension is `p + 1 ≥ 1`.
* Each dimension `p` has a probability space `(Ω p, μ p)` and measurable random variables
  `Y p i : Ω p → ℝ` with zero mean, unit variance, zero pairwise covariance, and uniformly
  bounded `m`-th absolute moments (`Integrable` for all powers).
* The spectral norm bound `sup_p ‖A_p‖_2 ≤ |B| < ∞` is stated directly via
  `‖A_p x‖_2^2 ≤ B^2 ‖x‖_2^2` for all `x : Fin (p + 1) → ℝ`.
* The question asks whether for every `m ≥ 1` and coordinate `k`, the `m`-th moment of the
  `k`-th coordinate of `A_p Y_p` is bounded uniformly over `p ≥ k`.
-/

namespace OMA.S_mo_440706

open MeasureTheory

/-- Question: if `Y p` is a sequence of zero-mean, unit-variance, pairwise uncorrelated random
vectors in `ℝ^(p+1)` with uniformly bounded moments of all orders and `A p` has uniformly bounded
spectral norm, must all moments of every coordinate of `A p Y p` be uniformly bounded? -/
theorem main :
    ∀ (Ω : ℕ → Type) (mΩ : ∀ p, MeasurableSpace (Ω p)) (μ : ∀ p, Measure (Ω p)),
      (∀ p, IsProbabilityMeasure (μ p)) →
      ∀ (Y : ∀ p, Fin (p + 1) → Ω p → ℝ),
        (∀ p i, Measurable (Y p i)) →
        (∀ p i m, Integrable (fun ω => |Y p i ω| ^ m) (μ p)) →
        (∀ p i, ∫ ω, Y p i ω ∂(μ p) = 0) →
        (∀ p i, ∫ ω, (Y p i ω) ^ 2 ∂(μ p) = 1) →
        (∀ p i j, i ≠ j → ∫ ω, Y p i ω * Y p j ω ∂(μ p) = 0) →
        (∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, ∀ p (i : Fin (p + 1)),
          ∫ ω, |Y p i ω| ^ m ∂(μ p) ≤ C) →
        ∀ (A : ∀ p, Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ),
          (∃ B : ℝ, ∀ p (x : Fin (p + 1) → ℝ),
            ∑ i : Fin (p + 1), (∑ j : Fin (p + 1), A p i j * x j) ^ 2 ≤
              B ^ 2 * ∑ j : Fin (p + 1), (x j) ^ 2) →
          ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, ∃ C : ℝ, ∀ p (hk : k ≤ p),
            ∫ ω, (∑ j : Fin (p + 1), A p ⟨k, Nat.lt_succ_of_le hk⟩ j * Y p j ω) ^ m ∂(μ p) ≤ C := by
  sorry

end OMA.S_mo_440706
