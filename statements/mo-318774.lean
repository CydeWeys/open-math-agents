import Mathlib

/-!
# Second moment of ranks in the Plackett-Luce model

Source: https://mathoverflow.net/questions/318774

Suppose $R$ is a random permutation of $\{1, \dots, n\}$ distributed according to
the Plackett-Luce proportional ranking model with positive item weights
$\pi_1, \dots, \pi_n$ summing to $1$: the probability of ordering
$\sigma \in S_n$ (where $\sigma(r)$ is the item at $0$-based rank $r$, so item $i$
has $1$-based rank $R_i = \sigma^{-1}(i) + 1$) is
$$\prod_{r=0}^{n-1} \frac{\pi_{\sigma(r)}}{\sum_{s=r}^{n-1} \pi_{\sigma(s)}}.$$

We establish the closed-form formula for the second moment $\mathbb{E}[R_i R_j]$
for all $i, j \in \{0, \dots, n-1\}$, both on the diagonal ($i = j$) and off the
diagonal ($i \neq j$), via the Plackett-Luce marginalization property onto
$2$-, $3$-, and $4$-element subsets.
-/

namespace OMA.S_mo_318774

/-- The Plackett-Luce probability of ordering `σ : Equiv.Perm (Fin n)` with weights `π`,
where `σ r` is the item placed at 0-based rank `r`. -/
noncomputable def plProb {n : ℕ} (π : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ r : Fin n, π (σ r) / ∑ s ∈ Finset.Ici r, π (σ s)

/-- The expected 1-based rank of item `i` under the Plackett-Luce distribution with weights `π`. -/
noncomputable def expectedRank {n : ℕ} (π : Fin n → ℝ) (i : Fin n) : ℝ :=
  1 + ∑ k ∈ Finset.univ.erase i, π k / (π i + π k)

/-- Closed-form formula for the second moment `E[R_i R_j]` of 1-based ranks
`R_i = (σ.symm i : ℕ) + 1` in the Plackett-Luce model. -/
theorem main : ∀ (n : ℕ) (π : Fin n → ℝ), (∀ k, 0 < π k) → (∑ k, π k = 1) →
    ∀ (i j : Fin n),
    ∑ σ : Equiv.Perm (Fin n),
      plProb π σ * (((σ.symm i : ℕ) : ℝ) + 1) * (((σ.symm j : ℕ) : ℝ) + 1) =
    expectedRank π i * expectedRank π j +
      if i = j then
        (∑ k ∈ Finset.univ.erase i, π i * π k / (π i + π k) ^ 2) +
        ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
          π i * π k * π l / ((π i + π k) * (π i + π l) * (π i + π k + π l))
      else
        -(π i * π j / (π i + π j) ^ 2) -
        2 * ∑ k ∈ (Finset.univ.erase i).erase j,
          π i * π j * π k ^ 2 /
            ((π i + π j) * (π i + π k) * (π j + π k) * (π i + π j + π k)) := by
  sorry

end OMA.S_mo_318774
