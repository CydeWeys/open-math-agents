import Mathlib

/-!
# Characterization of polynomials f(x) such that f(x^2) = g(x) * g(-x)

Source: https://mathoverflow.net/questions/123122 (Max Alekseyev, 27 Feb 2013)

## The problem (as the source states it)

How to characterize polynomials $f(x)$ with rational coefficients such that
$f(x^2) = g(x) \cdot g(-x)$ where $g(x)$ is also a polynomial with rational coefficients?

## Formalization notes

* $f$ and $g$ are polynomials in $\mathbb{Q}[X]$.
* The condition $f(x^2) = g(x) \cdot g(-x)$ holds if and only if:
  1. $(-1)^k c_k$ is a square in $\mathbb{Q}$, where $k = f.\mathrm{natTrailingDegree}$ and
     $c_k = f.\mathrm{trailingCoeff}$ is the lowest nonzero coefficient (vacuously true when $f = 0$);
  2. every irreducible factor $p \in \mathbb{Q}[X]$ for which $p(X^2)$ remains irreducible over
     $\mathbb{Q}$ divides $f$ to an even multiplicity, expressed without auxiliary valuation
     functions as $\forall m, p^{2m+1} \mid f \to p^{2m+2} \mid f$.
-/

namespace OMA.S_mo_123122

open Polynomial

/-- A polynomial `f : ℚ[X]` satisfies `f(X^2) = g(X) * g(-X)` for some `g : ℚ[X]` if and only
if `(-1) ^ f.natTrailingDegree * f.trailingCoeff` is a square in `ℚ` and every irreducible
`p : ℚ[X]` such that `p(X^2)` stays irreducible divides `f` to an even multiplicity. -/
theorem main : ∀ f : ℚ[X],
    (∃ g : ℚ[X], f.comp (X ^ 2) = g * g.comp (-X)) ↔
      IsSquare ((-1 : ℚ) ^ f.natTrailingDegree * f.trailingCoeff) ∧
        ∀ p : ℚ[X], Irreducible p → Irreducible (p.comp (X ^ 2)) →
          ∀ m : ℕ, p ^ (2 * m + 1) ∣ f → p ^ (2 * m + 2) ∣ f := by
  sorry

end OMA.S_mo_123122
