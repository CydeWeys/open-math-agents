import Mathlib

/-!
# Hardness results for approximating Holder continuous functions

Source: https://mathoverflow.net/questions/353708

Let `f ∈ Lip^{L, α}[a, b]` with `0 < α < 1`, such that `f ∉ Lip^{L, α + ε}[a, b]` for all
`ε > 0` and the set of points in `[a, b]` where `f` is not `C^∞` is infinite. Let `f_h ∈ C^L`
be a uniform polynomial spline of degree at most `L + 1` interpolating `f` at the knots
`a + i * h` (`h = (b - a) / N`) and satisfying the standard upper bound
`‖f - f_h‖_∞ ≤ C * h^(α + L)`.

The question asks whether there must exist a matching lower bound constant `C₁ > 0` such that
`‖f - f_h‖_∞ ≥ C₁ * h^(α + L)` for all sufficiently fine meshes `h = (b - a) / N`.
-/

namespace OMA.S_mo_353708

/-- `f ∈ Lip^{L, α}[a, b]`: `f` is `C^L` on `[a, b]` and its `L`-th derivative within `[a, b]`
is `α`-Holder continuous on `[a, b]`. -/
def InLip (L : ℕ) (α a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ L f (Set.Icc a b) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
    |iteratedDerivWithin L f (Set.Icc a b) x - iteratedDerivWithin L f (Set.Icc a b) y| ≤
      C * |x - y| ^ α

/-- `g` is a `C^L` piecewise polynomial spline of degree at most `L + 1` on `[a, b]` with
`N` uniform subintervals that interpolates `f` at the knots `a + i * (b - a) / N`. -/
def IsUniformSpline (L : ℕ) (a b : ℝ) (N : ℕ) (f g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ L g (Set.Icc a b) ∧
  (∀ i : Fin (N + 1), g (a + (i : ℝ) * ((b - a) / N)) = f (a + (i : ℝ) * ((b - a) / N))) ∧
  ∀ i : Fin N, ∃ p : Polynomial ℝ, p.natDegree ≤ L + 1 ∧
    ∀ x ∈ Set.Icc (a + (i : ℝ) * ((b - a) / N)) (a + ((i : ℝ) + 1) * ((b - a) / N)),
      g x = p.eval x

theorem main :
    ∀ (L : ℕ) (a b : ℝ), a < b →
      ∀ (α : ℝ), 0 < α → α < 1 →
        ∀ (f : ℝ → ℝ),
          InLip L α a b f →
          (∀ ε : ℝ, 0 < ε → ¬ InLip L (α + ε) a b f) →
          {x ∈ Set.Icc a b | ¬ ContDiffAt ℝ (⊤ : ℕ∞) f x}.Infinite →
          ∀ (g : ℕ → ℝ → ℝ),
            (∀ N : ℕ, 0 < N → IsUniformSpline L a b N f (g N)) →
            (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
              sSup ((fun x => |f x - g N x|) '' Set.Icc a b) ≤
                C * ((b - a) / N) ^ (α + L)) →
            ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < N →
              C₁ * ((b - a) / N) ^ (α + L) ≤
                sSup ((fun x => |f x - g N x|) '' Set.Icc a b) := by
  sorry

end OMA.S_mo_353708
