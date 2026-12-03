import Mathlib

namespace OMA.S_mo_233326

open Set

theorem main :
    ∀ (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ)
      (L L_q L_v v H : ℝ → ℝ × ℝ → ℝ) (X_H φ : ℝ → ℝ × ℝ → ℝ × ℝ),
      (∀ x y, ∃ dX > (0 : ℝ), HasDerivAt (fun y' => (F (x, y')).1) dX y) →
      (∀ x y, HasFDerivAt S
        ((-y) • ContinuousLinearMap.fst ℝ ℝ ℝ + (F (x, y)).2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (x, (F (x, y)).1)) →
      Continuous (Function.uncurry L) →
      Continuous (Function.uncurry L_q) →
      Continuous (Function.uncurry L_v) →
      (∀ t q v', HasFDerivAt (L t)
        ((L_q t (q, v')) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (L_v t (q, v')) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (q, v')) →
      (∀ x₀ x₁, ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => L_v s (x₀ + s * (x₁ - x₀), x₁ - x₀))
          (L_q t (x₀ + t * (x₁ - x₀), x₁ - x₀)) t) →
      (∀ x₀ x₁, S (x₀, x₁) = ∫ t in (0 : ℝ)..1, L t (x₀ + t * (x₁ - x₀), x₁ - x₀)) →
      (∀ t q p, L_v t (q, v t (q, p)) = p) →
      (∀ t q w, v t (q, L_v t (q, w)) = w) →
      (∀ t q p, DifferentiableAt ℝ (v t) (q, p)) →
      (∀ t q p, H t (q, p) = p * v t (q, p) - L t (q, v t (q, p))) →
      (∀ t q p, HasFDerivAt (H t)
        ((-(X_H t (q, p)).2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (X_H t (q, p)).1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (q, p)) →
      (∀ R : ℝ, ∃ K : NNReal, ∀ t ∈ Icc (0 : ℝ) 1,
        LipschitzOnWith K (X_H t) (Metric.closedBall 0 R)) →
      (∀ z, φ 0 z = z) →
      (∀ z, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => φ s z) (X_H t (φ t z)) t) →
      ∀ z, φ 1 z = F z := by
  sorry

end OMA.S_mo_233326
