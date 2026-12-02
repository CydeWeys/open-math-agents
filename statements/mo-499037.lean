import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.S_mo_499037

noncomputable def birthTime (ω : List ℕ → ℝ × ℕ) : List ℕ → ℝ
  | [] => 0
  | _ :: v => birthTime ω v + (ω v).1

def isAlive (ω : List ℕ → ℝ × ℕ) : List ℕ → Prop
  | [] => True
  | i :: v => isAlive ω v ∧ i < (ω v).2

theorem main :
    ∀ (G : Measure ℝ) [IsProbabilityMeasure G],
      (∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ x ≤ 0, g x = 0) ∧ G = volume.withDensity g) →
    ∀ (L : ℕ → Measure ℕ) [∀ n, IsProbabilityMeasure (L n)],
      Filter.Tendsto (fun j : ℕ => Filter.limsup (fun n => (L n (Set.Ioi j)).toReal) Filter.atTop)
        Filter.atTop (nhds 0) →
    ∀ T : ℝ, 0 < T →
      Filter.Tendsto
        (fun j : ℕ => Filter.limsup
          (fun n => (Measure.infinitePi (fun _ : List ℕ => G.prod (L n))
            { ω : List ℕ → ℝ × ℕ |
              (j : ℕ∞) < Set.encard { v : List ℕ | isAlive ω v ∧ birthTime ω v < T } }).toReal)
          Filter.atTop)
        Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_499037
