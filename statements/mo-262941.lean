import Mathlib

/-!
# Converse on the rectifiability of products of rectifiable sets

Source: https://mathoverflow.net/questions/262941

Let `1 ≤ k ≤ m` and `1 ≤ l ≤ n` be integers, `μH[d]` the `d`-dimensional Hausdorff measure, and
`E ⊆ ℝ^m` (modeled as `EuclideanSpace ℝ (Fin m)`). Following Federer (Geometric Measure Theory,
3.2.14, 3.2.23) and the question:

1. `E` is `k`-rectifiable (`IsKRectifiable k E`) if `E = f '' C` for some bounded `C ⊆ ℝ^k` and
   Lipschitz map `f` on `C`.
2. `E` is countably `k`-rectifiable (`IsCountablyKRectifiable k E`) if `E` is a countable union of
   `k`-rectifiable sets.
3. `E` is countably `(H^k, k)`-rectifiable (`IsCountablyHausdorffRectifiable k E`) if there exists
   a countably `k`-rectifiable set `K ⊆ ℝ^m` with `μH[k] (E \ K) = 0`.
4. `E` is `(H^k, k)`-rectifiable (`IsHausdorffRectifiable k E`) if it is countably
   `(H^k, k)`-rectifiable and `μH[k] E < ∞`.

We formalize the strongest hypothesis and weakest conclusion asked in the post: if a Borel
`(H^k, k)`-rectifiable set `E ⊆ ℝ^m` has the property that for all `1 ≤ l ≤ n` and every Borel
`(H^l, l)`-rectifiable set `F ⊆ ℝ^n`, the product `E × F ⊆ ℝ^(m + n)` is
`(H^(k + l), k + l)`-rectifiable, must `E` be countably `k`-rectifiable?
-/

namespace OMA.S_mo_262941

open MeasureTheory
open scoped NNReal ENNReal

/-- A subset `E ⊆ ℝ^m` is `k`-rectifiable if it is the image of a bounded subset of `ℝ^k` under a
Lipschitz map. -/
def IsKRectifiable {m : ℕ} (k : ℕ) (E : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ (C : Set (EuclideanSpace ℝ (Fin k))) (K : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)),
    Bornology.IsBounded C ∧ LipschitzOnWith K f C ∧ E = f '' C

/-- A subset `E ⊆ ℝ^m` is countably `k`-rectifiable if it is a countable union of `k`-rectifiable
sets. -/
def IsCountablyKRectifiable {m : ℕ} (k : ℕ) (E : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ S : ℕ → Set (EuclideanSpace ℝ (Fin m)),
    (∀ i, IsKRectifiable k (S i)) ∧ E = ⋃ i, S i

/-- A subset `E ⊆ ℝ^m` is countably `(H^k, k)`-rectifiable if it agrees with a countably
`k`-rectifiable set up to a set of `k`-dimensional Hausdorff measure zero. -/
def IsCountablyHausdorffRectifiable {m : ℕ} (k : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ K : Set (EuclideanSpace ℝ (Fin m)),
    IsCountablyKRectifiable k K ∧ μH[(k : ℝ)] (E \ K) = 0

/-- A subset `E ⊆ ℝ^m` is `(H^k, k)`-rectifiable if it is countably `(H^k, k)`-rectifiable and has
finite `k`-dimensional Hausdorff measure. -/
def IsHausdorffRectifiable {m : ℕ} (k : ℕ) (E : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsCountablyHausdorffRectifiable k E ∧ μH[(k : ℝ)] E < ⊤

/-- The Cartesian product of `E ⊆ ℝ^m` and `F ⊆ ℝ^n` embedded in `ℝ^(m + n)`. -/
def prodSet {m n : ℕ} (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin (m + n))) :=
  {z | (WithLp.toLp 2 fun i : Fin m => z (Fin.castAdd n i)) ∈ E ∧
       (WithLp.toLp 2 fun j : Fin n => z (Fin.natAdd m j)) ∈ F}

/-- Proposed converse to Federer 3.2.23: if a Borel `(H^k, k)`-rectifiable set `E ⊆ ℝ^m` satisfies
that `E × F` is `(H^(k + l), k + l)`-rectifiable for all `1 ≤ l ≤ n` and every Borel
`(H^l, l)`-rectifiable `F ⊆ ℝ^n`, then `E` is countably `k`-rectifiable. -/
theorem main :
    ∀ (k m : ℕ), 1 ≤ k → k ≤ m →
      ∀ (E : Set (EuclideanSpace ℝ (Fin m))),
        MeasurableSet E → IsHausdorffRectifiable k E →
        (∀ (l n : ℕ), 1 ≤ l → l ≤ n →
          ∀ (F : Set (EuclideanSpace ℝ (Fin n))),
            MeasurableSet F → IsHausdorffRectifiable l F →
            IsHausdorffRectifiable (k + l) (prodSet E F)) →
        IsCountablyKRectifiable k E := by
  sorry

end OMA.S_mo_262941
