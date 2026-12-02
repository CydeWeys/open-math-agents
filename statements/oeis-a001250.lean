import Mathlib

namespace OMA.S_oeis_a001250

def isUpDown (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, ∀ h : (i : ℕ) + 1 < n,
    if (i : ℕ) % 2 = 0 then σ i < σ ⟨i + 1, h⟩ else σ ⟨i + 1, h⟩ < σ i

def isDownUp (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, ∀ h : (i : ℕ) + 1 < n,
    if (i : ℕ) % 2 = 0 then σ ⟨i + 1, h⟩ < σ i else σ i < σ ⟨i + 1, h⟩

noncomputable def altPermCount (n : ℕ) : ℕ :=
  letI := Classical.decPred (fun σ : Equiv.Perm (Fin n) => isUpDown n σ ∨ isDownUp n σ)
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => isUpDown n σ ∨ isDownUp n σ)).card

noncomputable def cfStep (k : ℕ) (tNext : PowerSeries ℚ) : PowerSeries ℚ :=
  1 - (((k + 1 : ℚ) * (k + 2 : ℚ)) • PowerSeries.X ^ 2) *
    ((((k + 1 : ℚ) * (k + 2 : ℚ)) • PowerSeries.X ^ 2) -
      (2 : ℚ) • ((1 - (k + 1 : ℚ) • PowerSeries.X) * (1 - (k + 2 : ℚ) • PowerSeries.X)) *
        tNext⁻¹)⁻¹

theorem main :
    ∃ T : ℕ → PowerSeries ℚ,
      (∀ k : ℕ, PowerSeries.constantCoeff (T k) ≠ 0 ∧ T k = cfStep k (T (k + 1))) ∧
      (∀ T' : ℕ → PowerSeries ℚ,
        (∀ k : ℕ, PowerSeries.constantCoeff (T' k) ≠ 0 ∧ T' k = cfStep k (T' (k + 1))) →
        T' = T) ∧
      (2 : ℚ) • (T 0 * (1 - PowerSeries.X)⁻¹) - 1 =
        PowerSeries.mk (fun n => (altPermCount (n + 1) : ℚ)) := by
  sorry

end OMA.S_oeis_a001250
