import OMAStatements.S_mo_272369
import Mathlib

open OMA.S_mo_272369

theorem OMA.solution : type_of% @OMA.S_mo_272369.main := by
  intro n k
  let e : Fin (n + k) ≃ Fin (k + n) := finCongr (add_comm n k)
  let φ : Equiv.Perm (Fin (n + k)) ≃ Equiv.Perm (Fin (k + n)) :=
    (Equiv.inv (Equiv.Perm (Fin (n + k)))).trans (Equiv.permCongr e)
  refine Finset.card_bij (fun π _ => φ π) ?_ ?_ ?_
  · intro π hπ
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro i
    let j : Fin (n + k) := π⁻¹ (e.symm i)
    have hj := hπ j
    have hij : (π j : ℕ) = (i : ℕ) := by
      simp [j, e]
    have hval : ((φ π i : ℕ) : ℤ) = ((j : ℕ) : ℤ) := by
      simp [φ, j, e]
    rw [hval]
    have hjval : ((π j : ℕ) : ℤ) = ((i : ℕ) : ℤ) := congrArg Int.ofNat hij
    omega
  · intro π₁ _ π₂ _ h
    exact φ.injective h
  · intro σ hσ
    refine ⟨φ.symm σ, ?_, φ.apply_symm_apply σ⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro j
    let i : Fin (k + n) := σ⁻¹ (e j)
    have hi := hσ i
    have hij : (σ i : ℕ) = (j : ℕ) := by
      simp [i, e]
    have hinv : (φ.symm σ) j = e.symm (σ⁻¹ (e j)) := by
      change ((e.symm.permCongr σ).symm) j = e.symm (σ⁻¹ (e j))
      rw [Equiv.symm_apply_eq]
      simp [e]
    have hval : ((φ.symm σ j : ℕ) : ℤ) = ((i : ℕ) : ℤ) := by
      rw [hinv]
      simp [i, e]
    rw [hval]
    have hival : ((σ i : ℕ) : ℤ) = ((j : ℕ) : ℤ) := congrArg Int.ofNat hij
    omega
