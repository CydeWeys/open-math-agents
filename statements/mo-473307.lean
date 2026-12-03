import Mathlib

namespace OMA.S_mo_473307

abbrev PuncturedPlane := { z : ℂ // z ≠ 0 }

def orbitClosure (f : PuncturedPlane → PuncturedPlane) (z₀ : PuncturedPlane) :
    Set PuncturedPlane :=
  closure (Set.range fun n : ℕ => f^[n] z₀)

def IsMaximalOrbitClosure (f : PuncturedPlane → PuncturedPlane) (L : Set PuncturedPlane) : Prop :=
  (∃ z₀ : PuncturedPlane, L = orbitClosure f z₀) ∧
    ∀ z₁ : PuncturedPlane, L ⊆ orbitClosure f z₁ → L = orbitClosure f z₁

theorem main :
    ∃ (f g : ℂ → ℂ) (hf_nz : ∀ z : ℂ, z ≠ 0 → f z ≠ 0)
      (H : PuncturedPlane ≃ₜ PuncturedPlane),
      ContDiffOn ℝ (⊤ : ℕ∞) f { z : ℂ | z ≠ 0 } ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g { z : ℂ | z ≠ 0 } ∧
      (∀ z : ℂ, z ≠ 0 → g z ≠ 0) ∧
      (∀ z : ℂ, z ≠ 0 → g (f z) = z) ∧
      (∀ z : ℂ, z ≠ 0 → f (g z) = z) ∧
      (let F : PuncturedPlane → PuncturedPlane := fun z => ⟨f z.1, hf_nz z.1 z.2⟩
       (∀ z₀ : PuncturedPlane, IsMaximalOrbitClosure F (orbitClosure F z₀)) ∧
       (∀ z₀ : PuncturedPlane,
          orbitClosure F z₀ = { z : PuncturedPlane | ‖(H z).1‖ = ‖(H z₀).1‖ }) ∧
       (∀ (z₀ : PuncturedPlane) (γ : ℝ → ℂ),
          ContDiffAt ℝ 1 γ 0 → γ 0 = z₀.1 → deriv γ 0 ≠ 0 →
          ¬ ∀ᶠ s in nhds (0 : ℝ), ∃ h : γ s ≠ 0,
              (⟨γ s, h⟩ : PuncturedPlane) ∈ orbitClosure F z₀)) := by
  sorry

end OMA.S_mo_473307
