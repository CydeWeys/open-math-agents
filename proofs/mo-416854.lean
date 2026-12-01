import OMAStatements.S_mo_416854

open OMA.S_mo_416854

theorem OMA.solution : type_of% @OMA.S_mo_416854.main := by
  refine ⟨ℚ, ℚ, inferInstance, inferInstance, CommSemiring.toBialgebra ℚ, 0, LinearMap.id, ?_⟩
  have hslice : ∀ a : ℚ, slice (0 : ℚ →ₗ[ℚ] ℚ) a = 0 := fun a => by
    simp [slice]
  refine ⟨fun a => by simp [hslice], fun a b => by simp [hslice], fun a => by simp [hslice], ?_⟩
  intro h
  have h1 : (LinearMap.id : ℚ →ₗ[ℚ] ℚ) 1 = (0 : ℚ →ₗ[ℚ] ℚ) 1 := LinearMap.congr_fun h 1
  simp at h1
