import Mathlib

/-!
# Asymptotically flat metrics on `ℝ³ \ B₁` with prescribed `Ric_{rφ}`

Source: https://mathoverflow.net/questions/420454

Let `(r, θ, φ)` be spherical coordinates on `ℝ³` with `θ ∈ (0, π)` and `φ ∈ (0, 2π)`.
Does there exist an asymptotically flat Riemannian metric `g` on `ℝ³ \ B₁` (meaning
`g_{ij} - δ_{ij} = O₂(r⁻¹)` in Cartesian coordinates) and a continuous function `f(θ, φ)`
(for instance, `f(θ, φ) = sin θ` or any `f ∈ C^∞(S²)` pulled back to spherical coordinates)
with nonzero spherical integral `∫₀^π ∫₀^{2π} f(θ, φ) sin θ dφ dθ ≠ 0` such that
`Ric_{rφ}(r, θ, φ) = f(θ, φ) / r²` for all `r > 1`, `θ ∈ (0, π)`, `φ ∈ (0, 2π)`?
-/

namespace OMA.S_mo_420454

/-- The exterior region `ℝ³ \ B̄₁ = {x ∈ ℝ³ | 1 < ‖x‖}`. -/
def extRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 1 < ‖x‖}

/-- Partial derivative along the `k`-th standard Cartesian coordinate in `ℝ³`. -/
noncomputable def pderiv (k : Fin 3) (F : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ F x (EuclideanSpace.single k 1)

/-- Christoffel symbols `Γ^k_{ij}(x) = (1/2) ∑_l g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
noncomputable def christoffel (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (k i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 3, (g x)⁻¹ k l *
    (pderiv i (fun y => g y j l) x + pderiv j (fun y => g y i l) x -
      pderiv l (fun y => g y i j) x)

/-- Coordinate Ricci tensor
`Ric_{ij} = ∑_k (∂_k Γ^k_{ij} - ∂_j Γ^k_{ik}) + ∑_{k,l} (Γ^k_{kl} Γ^l_{ij} - Γ^k_{jl} Γ^l_{ik})`. -/
noncomputable def ricci (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  (∑ k : Fin 3,
    (pderiv k (fun y => christoffel g y k i j) x -
      pderiv j (fun y => christoffel g y k i k) x)) +
  ∑ k : Fin 3, ∑ l : Fin 3,
    (christoffel g x k k l * christoffel g x l i j -
      christoffel g x k j l * christoffel g x l i k)

/-- Spherical coordinate parametrization `(r, θ, φ) ↦ (r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
noncomputable def sphCoord (r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

/-- Radial coordinate vector `∂_r Φ(r, θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)`. -/
noncomputable def vecR (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Azimuthal coordinate vector `∂_φ Φ(r, θ, φ) = (-r sin θ sin φ, r sin θ cos φ, 0)`. -/
noncomputable def vecPhi (r θ φ : ℝ) : Fin 3 → ℝ :=
  ![-(r * Real.sin θ * Real.sin φ), r * Real.sin θ * Real.cos φ, 0]

/-- The spherical Ricci component `Ric_{rφ}(r, θ, φ) = Ric(∂_r, ∂_φ)`. -/
noncomputable def ricciRPhi (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (r θ φ : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ricci g (sphCoord r θ φ) i j * vecR θ φ i * vecPhi r θ φ j

/-- Asymptotic flatness `g_{ij} - δ_{ij} = O₂(r⁻¹)` on `extRegion`. -/
def IsAsympFlat (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∀ i j : Fin 3, ContDiffOn ℝ 2 (fun x => g x i j) extRegion) ∧
  (∀ x ∈ extRegion, (g x).IsSymm ∧ (g x).PosDef) ∧
  ∃ C : ℝ, ∀ x ∈ extRegion, ∀ i j k l : Fin 3,
    |g x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ C / ‖x‖ ∧
    |pderiv k (fun y => g y i j) x| ≤ C / ‖x‖ ^ 2 ∧
    |pderiv k (pderiv l (fun y => g y i j)) x| ≤ C / ‖x‖ ^ 3

theorem main :
    ∃ (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) (f : ℝ → ℝ → ℝ),
      IsAsympFlat g ∧
      Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ * Real.sin θ) ≠ 0 ∧
      ∀ r : ℝ, 1 < r → ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
        ricciRPhi g r θ φ = f θ φ / r ^ 2 := by
  sorry

end OMA.S_mo_420454
