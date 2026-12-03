import Mathlib

/-!
# MathOverflow #357575: Projective unitary representations and the Weyl CCR algebra

Source: https://mathoverflow.net/questions/357575

Given a real vector space `V` and a complex Hilbert space `H`, let `U(H) := unitary (H →L[ℂ] H)`
be the unitary group of `H`, equipped with the strong operator topology, and let
`PU(H) := U(H) ⧸ scalarSubgroup H` be the projective unitary group endowed with the quotient
topology.

We prove that if `φ : Multiplicative V →* PU(H)` is a projective unitary representation of
`(V, +)` that is ray-wise strongly continuous (meaning `t ↦ φ (Multiplicative.ofAdd (t • v))`
is continuous for every `v : V`), then there exist an antisymmetric `ℝ`-bilinear form
`ω : LinearMap.BilinMap ℝ V ℝ` and a Weyl CCR representation `W : V → unitary (H →L[ℂ] H)`
lifting `φ` such that for all `f, g : V`:
- `W (-f) = star (W f)`,
- `W f * W g = scalarHom H (Circle.exp (ω f g / 2)) * W (f + g)`, and
- `W f * W g = scalarHom H (Circle.exp (ω f g)) * (W g * W f)`.
-/

namespace OMA.S_mo_357575

noncomputable def scalarHom (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Circle →* unitary (H →L[ℂ] H) where
  toFun z :=
    { val := (z : ℂ) • (1 : H →L[ℂ] H)
      property := by
        rw [Unitary.mem_iff]
        have hz : starRingEnd ℂ (z : ℂ) * (z : ℂ) = 1 := by
          rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
        have hz' : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by rwa [mul_comm]
        constructor
        · ext x; simp [star_smul, smul_smul, hz']
        · ext x; simp [star_smul, smul_smul, hz] }
  map_one' := by ext x; simp
  map_mul' z w := by ext x; simp [smul_smul, mul_comm]

noncomputable def scalarSubgroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Subgroup (unitary (H →L[ℂ] H)) :=
  (scalarHom H).range

theorem main :
    ∀ {V : Type*} [AddCommGroup V] [Module ℝ V]
      {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      letI : (scalarSubgroup H).Normal :=
        { conj_mem := fun n hn g => by
            rcases hn with ⟨z, rfl⟩
            refine ⟨z, ?_⟩
            have hcomm : g * scalarHom H z = scalarHom H z * g := by
              ext x
              simp [scalarHom]
            rw [hcomm, mul_assoc, mul_inv_cancel, mul_one] }
      letI : TopologicalSpace (unitary (H →L[ℂ] H)) :=
        TopologicalSpace.induced (fun u x => (u : H →L[ℂ] H) x) Pi.topologicalSpace
      ∀ (φ : Multiplicative V →* unitary (H →L[ℂ] H) ⧸ scalarSubgroup H),
        (∀ v : V, Continuous (fun t : ℝ => φ (Multiplicative.ofAdd (t • v)))) →
        ∃ (ω : LinearMap.BilinMap ℝ V ℝ) (W : V → unitary (H →L[ℂ] H)),
          (∀ f g, ω f g = -ω g f) ∧
          (∀ f, W (-f) = star (W f)) ∧
          (∀ f g, W f * W g = scalarHom H (Circle.exp (ω f g / 2)) * W (f + g)) ∧
          (∀ f g, W f * W g = scalarHom H (Circle.exp (ω f g)) * (W g * W f)) ∧
          (∀ f, QuotientGroup.mk (W f) = φ (Multiplicative.ofAdd f)) := by
  sorry

end OMA.S_mo_357575
