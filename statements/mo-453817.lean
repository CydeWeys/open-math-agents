import Mathlib

/-!
# Topologies on the projective unitary group PU(H)

Source: https://mathoverflow.net/questions/453817

Let $H$ be a separable complex Hilbert space, $\operatorname{U}(H)$ its unitary
group, and $PU(H) = \operatorname{U}(H)/\operatorname{U}(1)$ its projective
unitary group acting on $\operatorname{B}(H)$ by conjugation $\operatorname{Ad}_U(A) = U A U^*$.

We compare three topologies on $PU(H)$:
1. The quotient topology induced by the strong operator topology (SOT) on $\operatorname{U}(H)$.
2. The point-norm topology induced by the maps $[U] \mapsto U A U^*$ into $\operatorname{B}(H)$
   with the operator norm for each $A \in \operatorname{B}(H)$.
3. The $p$-topology induced by the seminorms $[U] \mapsto |\xi(U A U^*)|$ for
   trace-class functionals $\xi \in \operatorname{B}(H)_*$ and $A \in \operatorname{B}(H)$.

The question asks whether these topologies coincide. For infinite-dimensional
separable Hilbert spaces such as $\ell^2(\mathbb{N})$, the point-norm topology is
strictly finer than the SOT quotient topology, so the answer is negative.
-/

namespace OMA.S_mo_453817

section Definitions

variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Equivalence relation on `unitary (H →L[ℂ] H)` identifying unitaries that differ
by a scalar in `U(1) = unitary ℂ`. -/
def unitarySetoid : Setoid (unitary (H →L[ℂ] H)) where
  r U V := ∃ z : unitary ℂ, (U : H →L[ℂ] H) = (z : ℂ) • (V : H →L[ℂ] H)
  iseqv :=
    ⟨fun U => ⟨1, by simp⟩,
     fun {U V} ⟨z, hz⟩ => ⟨star z, by
       rw [hz, smul_smul, Unitary.coe_star, Unitary.coe_star_mul_self z, one_smul]⟩,
     fun {U V W} ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ => ⟨z₁ * z₂, by
       rw [hz₁, hz₂, smul_smul, Submonoid.coe_mul]⟩⟩

/-- The projective unitary group `PU(H) = U(H) / U(1)`. -/
def PU : Type := Quotient (unitarySetoid H)

/-- Conjugation action `U A U^*` of a unitary operator on `B(H)`. -/
noncomputable def ad (U : unitary (H →L[ℂ] H)) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (U : H →L[ℂ] H) ∘L A ∘L star (U : H →L[ℂ] H)

/-- Conjugation action lifted to `PU(H)`. -/
noncomputable def adQ : PU H → (H →L[ℂ] H) → (H →L[ℂ] H) :=
  fun q A => Quotient.liftOn q (fun U => ad H U A) (fun _ _ ⟨z, hz⟩ => by
    rw [ad, ad, hz, star_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_smul, smul_smul, ← Unitary.coe_star, Unitary.coe_mul_star_self z,
      one_smul])

/-- The strong operator topology (SOT) on `U(H)`. -/
noncomputable def sotTopology : TopologicalSpace (unitary (H →L[ℂ] H)) :=
  ⨅ x : H, TopologicalSpace.induced (fun U : unitary (H →L[ℂ] H) => (U : H →L[ℂ] H) x) inferInstance

/-- The quotient topology on `PU(H)` induced by the strong operator topology on `U(H)`. -/
noncomputable def sotQuotientTopology : TopologicalSpace (PU H) :=
  @instTopologicalSpaceQuotient _ (unitarySetoid H) (sotTopology H)

/-- The point-norm topology on `PU(H)`, induced by `[U] ↦ U A U^*` in operator norm
for each `A : H →L[ℂ] H`. -/
noncomputable def pointNormTopology : TopologicalSpace (PU H) :=
  ⨅ A : H →L[ℂ] H, TopologicalSpace.induced (fun q : PU H => adQ H q A) inferInstance

/-- A pair of square-summable sequences representing an element of the predual `B(H)_*`. -/
def PredualPair : Type :=
  { p : (ℕ → H) × (ℕ → H) // Summable (fun n => ‖p.1 n‖ ^ 2) ∧ Summable (fun n => ‖p.2 n‖ ^ 2) }

/-- Evaluation of a predual functional on `B(H)`. -/
noncomputable def predualEval (p : PredualPair H) (A : H →L[ℂ] H) : ℂ :=
  ∑' n : ℕ, @inner ℂ H _ (p.1.1 n) (A (p.1.2 n))

/-- The `p`-topology on `PU(H)`, induced by the seminorms `q ↦ |ξ(adQ q A)|` for
`ξ ∈ B(H)_*` and `A ∈ B(H)`. -/
noncomputable def pTopology : TopologicalSpace (PU H) :=
  ⨅ (p : PredualPair H) (A : H →L[ℂ] H),
    TopologicalSpace.induced (fun q : PU H => predualEval H p (adQ H q A)) inferInstance

end Definitions

/-- Do the point-norm topology, the `p`-topology, and the SOT quotient topology coincide
on `PU(H)` for every separable complex Hilbert space `H`? -/
theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    pointNormTopology H = pTopology H ∧ pointNormTopology H = sotQuotientTopology H := by
  sorry

end OMA.S_mo_453817
