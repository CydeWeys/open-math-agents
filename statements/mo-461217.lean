import Mathlib

namespace OMA.S_mo_461217

noncomputable def padicAlgClAbs (p : ℕ) [Fact p.Prime] :
    AbsoluteValue (AlgebraicClosure ℚ_[p]) ℝ where
  toFun := spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p])
  map_mul' := map_mul (spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p]))
  nonneg' := apply_nonneg (spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p]))
  eq_zero' x :=
    ⟨(spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p])).eq_zero_of_map_eq_zero' x,
     fun hx => hx.symm ▸ map_zero (spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p]))⟩
  add_le' := map_add_le_add (spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p]))

abbrev Cp (p : ℕ) [Fact p.Prime] := (padicAlgClAbs p).Completion

noncomputable def unitBall (p : ℕ) [Fact p.Prime] : AddSubgroup (Cp p) where
  carrier := { z : Cp p | ‖z‖ ≤ 1 }
  zero_mem' := by simp
  neg_mem' := by
    intro x hx
    simpa using hx
  add_mem' := by
    intro x y hx hy
    have hna : ∀ a b : Cp p, ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
      intro a b
      refine UniformSpace.Completion.induction_on₂ a b ?_ ?_
      · exact isClosed_le (continuous_norm.comp continuous_add)
          ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd))
      · intro u v
        rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
          UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
        change padicAlgClAbs p (WithAbs.equiv (padicAlgClAbs p) (u + v)) ≤
          max (padicAlgClAbs p (WithAbs.equiv (padicAlgClAbs p) u))
            (padicAlgClAbs p (WithAbs.equiv (padicAlgClAbs p) v))
        rw [map_add]
        dsimp [padicAlgClAbs]
        simp only [spectralMulAlgNorm_def]
        exact isNonarchimedean_spectralNorm _ _
    exact le_trans (hna x y) (max_le hx hy)

noncomputable def CpRestricted (p : ℕ) [Fact p.Prime] (X : Type*) : AddSubgroup (X → Cp p) where
  carrier := { f : X → Cp p | { x : X | 1 < ‖f x‖ }.Finite }
  zero_mem' := by
    have hempty : { x : X | 1 < ‖(0 : X → Cp p) x‖ } = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, norm_zero, Set.mem_empty_iff_false, iff_false]
      norm_num
    change { x : X | 1 < ‖(0 : X → Cp p) x‖ }.Finite
    rw [hempty]
    exact Set.finite_empty
  neg_mem' := by
    intro f hf
    simpa using hf
  add_mem' := by
    intro f g hf hg
    refine (hf.union hg).subset fun x hx => ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hmem : f x + g x ∈ unitBall p := (unitBall p).add_mem hnot.1 hnot.2
    exact not_le_of_gt (show 1 < ‖f x + g x‖ from hx) (show ‖f x + g x‖ ≤ 1 from hmem)

abbrev CpPiece (p : ℕ) [Fact p.Prime] (X : Type*) (F : Finset X) :=
  { f : CpRestricted p X // ∀ x ∉ F, f.1 x ∈ unitBall p }

noncomputable abbrev colimitTopology (p : ℕ) [Fact p.Prime] (X : Type*) :
    TopologicalSpace (CpRestricted p X) :=
  ⨆ F : Finset X,
    TopologicalSpace.coinduced (fun g : CpPiece p X F => g.1)
      (TopologicalSpace.induced (fun g : CpPiece p X F => g.1.1) inferInstance)

noncomputable def pairing (p : ℕ) [Fact p.Prime] (X : Type*)
    (ξ η : CpRestricted p X) : Cp p ⧸ unitBall p :=
  ∑ᶠ x : X, QuotientAddGroup.mk (ξ.1 x * η.1 x)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (X : Type*) [Nonempty X],
      letI : TopologicalSpace (CpRestricted p X) := colimitTopology p X
      ∀ φ : CpRestricted p X →+ Cp p ⧸ unitBall p,
        Continuous φ →
          ∃ ξ : CpRestricted p X, ∀ η : CpRestricted p X, pairing p X ξ η = φ η := by
  sorry

end OMA.S_mo_461217
