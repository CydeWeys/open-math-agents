import OMAStatements.S_mo_460672

namespace OMA.Mo460672

open ModularForm UpperHalfPlane CongruenceSubgroup ModularGroup MatrixGroups

lemma E6_ne_zero : (E₆ : ModularForm 𝒮ℒ 6) ≠ 0 :=
  EisensteinSeries.E_ne_zero (by norm_num : 3 ≤ 6) ⟨3, rfl⟩

lemma E6_I_eq_zero : E₆ UpperHalfPlane.I = 0 := by
  have : SlashInvariantFormClass (ModularForm 𝒮ℒ 6) Γ(1) 6 :=
    Gamma_one_coe_eq_SL ▸ inferInstance
  have hI := SlashInvariantForm.slash_action_eqn_SL'' E₆ (mem_Gamma_one ModularGroup.S)
    UpperHalfPlane.I
  have hS_I : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [UpperHalfPlane.ext_iff, UpperHalfPlane.modular_S_smul]
    simp
  have hden : UpperHalfPlane.denom ModularGroup.S UpperHalfPlane.I = Complex.I := by
    rw [ModularGroup.denom_S]
    rfl
  rw [hS_I, hden] at hI
  have hI6 : Complex.I ^ (6 : ℤ) = -1 := by
    calc Complex.I ^ (6 : ℤ) = (Complex.I ^ 2) ^ (3 : ℕ) := by norm_cast; ring
      _ = (-1 : ℂ) ^ 3 := by rw [Complex.I_sq]
      _ = -1 := by norm_num
  rw [hI6, neg_one_mul] at hI
  have h2 : (2 : ℂ) * E₆ UpperHalfPlane.I = 0 := by
    calc (2 : ℂ) * E₆ UpperHalfPlane.I = E₆ UpperHalfPlane.I + E₆ UpperHalfPlane.I := by ring
      _ = E₆ UpperHalfPlane.I + (-E₆ UpperHalfPlane.I) := by conv_rhs => rw [← hI]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end OMA.Mo460672

theorem OMA.solution : type_of% @OMA.S_mo_460672.main := by
  refine ⟨OMA.Mo460672.E6_ne_zero, ?_⟩
  rintro ⟨N, r, c, hN, hc, heq⟩
  have h0 := heq UpperHalfPlane.I
  rw [OMA.Mo460672.E6_I_eq_zero] at h0
  have hprod_ne : (∏ d ∈ N.divisors, (ModularForm.eta ((d : ℂ) * (UpperHalfPlane.I : ℂ))) ^ r d) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have him : 0 < ((d : ℂ) * (UpperHalfPlane.I : ℂ)).im := by
      change 0 < ((d : ℂ) * Complex.I).im
      simp [Complex.mul_im, hd_pos]
    exact zpow_ne_zero _ (ModularForm.eta_ne_zero him)
  exact mul_ne_zero hc hprod_ne h0.symm
