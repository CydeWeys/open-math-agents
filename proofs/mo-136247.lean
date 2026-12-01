import OMAStatements.S_mo_136247

namespace OMA.P_mo_136247

private lemma normSq_eq_one_of_pow_eq_one {ζ : ℂ} {n : ℕ} (hn : 0 < n) (hpow : ζ ^ n = 1) :
    Complex.normSq ζ = 1 := by
  have hnorm_pow : ‖ζ‖ ^ n = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnorm : ‖ζ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hn.ne').mp hnorm_pow
  rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]

private lemma inv_eq_star_of_pow_eq_one {ζ : ℂ} {n : ℕ} (hn : 0 < n) (hpow : ζ ^ n = 1) :
    ζ⁻¹ = star ζ := by
  rw [Complex.inv_def, normSq_eq_one_of_pow_eq_one hn hpow]
  simp

theorem main_proof : ∀ (n : ℕ), 0 < n → ∀ ζ : ℂ, IsPrimitiveRoot ζ n → ∀ x : ℂ,
    (x ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) ∧ x.im = 0) ↔
      x ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ) := by
  intro n hn ζ hζ x
  let R := Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ)
  have hpow : ζ ^ n = 1 := hζ.pow_eq_one
  have hζne : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have hstar : ζ⁻¹ = star ζ := inv_eq_star_of_pow_eq_one hn hpow
  have him_gen : (ζ + ζ⁻¹).im = 0 := by
    rw [hstar]
    simp
  have hR_im : ∀ r ∈ R, r.im = 0 := by
    intro r hr
    refine Algebra.adjoin_induction
      (fun y hy => by
        rw [Set.mem_singleton_iff] at hy
        rw [hy, him_gen])
      (fun z => by simp)
      (fun a b _ _ ha hb => by simp [ha, hb])
      (fun a b _ _ ha hb => by simp [ha, hb])
      hr
  have hR_sub : R ≤ Algebra.adjoin ℤ ({ζ} : Set ℂ) := by
    apply Algebra.adjoin_le
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    have hinv : ζ⁻¹ = ζ ^ (n - 1) := by
      apply inv_eq_of_mul_eq_one_right
      calc ζ * ζ ^ (n - 1) = ζ ^ 1 * ζ ^ (n - 1) := by rw [pow_one]
        _ = ζ ^ (1 + (n - 1)) := (pow_add ζ 1 (n - 1)).symm
        _ = ζ ^ n := by rw [add_comm, Nat.sub_add_cancel hn]
        _ = 1 := hpow
    rw [hinv]
    exact Subalgebra.add_mem _
      (Algebra.subset_adjoin (Set.mem_singleton ζ))
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) _)
  constructor
  · rintro ⟨hx, hxim⟩
    have hrep : ∃ a ∈ R, ∃ b ∈ R, x = a + b * ζ := by
      refine Algebra.adjoin_induction
        (fun y hy => by
          rw [Set.mem_singleton_iff] at hy
          refine ⟨0, R.zero_mem, 1, R.one_mem, ?_⟩
          simp [hy])
        (fun z => ⟨(z : ℂ), R.algebraMap_mem z, 0, R.zero_mem, by simp⟩)
        (fun u v _ _ hu hv => by
          obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := hu
          obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := hv
          exact ⟨a₁ + a₂, R.add_mem ha₁ ha₂, b₁ + b₂, R.add_mem hb₁ hb₂, by ring⟩)
        (fun u v _ _ hu hv => by
          obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := hu
          obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := hv
          have hsq : ζ ^ 2 = (ζ + ζ⁻¹) * ζ - 1 := by
            have hmul : ζ⁻¹ * ζ = 1 := inv_mul_cancel₀ hζne
            linear_combination -hmul
          refine ⟨a₁ * a₂ - b₁ * b₂, R.sub_mem (R.mul_mem ha₁ ha₂) (R.mul_mem hb₁ hb₂),
            a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * (ζ + ζ⁻¹),
            R.add_mem (R.add_mem (R.mul_mem ha₁ hb₂) (R.mul_mem hb₁ ha₂))
              (R.mul_mem (R.mul_mem hb₁ hb₂) (Algebra.subset_adjoin (Set.mem_singleton _))), ?_⟩
          calc (a₁ + b₁ * ζ) * (a₂ + b₂ * ζ)
              = a₁ * a₂ + (a₁ * b₂ + b₁ * a₂) * ζ + b₁ * b₂ * ζ ^ 2 := by ring
            _ = a₁ * a₂ - b₁ * b₂ + (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * (ζ + ζ⁻¹)) * ζ := by
                rw [hsq]; ring)
        hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hrep
    have haim : a.im = 0 := hR_im a ha
    have hbim : b.im = 0 := hR_im b hb
    by_cases hζim : ζ.im = 0
    · have hns : Complex.normSq ζ = 1 := normSq_eq_one_of_pow_eq_one hn hpow
      have hre2 : ζ.re * ζ.re = 1 := by
        simpa [Complex.normSq_apply, hζim] using hns
      have hre : ζ.re = 1 ∨ ζ.re = -1 := mul_self_eq_one_iff.mp hre2
      have hζ_mem : ζ ∈ R := by
        rcases hre with h1 | h1
        · have hζ1 : ζ = ((1 : ℤ) : ℂ) := Complex.ext (by simp [h1]) (by simp [hζim])
          rw [hζ1]
          exact R.algebraMap_mem 1
        · have hζ1 : ζ = ((-1 : ℤ) : ℂ) := Complex.ext (by simp [h1]) (by simp [hζim])
          rw [hζ1]
          exact R.algebraMap_mem (-1)
      exact R.add_mem ha (R.mul_mem hb hζ_mem)
    · have hbre : b.re = 0 := by
        have h1 := hxim
        simp [haim, hbim] at h1
        exact h1.resolve_right hζim
      have hb0 : b = 0 := Complex.ext hbre hbim
      simpa [hb0] using ha
  · intro hx
    exact ⟨hR_sub hx, hR_im x hx⟩

end OMA.P_mo_136247

theorem OMA.solution : type_of% @OMA.S_mo_136247.main :=
  OMA.P_mo_136247.main_proof
