import OMAStatements.S_mo_224192

namespace OMA.S_mo_224192.Proof

open OMA.S_mo_224192

private lemma tsum_zeta_shift :
    (∑' j : ℕ, 1 / (index j) ^ 2) = Real.pi ^ 2 / 6 := by
  have h1 : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have h2 := (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr (by simpa using h1)
  simpa [index] using h2.tsum_eq

private lemma tsum_alt_zeta_shift :
    (∑' j : ℕ, (-1 : ℝ) ^ (j + 1) / (index j) ^ 2) = -Real.pi ^ 2 / 12 := by
  let f : ℕ → ℝ := fun n => (1 : ℝ) / (n : ℝ) ^ 2
  let g : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n : ℝ) ^ 2
  have hzeta : HasSum f (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hsumm : Summable f := hzeta.summable
  have heven_has : HasSum (fun k => f (2 * k)) (Real.pi ^ 2 / 24) := by
    have hm := hzeta.mul_left (1 / 4 : ℝ)
    have heq : (fun k : ℕ => (1 / 4 : ℝ) * f k) = (fun k => f (2 * k)) := by
      ext k; simp only [f]; push_cast; ring
    rw [heq, show (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 by ring] at hm
    exact hm
  have heven_sum : Summable (fun k => f (2 * k)) := heven_has.summable
  have hodd_sum : Summable (fun k => f (2 * k + 1)) :=
    hsumm.comp_injective (fun a b h => by omega)
  have hsplit := tsum_even_add_odd heven_sum hodd_sum
  rw [heven_has.tsum_eq, hzeta.tsum_eq] at hsplit
  have hodd_val : (∑' k, f (2 * k + 1)) = Real.pi ^ 2 / 8 := by linarith
  have halt_even : HasSum (fun k => g (2 * k)) (Real.pi ^ 2 / 24) := by
    have heq : (fun k => g (2 * k)) = (fun k => f (2 * k)) := by
      ext k; simp [f, g, pow_mul]
    rwa [heq]
  have halt_odd : HasSum (fun k => g (2 * k + 1)) (-(Real.pi ^ 2 / 8)) := by
    have hodd_has : HasSum (fun k => f (2 * k + 1)) (Real.pi ^ 2 / 8) :=
      hodd_val ▸ hodd_sum.hasSum
    have heq : (fun k => g (2 * k + 1)) = (fun k => -f (2 * k + 1)) := by
      ext k; simp [f, g, pow_add, pow_mul, neg_div]
    rw [heq]
    exact hodd_has.neg
  have halt_has : HasSum g (-Real.pi ^ 2 / 12) := by
    have h := HasSum.even_add_odd halt_even halt_odd
    rwa [show Real.pi ^ 2 / 24 + -(Real.pi ^ 2 / 8) = -Real.pi ^ 2 / 12 by ring] at h
  have halt_shift := (hasSum_nat_add_iff' (f := g) 1).mpr (by simpa [g] using halt_has)
  simpa [g, index] using halt_shift.tsum_eq

end OMA.S_mo_224192.Proof

theorem OMA.solution : type_of% @OMA.S_mo_224192.main := by
  intro h
  have h12 : OMA.S_mo_224192.displayed (1 / 2 : ℝ) =
      ∫ x in (0 : ℝ)..(1 / 2 : ℝ), Int.fract x * (⌊x⌋ : ℝ) := by
    apply h (1 / 2 : ℝ)
    intro n heq
    have hlt : (n : ℝ) < 1 / 2 ∨ 1 / 2 < (n : ℝ) := by
      rcases le_or_gt n 0 with hn | hn
      · left
        have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
        linarith
      · right
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
    rcases hlt with hlt | hlt <;> linarith
  have hint : (∫ x in (0 : ℝ)..(1 / 2 : ℝ), Int.fract x * (⌊x⌋ : ℝ)) = 0 := by
    have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
        Int.fract x * (⌊x⌋ : ℝ) = 0 := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hfloor : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1, by linarith [hx.2]⟩
      simp [hfloor]
    rw [intervalIntegral.integral_congr hcongr]
    simp
  have hdisp : OMA.S_mo_224192.displayed (1 / 2 : ℝ) = -1 / 12 := by
    unfold OMA.S_mo_224192.displayed
    have hcos : (∑' j : ℕ, Real.cos (2 * OMA.S_mo_224192.index j * Real.pi * (1 / 2 : ℝ)) /
        (OMA.S_mo_224192.index j) ^ 2) = -Real.pi ^ 2 / 12 := by
      have heq : (fun j : ℕ => Real.cos (2 * OMA.S_mo_224192.index j * Real.pi * (1 / 2 : ℝ)) /
          (OMA.S_mo_224192.index j) ^ 2) =
          (fun j : ℕ => (-1 : ℝ) ^ (j + 1) / (OMA.S_mo_224192.index j) ^ 2) := by
        ext j
        have harg : 2 * OMA.S_mo_224192.index j * Real.pi * (1 / 2 : ℝ) =
            ((j + 1 : ℕ) : ℝ) * Real.pi := by
          simp only [OMA.S_mo_224192.index]
          push_cast
          ring
        rw [harg, Real.cos_nat_mul_pi]
      rw [heq, OMA.S_mo_224192.Proof.tsum_alt_zeta_shift]
    have hsin1 : (∑' j : ℕ, Real.sin (2 * OMA.S_mo_224192.index j * Real.pi * (1 / 2 : ℝ)) /
        (OMA.S_mo_224192.index j) ^ 3) = 0 := by
      have heq : (fun j : ℕ => Real.sin (2 * OMA.S_mo_224192.index j * Real.pi * (1 / 2 : ℝ)) /
          (OMA.S_mo_224192.index j) ^ 3) = fun _ => 0 := by
        ext j
        have harg : 2 * OMA.S_mo_224192.index j * Real.pi * (1 / 2 : ℝ) =
            ((j + 1 : ℕ) : ℝ) * Real.pi := by
          simp only [OMA.S_mo_224192.index]
          push_cast
          ring
        rw [harg, Real.sin_nat_mul_pi, zero_div]
      rw [heq, tsum_zero]
    have hsin2 : (∑' j : ℕ, Real.sin (4 * Real.pi * OMA.S_mo_224192.index j * (1 / 2 : ℝ)) /
        (OMA.S_mo_224192.index j) ^ 2) = 0 := by
      have heq : (fun j : ℕ => Real.sin (4 * Real.pi * OMA.S_mo_224192.index j * (1 / 2 : ℝ)) /
          (OMA.S_mo_224192.index j) ^ 2) = fun _ => 0 := by
        ext j
        have harg : 4 * Real.pi * OMA.S_mo_224192.index j * (1 / 2 : ℝ) =
            ((2 * (j + 1) : ℕ) : ℝ) * Real.pi := by
          simp only [OMA.S_mo_224192.index]
          push_cast
          ring
        rw [harg, Real.sin_nat_mul_pi, zero_div]
      rw [heq, tsum_zero]
    have hpair : (∑' p : ℕ × ℕ, OMA.S_mo_224192.pairTerm (1 / 2 : ℝ)
        (OMA.S_mo_224192.index p.1 + OMA.S_mo_224192.index p.2)
        (OMA.S_mo_224192.index p.1)) = 0 := by
      have heq : (fun p : ℕ × ℕ => OMA.S_mo_224192.pairTerm (1 / 2 : ℝ)
          (OMA.S_mo_224192.index p.1 + OMA.S_mo_224192.index p.2)
          (OMA.S_mo_224192.index p.1)) = fun _ => 0 := by
        ext p
        unfold OMA.S_mo_224192.pairTerm OMA.S_mo_224192.index
        have h1 : 2 * Real.pi * (((p.1 : ℝ) + 1 + ((p.2 : ℝ) + 1)) - ((p.1 : ℝ) + 1)) * (1 / 2 : ℝ) =
            ((p.2 + 1 : ℕ) : ℝ) * Real.pi := by
          push_cast; ring
        have h2 : 2 * Real.pi * (((p.1 : ℝ) + 1 + ((p.2 : ℝ) + 1)) + ((p.1 : ℝ) + 1)) * (1 / 2 : ℝ) =
            ((2 * p.1 + p.2 + 3 : ℕ) : ℝ) * Real.pi := by
          push_cast; ring
        rw [h1, h2, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
        simp
      rw [heq, tsum_zero]
    rw [hcos, hsin1, hsin2, hpair, OMA.S_mo_224192.Proof.tsum_zeta_shift]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [hdisp, hint] at h12
  norm_num at h12
