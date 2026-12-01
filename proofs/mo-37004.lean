import OMAStatements.S_mo_37004
import Mathlib

open OMA.S_mo_37004
open MvPolynomial

private noncomputable def uUnit : (PowerSeries ℂ)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simp only [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
    norm_num : IsUnit (PowerSeries.constantCoeff (1 - PowerSeries.X ^ 3 : PowerSeries ℂ)))).unit

private noncomputable def uPS : PowerSeries ℂ := (uUnit⁻¹ : (PowerSeries ℂ)ˣ)

private lemma one_sub_X3_mul_uPS : (1 - PowerSeries.X ^ 3) * uPS = 1 :=
  uUnit.mul_inv

private lemma uPS_sub_one : uPS - 1 = PowerSeries.X ^ 3 * uPS := by
  have h := one_sub_X3_mul_uPS
  rw [sub_mul, one_mul] at h
  linear_combination h

private noncomputable def ofPSAlg : PowerSeries ℂ →ₐ[ℂ] HahnSeries ℤ ℂ :=
  { HahnSeries.ofPowerSeries ℤ ℂ with
    commutes' := fun _ => rfl }

private noncomputable def psiA : A →ₐ[ℂ] PowerSeries ℂ :=
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval fun i : Fin 2 => if i = 0 then uPS else PowerSeries.X * uPS)
    (by
      intro f hf
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨q, rfl⟩
      simp only [map_mul, map_sub, map_pow, map_one, aeval_X]
      have h1 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h1]
      have hrel : (PowerSeries.X * uPS) ^ 3 - uPS ^ 2 * (uPS - 1) = 0 := by
        rw [uPS_sub_one]
        ring
      rw [hrel, zero_mul])

private noncomputable def psiB : B →ₐ[ℂ] HahnSeries ℤ ℂ :=
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval fun i : Fin 3 =>
      if i = 0 then ofPSAlg uPS
      else if i = 1 then ofPSAlg (PowerSeries.X * uPS)
      else HahnSeries.single (-1 : ℤ) (1 : ℂ))
    (by
      intro f hf
      rw [Ideal.mem_span_pair] at hf
      rcases hf with ⟨q₁, q₂, rfl⟩
      simp only [map_add, map_mul, map_sub, map_pow, map_one, aeval_X]
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [↓reduceIte, h10, h20, h21]
      have hX : ofPSAlg PowerSeries.X = HahnSeries.single (1 : ℤ) (1 : ℂ) :=
        HahnSeries.ofPowerSeries_X
      have hrel1 : ofPSAlg uPS -
          ofPSAlg PowerSeries.X * ofPSAlg uPS * HahnSeries.single (-1 : ℤ) 1 = 0 := by
        rw [hX, mul_assoc, mul_comm (ofPSAlg uPS), ← mul_assoc,
          HahnSeries.single_mul_single]
        simp
      have hrel2 : ofPSAlg PowerSeries.X * ofPSAlg uPS -
          (HahnSeries.single (-1 : ℤ) 1) ^ 2 * (ofPSAlg uPS - 1) = 0 := by
        have hsub : ofPSAlg uPS - 1 = ofPSAlg (PowerSeries.X ^ 3 * uPS) := by
          rw [← map_one ofPSAlg, ← map_sub ofPSAlg, uPS_sub_one]
        rw [hsub, map_mul ofPSAlg (PowerSeries.X ^ 3) uPS, map_pow, hX,
          pow_two, HahnSeries.single_mul_single]
        have hpow3 : (HahnSeries.single (1 : ℤ) (1 : ℂ)) ^ 3 = HahnSeries.single (3 : ℤ) 1 := by
          rw [pow_three, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
          norm_num
        rw [hpow3, ← mul_assoc, HahnSeries.single_mul_single]
        norm_num
      rw [hrel1, hrel2, mul_zero, mul_zero, add_zero])

private lemma psiB_comp_phi (φ : A →ₐ[ℂ] B)
    (hx : φ (Ideal.Quotient.mk _ (X 0)) = Ideal.Quotient.mk _ (X 0))
    (hy : φ (Ideal.Quotient.mk _ (X 1)) = Ideal.Quotient.mk _ (X 1)) :
    psiB.comp φ = ofPSAlg.comp psiA := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change psiB (φ (Ideal.Quotient.mk _ (X 0))) = ofPSAlg (psiA (Ideal.Quotient.mk _ (X 0)))
    rw [hx]
    dsimp [psiB, psiA]
    erw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
    simp
  · change psiB (φ (Ideal.Quotient.mk _ (X 1))) = ofPSAlg (psiA (Ideal.Quotient.mk _ (X 1)))
    rw [hy]
    dsimp [psiB, psiA]
    erw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
    simp

private lemma ofPS_coeff_neg (x : PowerSeries ℂ) {k : ℤ} (hk : k < 0) :
    (ofPSAlg x).coeff k = 0 := by
  change (HahnSeries.ofPowerSeries ℤ ℂ x).coeff k = 0
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_notin_image_support
  rintro ⟨n, _, hnk⟩
  have hle : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  have hkeq : (n : ℤ) = k := hnk
  omega

private lemma single_neg_pow (i : ℕ) :
    (HahnSeries.single (-1 : ℤ) (1 : ℂ)) ^ i = HahnSeries.single (-(i : ℤ)) 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single]
    simp only [mul_one]
    congr 1
    push_cast
    ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37004.main) := by
  intro hmain
  let φ : A →ₐ[ℂ] B :=
    Ideal.Quotient.liftₐ _
      (MvPolynomial.aeval fun i : Fin 2 =>
        if i = 0 then (Ideal.Quotient.mk _ (X 0) : B) else Ideal.Quotient.mk _ (X 1))
      (by
        intro f hf
        rw [Ideal.mem_span_singleton] at hf
        rcases hf with ⟨q, rfl⟩
        simp only [map_mul, map_sub, map_pow, map_one, aeval_X]
        have h1 : (1 : Fin 2) ≠ 0 := by decide
        simp only [↓reduceIte, h1]
        let x : B := Ideal.Quotient.mk _ (X 0)
        let y : B := Ideal.Quotient.mk _ (X 1)
        let s : B := Ideal.Quotient.mk _ (X 2)
        have hxy : x - y * s = 0 := by
          change Ideal.Quotient.mk _ (X 0 - X 1 * X 2) = (0 : B)
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (by simp)
        have hys : y - s ^ 2 * (x - 1) = 0 := by
          change Ideal.Quotient.mk _ (X 1 - X 2 ^ 2 * (X 0 - 1)) = (0 : B)
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (by simp)
        have hcurve : y ^ 3 - x ^ 2 * (x - 1) = 0 := by
          calc y ^ 3 - x ^ 2 * (x - 1)
              = y ^ 2 * (y - s ^ 2 * (x - 1)) - (y * s + x) * (x - 1) * (x - y * s) := by ring
            _ = 0 := by rw [hys, hxy]; ring
        change (y ^ 3 - x ^ 2 * (x - 1)) * _ = 0
        rw [hcurve, zero_mul])
  have hφx : φ (Ideal.Quotient.mk _ (X 0)) = Ideal.Quotient.mk _ (X 0) := by
    dsimp [φ]
    erw [Ideal.Quotient.lift_mk]
    simp
  have hφy : φ (Ideal.Quotient.mk _ (X 1)) = Ideal.Quotient.mk _ (X 1) := by
    dsimp [φ]
    erw [Ideal.Quotient.lift_mk]
    simp
  obtain ⟨p, hpMonic, hpeval⟩ := hmain φ hφx hφy
  have hmap : psiB (p.eval₂ (φ : A →+* B) (Ideal.Quotient.mk _ (X 2))) = 0 := by
    rw [hpeval, map_zero]
  rw [Polynomial.eval₂_eq_sum_range, map_sum] at hmap
  have hcomp := psiB_comp_phi φ hφx hφy
  set d := p.natDegree
  have hcoeff := congrArg (fun z : HahnSeries ℤ ℂ => z.coeff (-(d : ℤ))) hmap
  rw [HahnSeries.coeff_zero, HahnSeries.coeff_sum] at hcoeff
  have hs : psiB (Ideal.Quotient.mk _ (X 2)) = HahnSeries.single (-1 : ℤ) 1 := by
    dsimp [psiB]
    erw [Ideal.Quotient.lift_mk]
    simp
  have hsum : ∑ i ∈ Finset.range (d + 1),
      (psiB ((φ (p.coeff i)) * (Ideal.Quotient.mk _ (X 2)) ^ i)).coeff (-(d : ℤ)) = 1 := by
    rw [Finset.sum_eq_single d]
    · have hmon : p.coeff d = 1 := hpMonic.coeff_natDegree
      rw [hmon, map_one, one_mul, map_pow, hs, single_neg_pow, HahnSeries.coeff_single_same]
    · intro i hi hne
      simp only [Finset.mem_range] at hi
      have hlt : i < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hne
      have hphi : psiB (φ (p.coeff i)) = ofPSAlg (psiA (p.coeff i)) :=
        AlgHom.congr_fun hcomp (p.coeff i)
      rw [map_mul, map_pow, hs, single_neg_pow, hphi, HahnSeries.coeff_mul_single]
      rw [ofPS_coeff_neg _ (by omega), zero_mul]
    · intro hd
      exfalso; exact hd (Finset.mem_range.mpr (Nat.lt_succ_self d))
  change ∑ i ∈ Finset.range (d + 1),
      (psiB ((φ (p.coeff i)) * (Ideal.Quotient.mk _ (X 2)) ^ i)).coeff (-(d : ℤ)) = 0 at hcoeff
  rw [hsum] at hcoeff
  norm_num at hcoeff
