import OMAStatements.S_mo_188290
import Mathlib

open Polynomial OMA.S_mo_188290

section

private lemma no_rat_cube_two (q : ℚ) : q ^ 3 ≠ 2 := by
  intro hq
  have h1 : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h2 : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    rw [← h1, div_pow] at hq
    field_simp at hq
    linarith
  have h3 : (q.num : ℤ) ^ 3 = 2 * (q.den : ℤ) ^ 3 := by
    exact_mod_cast h2
  have h4 : q.num.natAbs ^ 3 = 2 * q.den ^ 3 := by
    have := congr_arg Int.natAbs h3
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have hdvd1 : 2 ∣ q.num.natAbs :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ 3, h4⟩
  rcases hdvd1 with ⟨k, hk⟩
  have h5 : 4 * k ^ 3 = q.den ^ 3 := by
    rw [hk] at h4
    linarith
  have hdvd2 : 2 ∣ q.den :=
    Nat.Prime.dvd_of_dvd_pow (n := 3) Nat.prime_two ⟨2 * k ^ 3, by linarith⟩
  have hg : 2 ∣ Nat.gcd q.num.natAbs q.den :=
    Nat.dvd_gcd ⟨k, hk⟩ hdvd2
  rw [q.reduced] at hg
  omega

private lemma deg_eq_one_has_root {f : Polynomial ℚ} (hf : f.natDegree = 1) :
    ∃ q : ℚ, f.IsRoot q := by
  have h1 : f.coeff 1 ≠ 0 := by
    rw [← hf]
    exact f.leadingCoeff_ne_zero.mpr (by intro h; rw [h, natDegree_zero] at hf; omega)
  refine ⟨-f.coeff 0 / f.coeff 1, ?_⟩
  rw [IsRoot, eval_eq_sum_range, hf, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_one, pow_one]
  field_simp
  ring

private lemma irred_x3_sub_2 : Irreducible (X ^ 3 - C (2 : ℚ)) := by
  let p : Polynomial ℚ := X ^ 3 - C (2 : ℚ)
  have hp_monic : p.Monic := monic_X_pow_sub_C (2 : ℚ) (by norm_num)
  have hp_deg : p.natDegree = 3 := natDegree_X_pow_sub_C
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  refine ⟨?_, fun {f g} hfg => ?_⟩
  · intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    rw [hp_deg] at h0
    omega
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hf_nu, hg_nu⟩
    have hf0 : f ≠ 0 := by intro h; rw [h, zero_mul] at hfg; exact hp_ne hfg
    have hg0 : g ≠ 0 := by intro h; rw [h, mul_zero] at hfg; exact hp_ne hfg
    have hdeg_pos : ∀ {h : Polynomial ℚ}, h ≠ 0 → ¬ IsUnit h → 1 ≤ h.natDegree := by
      intro h hh0 hnu
      by_contra hlt
      have h0 : h.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero h0] at hnu hh0
      apply hnu
      refine isUnit_C.mpr (Ne.isUnit ?_)
      intro hc
      apply hh0
      simp [hc]
    have hf1 : 1 ≤ f.natDegree := hdeg_pos hf0 hf_nu
    have hg1 : 1 ≤ g.natDegree := hdeg_pos hg0 hg_nu
    have hsum : f.natDegree + g.natDegree = 3 := by
      rw [← natDegree_mul hf0 hg0, ← hfg, hp_deg]
    have hex : ∃ h : Polynomial ℚ, h ∣ p ∧ h.natDegree = 1 := by
      by_cases hfd : f.natDegree = 1
      · exact ⟨f, ⟨g, hfg⟩, hfd⟩
      · exact ⟨g, ⟨f, by dsimp [p]; rw [hfg, mul_comm]⟩, by omega⟩
    rcases hex with ⟨h, ⟨k, hk⟩, hdeg1⟩
    obtain ⟨q, hq⟩ := deg_eq_one_has_root hdeg1
    have hpq : p.IsRoot q := by
      rw [hk, IsRoot, eval_mul, hq.eq_zero, zero_mul]
    simp only [p, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hpq
    exact no_rat_cube_two q hpq

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188290.main) := by
  intro hmain
  obtain ⟨solve, _, hspec⟩ := hmain
  have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
    (by fun_prop : ContinuousOn (fun x : ℝ => x ^ 3) (Set.Icc 0 2))
    (by norm_num : (2 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ 3) ((2 : ℝ) ^ 3))
  obtain ⟨α₁_real, _, hα₁_real⟩ := hivt
  have hα₁_ne : α₁_real ≠ 0 := by
    intro h0
    rw [h0] at hα₁_real
    norm_num at hα₁_real
  let α₁ : ℂ := (α₁_real : ℂ)
  let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  let α₂ : ℂ := ω * α₁
  let β : ℂ := α₁
  let γ : ℂ := 1
  have hω3 : ω ^ 3 = 1 := by
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show ω ^ 3 = ω * ω * ω by ring]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, ω]
      ring_nf
      rw [hs]
      norm_num
    · simp only [Complex.mul_im, Complex.mul_re, Complex.one_im, ω]
      ring_nf
      rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, hs]
      ring
  let p : Polynomial ℚ := X ^ 3 - C 2
  have hp_monic : p.Monic := monic_X_pow_sub_C (2 : ℚ) (by norm_num)
  have hp_deg : p.natDegree = 3 := natDegree_X_pow_sub_C
  have hp_α₁ : aeval α₁ p = 0 := by
    simp [p, α₁, ← Complex.ofReal_pow, hα₁_real]
  have hp_α₂ : aeval α₂ p = 0 := by
    simp only [p, map_sub, map_pow, aeval_X, map_ofNat, α₂, mul_pow, hω3, one_mul]
    simp [α₁, ← Complex.ofReal_pow, hα₁_real]
  have hmin₁ : minpoly ℚ α₁ = p :=
    (minpoly.eq_of_irreducible_of_monic irred_x3_sub_2 hp_α₁ hp_monic).symm
  have hmin₂ : minpoly ℚ α₂ = p :=
    (minpoly.eq_of_irreducible_of_monic irred_x3_sub_2 hp_α₂ hp_monic).symm
  have hminγ : minpoly ℚ γ = X - C (1 : ℚ) := by
    refine (minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C (1 : ℚ)) ?_
      (monic_X_sub_C (1 : ℚ))).symm
    simp [γ]
  have hi₁ : IsIntegral ℚ α₁ := ⟨p, hp_monic, hp_α₁⟩
  have hi₂ : IsIntegral ℚ α₂ := ⟨p, hp_monic, hp_α₂⟩
  have hiγ : IsIntegral ℚ γ := ⟨X - C 1, monic_X_sub_C 1, by simp [γ]⟩
  have ha₁ : HasDegreeBound 4 α₁ := ⟨hi₁, by rw [hmin₁, hp_deg]; norm_num⟩
  have ha₂ : HasDegreeBound 4 α₂ := ⟨hi₂, by rw [hmin₂, hp_deg]; norm_num⟩
  have hb : HasDegreeBound 4 β := ha₁
  have hc : HasDegreeBound 4 γ := ⟨hiγ, by rw [hminγ, natDegree_X_sub_C]; norm_num⟩
  have hin_eq : inputOf 4 ha₁ hb hc = inputOf 4 ha₂ hb hc := by
    apply Subtype.ext
    simp [inputOf, hmin₁, hmin₂]
  have hcontains : (solve (inputOf 4 ha₁ hb hc)).Contains 1 := by
    rw [hspec 4 α₁ β γ ha₁ hb hc 1]
    exact ⟨zero_lt_one, 1, 0, by simp [β]⟩
  rw [hin_eq, hspec 4 α₂ β γ ha₂ hb hc 1] at hcontains
  rcases hcontains with ⟨_, r, s, hrs⟩
  have him := congr_arg Complex.im hrs
  simp only [pow_one, α₂, ω, α₁, β, γ] at him
  have h_lhs : (({ re := -1 / 2, im := Real.sqrt 3 / 2 } : ℂ) * (α₁_real : ℂ)).im =
      Real.sqrt 3 / 2 * α₁_real := by
    simp [Complex.mul_im]
  have h_rhs : ((r : ℂ) * (α₁_real : ℂ) + (s : ℂ) * 1).im = 0 := by
    simp
  rw [h_lhs, h_rhs] at him
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact mul_ne_zero (by positivity) hα₁_ne him
