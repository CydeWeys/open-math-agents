import OMAStatements.S_mo_322371

open scoped RatFunc LaurentSeries

namespace OMA.P_mo_322371

private def gapBool (n : ℕ) : Bool :=
  decide (∃ k ∈ Finset.range n, n = (k + 2).factorial)

private theorem gapBool_factorial (k : ℕ) : gapBool (k + 2).factorial = true := by
  rw [gapBool, decide_eq_true_iff]
  refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
  have h1 : 1 ≤ (k + 1).factorial := Nat.factorial_pos (k + 1)
  have h2 : k + 2 ≤ (k + 2) * (k + 1).factorial := Nat.le_mul_of_pos_right (k + 2) h1
  have h3 : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
  omega

private theorem gapBool_false_between (k m : ℕ)
    (hm1 : (k + 2).factorial < m) (hm2 : m < (k + 3).factorial) :
    gapBool m = false := by
  rw [gapBool, decide_eq_false_iff_not]
  rintro ⟨j, _, hj⟩
  subst hj
  by_cases hjk : j ≤ k
  · have := Nat.factorial_le (by omega : j + 2 ≤ k + 2)
    omega
  · have := Nat.factorial_le (by omega : k + 3 ≤ j + 2)
    omega

private theorem poly_taylor {R : Type*} [CommRing R] (P : Polynomial R) (z h : R) :
    ∃ r : R, P.eval (z + h) = P.eval z + P.derivative.eval z * h + h ^ 2 * r := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rcases hP with ⟨r1, hr1⟩
    rcases hQ with ⟨r2, hr2⟩
    refine ⟨r1 + r2, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add, hr1, hr2]
    ring
  | monomial n a =>
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ n ih =>
      rcases ih with ⟨r, hr⟩
      have hexp : (Polynomial.monomial (n + 1) a) = Polynomial.monomial n a * Polynomial.X := by
        ext m
        cases m <;> simp [Polynomial.coeff_monomial]
      rw [hexp]
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.derivative_mul,
        Polynomial.derivative_X, mul_one, Polynomial.eval_add]
      rw [hr]
      refine ⟨r * (z + h) + (Polynomial.monomial n a).derivative.eval z, ?_⟩
      ring

private theorem clear_denom (Q : Polynomial (RatFunc ℚ_[2])) (hQ : Q ≠ 0)
    (Φ : LaurentSeries ℚ_[2]) (hΦ : Polynomial.aeval Φ Q = 0) :
    ∃ P : Polynomial (Polynomial ℚ_[2]), P ≠ 0 ∧ Polynomial.aeval Φ P = 0 := by
  classical
  let D : Polynomial ℚ_[2] := ∏ i ∈ Q.support, (Q.coeff i).denom
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero _
  let P : Polynomial (Polynomial ℚ_[2]) :=
    ∑ i ∈ Q.support,
      Polynomial.monomial i ((∏ j ∈ Q.support.erase i, (Q.coeff j).denom) * (Q.coeff i).num)
  have hmap : P.map (algebraMap (Polynomial ℚ_[2]) (RatFunc ℚ_[2])) =
      Polynomial.C (algebraMap (Polynomial ℚ_[2]) (RatFunc ℚ_[2]) D) * Q := by
    ext m
    simp only [P, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_C_mul]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rw [map_mul]
      have hD_split : D = (∏ j ∈ Q.support.erase m, (Q.coeff j).denom) * (Q.coeff m).denom :=
        (Finset.prod_erase_mul Q.support (fun j => (Q.coeff j).denom) hm).symm
      rw [hD_split, map_mul, mul_assoc]
      congr 1
      have hdz : algebraMap (Polynomial ℚ_[2]) (RatFunc ℚ_[2]) (Q.coeff m).denom ≠ 0 := by
        rw [← map_zero (algebraMap (Polynomial ℚ_[2]) (RatFunc ℚ_[2]))]
        exact (FaithfulSMul.algebraMap_injective (Polynomial ℚ_[2]) (RatFunc ℚ_[2])).ne
          (RatFunc.denom_ne_zero _)
      have hnd := (div_eq_iff hdz).mp (RatFunc.num_div_denom (Q.coeff m))
      rw [mul_comm] at hnd
      exact hnd
    · have hzm : Q.coeff m = 0 := Polynomial.notMem_support_iff.mp hm
      simp [hzm]
  have hP_ne : P ≠ 0 := by
    intro hP0
    rw [hP0, Polynomial.map_zero] at hmap
    have hCD : Polynomial.C (algebraMap (Polynomial ℚ_[2]) (RatFunc ℚ_[2]) D) ≠ 0 := by
      rw [Polynomial.C_ne_zero, ← map_zero (algebraMap (Polynomial ℚ_[2]) (RatFunc ℚ_[2]))]
      exact (FaithfulSMul.algebraMap_injective (Polynomial ℚ_[2]) (RatFunc ℚ_[2])).ne hD
    exact (mul_ne_zero hCD hQ) hmap.symm
  refine ⟨P, hP_ne, ?_⟩
  have hae : Polynomial.aeval Φ P =
      Polynomial.aeval Φ (P.map (algebraMap (Polynomial ℚ_[2]) (RatFunc ℚ_[2]))) := by
    rw [Polynomial.aeval_map_algebraMap]
  rw [hae, hmap, map_mul, hΦ, mul_zero]

private theorem diag_transcendental (b : ℕ → Bool)
    (hb_true : ∀ k, b (k + 2).factorial = true)
    (hb_false : ∀ k m, (k + 2).factorial < m → m < (k + 3).factorial → b m = false) :
    Transcendental (RatFunc ℚ_[2])
      ((PowerSeries.mk (fun n => if b n then (2 : ℚ_[2]) ^ n else 0) : PowerSeries ℚ_[2]) :
        LaurentSeries ℚ_[2]) := by
  classical
  let Φ : PowerSeries ℚ_[2] := PowerSeries.mk (fun n => if b n then (2 : ℚ_[2]) ^ n else 0)
  intro halg
  rcases halg with ⟨Q, hQ, hQ0⟩
  rcases clear_denom Q hQ (Φ : LaurentSeries ℚ_[2]) hQ0 with ⟨P₀, hP₀_ne, hP₀_eq⟩
  let S : ℕ → Prop := fun d => ∃ P : Polynomial (Polynomial ℚ_[2]),
    P ≠ 0 ∧ P.natDegree = d ∧ Polynomial.aeval (Φ : LaurentSeries ℚ_[2]) P = 0
  have hS : ∃ d, S d := ⟨P₀.natDegree, P₀, hP₀_ne, rfl, hP₀_eq⟩
  let d := Nat.find hS
  obtain ⟨P, hP_ne, hP_deg, hP_eq⟩ := Nat.find_spec hS
  have h_alg_eq : algebraMap (Polynomial ℚ_[2]) (LaurentSeries ℚ_[2]) =
      (algebraMap (PowerSeries ℚ_[2]) (LaurentSeries ℚ_[2])).comp
        (algebraMap (Polynomial ℚ_[2]) (PowerSeries ℚ_[2])) := by
    have h_C (p : ℚ_[2]) :
        algebraMap (Polynomial ℚ_[2]) (PowerSeries ℚ_[2]) (Polynomial.C p) = PowerSeries.C p := by
      ext n
      change PowerSeries.coeff n ((Polynomial.C p : Polynomial ℚ_[2]) : PowerSeries ℚ_[2]) =
        PowerSeries.coeff n (PowerSeries.C p)
      rw [Polynomial.coeff_coe]
      cases n <;> simp
    have h_X :
        algebraMap (Polynomial ℚ_[2]) (PowerSeries ℚ_[2]) Polynomial.X = PowerSeries.X := by
      ext n
      change PowerSeries.coeff n ((Polynomial.X : Polynomial ℚ_[2]) : PowerSeries ℚ_[2]) =
        PowerSeries.coeff n (PowerSeries.X : PowerSeries ℚ_[2])
      rw [Polynomial.coeff_coe]
      rcases eq_or_ne n 1 with rfl | hn
      · simp
      · simp [Polynomial.coeff_X, PowerSeries.coeff_X, hn, hn.symm]
    apply Polynomial.ringHom_ext'
    · refine RingHom.ext fun p => ?_
      simp [h_C, HahnSeries.ofPowerSeries_C]
    · simp [h_X, HahnSeries.ofPowerSeries_X]
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    have hP_deg0 : P.natDegree = 0 := hP_deg.trans hd_eq
    have hP_C : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hP_deg0
    have hPc : P.coeff 0 ≠ 0 := fun h => hP_ne (by rw [hP_C, h, map_zero])
    have hinj : Function.Injective (algebraMap (Polynomial ℚ_[2]) (LaurentSeries ℚ_[2])) := by
      rw [h_alg_eq]
      refine (FaithfulSMul.algebraMap_injective (PowerSeries ℚ_[2]) (LaurentSeries ℚ_[2])).comp ?_
      intro p q hpq
      ext i
      have hci := congrArg (PowerSeries.coeff i) hpq
      change PowerSeries.coeff i (p : PowerSeries ℚ_[2]) =
        PowerSeries.coeff i (q : PowerSeries ℚ_[2]) at hci
      rwa [Polynomial.coeff_coe, Polynomial.coeff_coe] at hci
    rw [hP_C, Polynomial.aeval_C] at hP_eq
    exact hPc (hinj (hP_eq.trans (map_zero _).symm))
  have hPd_ne : P.derivative ≠ 0 := by
    intro h0
    have := Polynomial.derivative_eq_zero.mp h0
    omega
  have hPd_deg : P.derivative.natDegree < d := by
    dsimp [d]
    rw [← hP_deg]
    exact Polynomial.natDegree_derivative_lt (by omega)
  have hPd_eq : Polynomial.aeval (Φ : LaurentSeries ℚ_[2]) P.derivative ≠ 0 := by
    intro h0
    exact Nat.find_min hS hPd_deg ⟨P.derivative, hPd_ne, rfl, h0⟩
  let ι : Polynomial ℚ_[2] →+* PowerSeries ℚ_[2] := algebraMap _ _
  let ιL : PowerSeries ℚ_[2] →+* LaurentSeries ℚ_[2] := algebraMap _ _
  have hιL_inj : Function.Injective ιL := FaithfulSMul.algebraMap_injective _ _
  have h_eval_L : ∀ R : Polynomial (Polynomial ℚ_[2]),
      ιL (R.eval₂ ι Φ) = Polynomial.aeval (Φ : LaurentSeries ℚ_[2]) R := by
    intro R
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    have h_comp : ιL.comp ι = algebraMap (Polynomial ℚ_[2]) (LaurentSeries ℚ_[2]) := h_alg_eq.symm
    rw [h_comp]
    rfl
  have hP_PS : P.eval₂ ι Φ = 0 := by
    apply hιL_inj
    rw [map_zero, h_eval_L, hP_eq]
  have hPd_PS : P.derivative.eval₂ ι Φ ≠ 0 := by
    intro h0
    apply hPd_eq
    rw [← h_eval_L, h0, map_zero]
  have hv_ex : ∃ m : ℕ, PowerSeries.coeff m (P.derivative.eval₂ ι Φ) ≠ 0 := by
    by_contra h
    push Not at h
    exact hPd_PS (PowerSeries.ext h)
  let v₀ : ℕ := Nat.find hv_ex
  have hv₀_ne : PowerSeries.coeff v₀ (P.derivative.eval₂ ι Φ) ≠ 0 := Nat.find_spec hv_ex
  have hv₀_lt : ∀ m < v₀, PowerSeries.coeff m (P.derivative.eval₂ ι Φ) = 0 := by
    intro m hm
    by_contra hne
    exact Nat.find_min hv_ex hm hne
  let M : ℕ := P.support.sup fun j => (P.coeff j).natDegree
  let k : ℕ := max v₀ (d + M) + 1
  let nk : ℕ := (k + 2).factorial
  let nk1 : ℕ := (k + 3).factorial
  have hnk_ge2 : 2 ≤ nk := by
    have := Nat.factorial_le (by omega : 2 ≤ k + 2)
    simpa [nk] using this
  have hnk1_eq : nk1 = (k + 3) * nk := Nat.factorial_succ (k + 2)
  have hv₀_lt_nk1 : v₀ < nk1 := by
    have h1 : k + 3 ≤ nk1 := by
      have := Nat.factorial_pos (k + 2)
      rw [hnk1_eq]
      exact Nat.le_mul_of_pos_right (k + 3) this
    omega
  have hdeg_lt : M + d * nk < nk1 + v₀ := by
    rw [hnk1_eq]
    have hk_ge : d + M + 1 ≤ k := by omega
    have hmul : (d + M + 4) * nk ≤ (k + 3) * nk := Nat.mul_le_mul_right nk (by omega)
    nlinarith
  let Φk : Polynomial ℚ_[2] :=
    ∑ i ∈ Finset.range (nk + 1), Polynomial.C (PowerSeries.coeff i Φ) * Polynomial.X ^ i
  have hΦk_deg : Φk.natDegree ≤ nk := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun i hi => ?_
    have hi_le : i ≤ nk := by simpa [Finset.mem_range] using hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hi_le
  let Qk : Polynomial ℚ_[2] := P.eval Φk
  have hQk_deg : Qk.natDegree ≤ M + d * nk := by
    dsimp [Qk]
    rw [Polynomial.eval_eq_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j hj => ?_
    have hj_le_d : j ≤ d := by
      dsimp [d]
      rw [← hP_deg]
      exact Polynomial.le_natDegree_of_mem_supp _ hj
    have hj_M : (P.coeff j).natDegree ≤ M :=
      Finset.le_sup (f := fun j => (P.coeff j).natDegree) hj
    refine (Polynomial.natDegree_mul_le).trans ?_
    refine (add_le_add hj_M (Polynomial.natDegree_pow_le)).trans ?_
    have := Nat.mul_le_mul_right nk hj_le_d
    have := Nat.mul_le_mul_left j hΦk_deg
    omega
  have hQk_zero : PowerSeries.coeff (nk1 + v₀) (ι Qk) = 0 := by
    change PowerSeries.coeff (nk1 + v₀) (Qk : PowerSeries ℚ_[2]) = 0
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQk_deg hdeg_lt)
  let h : PowerSeries ℚ_[2] := ι Φk - Φ
  have h_lt : ∀ i < nk1, PowerSeries.coeff i h = 0 := by
    intro i hi
    simp only [h, map_sub]
    change PowerSeries.coeff i (Φk : PowerSeries ℚ_[2]) - PowerSeries.coeff i Φ = 0
    rw [Polynomial.coeff_coe]
    by_cases hik : i ≤ nk
    · have hcoeff : Φk.coeff i = PowerSeries.coeff i Φ := by
        simp only [Φk, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq]
        simp [Finset.mem_range, Nat.lt_succ_of_le hik]
      rw [hcoeff, sub_self]
    · have hik1 : nk < i := by omega
      have hcoeff : Φk.coeff i = 0 := by
        simp only [Φk, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq, if_neg (by rw [Finset.mem_range]; omega)]
      have hΦi : PowerSeries.coeff i Φ = 0 := by
        simp only [Φ, PowerSeries.coeff_mk, hb_false k i hik1 hi, Bool.false_eq_true, ↓reduceIte]
      rw [hcoeff, hΦi, sub_zero]
  have h_eq : PowerSeries.coeff nk1 h = - (2 : ℚ_[2]) ^ nk1 := by
    simp only [h, map_sub]
    change PowerSeries.coeff nk1 (Φk : PowerSeries ℚ_[2]) - PowerSeries.coeff nk1 Φ = - (2 : ℚ_[2]) ^ nk1
    rw [Polynomial.coeff_coe]
    have hcoeff : Φk.coeff nk1 = 0 := by
      have hnk_lt : nk < nk1 := by
        rw [hnk1_eq]
        have : 1 < k + 3 := by omega
        nlinarith
      simp only [Φk, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      refine Finset.sum_eq_zero fun x hx => if_neg ?_
      rw [Finset.mem_range] at hx
      omega
    have hΦnk1 : PowerSeries.coeff nk1 Φ = (2 : ℚ_[2]) ^ nk1 := by
      simp [Φ, nk1, hb_true (k + 1)]
    rw [hcoeff, hΦnk1, zero_sub]
  let P' : Polynomial (PowerSeries ℚ_[2]) := P.map ι
  have hιQk : ι Qk = P'.eval (ι Φk) := by
    dsimp [Qk, P']
    rw [Polynomial.eval_map]
    change ι (Polynomial.eval₂ (RingHom.id _) Φk P) = Polynomial.eval₂ ι (ι Φk) P
    rw [Polynomial.hom_eval₂, RingHom.comp_id]
  have hΦk_split : ι Φk = Φ + h := by simp [h]
  rcases poly_taylor P' Φ h with ⟨R, hTaylor⟩
  have hP'_Phi : P'.eval Φ = 0 := by
    simpa [P', Polynomial.eval_map] using hP_PS
  have hP'_deriv : P'.derivative.eval Φ = P.derivative.eval₂ ι Φ := by
    simp [P', Polynomial.derivative_map, Polynomial.eval_map]
  rw [hιQk, hΦk_split, hTaylor, hP'_Phi, hP'_deriv, zero_add] at hQk_zero
  have hsq_zero : PowerSeries.coeff (nk1 + v₀) (h ^ 2 * R) = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have ha_lt : ab.1 < 2 * nk1 := by omega
    have h_a_sq : PowerSeries.coeff ab.1 (h ^ 2) = 0 := by
      rw [sq, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun cd hcd => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hcd
      by_cases h1 : cd.1 < nk1
      · simp [h_lt cd.1 h1]
      · have h2 : cd.2 < nk1 := by omega
        simp [h_lt cd.2 h2]
    rw [h_a_sq, zero_mul]
  have hlin_ne : PowerSeries.coeff (nk1 + v₀) (P.derivative.eval₂ ι Φ * h) ≠ 0 := by
    rw [PowerSeries.coeff_mul]
    have hsum_single : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (nk1 + v₀),
        PowerSeries.coeff ab.1 (P.derivative.eval₂ ι Φ) * PowerSeries.coeff ab.2 h =
        PowerSeries.coeff v₀ (P.derivative.eval₂ ι Φ) * PowerSeries.coeff nk1 h := by
      refine Finset.sum_eq_single (v₀, nk1) ?_ ?_
      · intro ab hab hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        by_cases ha : ab.1 < v₀
        · simp [hv₀_lt ab.1 ha]
        · have hb : ab.2 < nk1 := by
            by_contra hb_ge
            apply hne
            ext <;> simp <;> omega
          simp [h_lt ab.2 hb]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        omega
    rw [hsum_single, h_eq]
    refine mul_ne_zero hv₀_ne ?_
    exact neg_ne_zero.mpr (pow_ne_zero nk1 (by norm_num))
  rw [map_add, hsq_zero, add_zero] at hQk_zero
  exact hlin_ne hQk_zero

end OMA.P_mo_322371

theorem OMA.solution : type_of% @OMA.S_mo_322371.main := by
  let a : ℕ → ℕ → Bool := fun n _ => OMA.P_mo_322371.gapBool n
  let c : ℤ_[2] := ∑' n : ℕ, if OMA.P_mo_322371.gapBool n then (2 : ℤ_[2]) ^ n else 0
  let f : PowerSeries ℤ_[2] := PowerSeries.mk (fun _ => c)
  refine ⟨a, f, c, ?_, ?_, ?_⟩
  · have hs_geom : Summable (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    have hsumm : Summable (fun n : ℕ => if OMA.P_mo_322371.gapBool n then (2 : ℤ_[2]) ^ n else 0) := by
      refine Summable.of_norm_bounded hs_geom fun n => ?_
      have h2_norm : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
        simpa using (PadicInt.norm_p (p := 2))
      split_ifs
      · simp [h2_norm]
      · simp
    intro m
    simpa [a, f, c] using hsumm.hasSum
  · ext m
    cases m with
    | zero => simp [f, sub_mul]
    | succ m => simp [f, sub_mul, PowerSeries.coeff_succ_X_mul]
  · simpa [OMA.S_mo_322371.diag, a] using OMA.P_mo_322371.diag_transcendental
      OMA.P_mo_322371.gapBool OMA.P_mo_322371.gapBool_factorial
      OMA.P_mo_322371.gapBool_false_between
