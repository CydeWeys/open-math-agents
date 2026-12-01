import OMAStatements.S_mo_486182

namespace OMA.Proof_mo_486182

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open OMA.S_mo_486182

abbrev OneEuc := EuclideanSpace ℝ (Fin 1)

noncomputable def nu : Measure OneEuc :=
  multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)

private lemma nu_eq_stdGaussian : nu = stdGaussian OneEuc := by
  simp [nu, multivariateGaussian, CFC.sqrt_one, map_one]

private instance : IsProbabilityMeasure nu := by
  rw [nu_eq_stdGaussian]
  infer_instance

private lemma map_eval0_nu :
    Measure.map (fun y : OneEuc => y 0) nu = gaussianReal 0 1 := by
  rw [nu_eq_stdGaussian, stdGaussian]
  let b := stdOrthonormalBasis ℝ OneEuc
  have hcard : (Finset.univ : Finset (Fin (Module.finrank ℝ OneEuc))).card = 1 := by
    simp
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hcard
  have hb_meas : Measurable (fun x : Fin (Module.finrank ℝ OneEuc) → ℝ => ∑ i, x i • b i) := by
    fun_prop
  have heval_meas : Measurable (fun y : OneEuc => y 0) := by
    fun_prop
  rw [Measure.map_map heval_meas hb_meas]
  have hcomp : (fun y : OneEuc => y 0) ∘ (fun x : Fin (Module.finrank ℝ OneEuc) → ℝ => ∑ i, x i • b i) =
      fun x : Fin (Module.finrank ℝ OneEuc) → ℝ => x i0 * b i0 0 := by
    ext x
    simp [hi0]
  rw [hcomp]
  have hb_norm : (b i0 0) ^ 2 = 1 := by
    have h1 : ‖b i0‖ ^ 2 = 1 := by
      rw [b.orthonormal.1 i0, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Finset.univ_unique] using h1
  have hpm : b i0 0 = 1 ∨ b i0 0 = -1 := sq_eq_one_iff.mp hb_norm
  let μ0 : Measure (Fin (Module.finrank ℝ OneEuc) → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  have hlaw : HasLaw (Function.eval i0) (gaussianReal 0 1) μ0 :=
    ⟨Measurable.aemeasurable (measurable_pi_apply i0), (measurePreserving_eval _ i0).map_eq⟩
  rcases hpm with h1 | hm1
  · have hfn : (fun x : Fin (Module.finrank ℝ OneEuc) → ℝ => x i0 * b i0 0) = Function.eval i0 := by
      ext x; rw [h1, mul_one]
    rw [hfn]
    exact hlaw.map_eq
  · have hfn : (fun x : Fin (Module.finrank ℝ OneEuc) → ℝ => x i0 * b i0 0) = -Function.eval i0 := by
      ext x; rw [hm1, mul_neg_one]; rfl
    rw [hfn]
    have hneg := gaussianReal_neg hlaw
    simpa using hneg.map_eq

private lemma map_coord0_pi {n : ℕ} (i : Fin n) :
    Measure.map (fun xs : Fin n → OneEuc => xs i 0) (Measure.pi fun _ : Fin n => nu) =
      gaussianReal 0 1 := by
  have heval : Measurable (Function.eval i : (Fin n → OneEuc) → OneEuc) := measurable_pi_apply i
  have h0 : Measurable (fun y : OneEuc => y 0) := by fun_prop
  rw [show (fun xs : Fin n → OneEuc => xs i 0) = (fun y : OneEuc => y 0) ∘ Function.eval i from rfl]
  rw [← Measure.map_map h0 heval, (measurePreserving_eval _ i).map_eq, map_eval0_nu]

private lemma softmaxSq_one_eq {n : ℕ} (x : Fin (n + 1) → OneEuc) :
    softmaxSq 1 x =
      (Real.exp ((x 0 0) ^ 2) * x 0 0 / ∑ i : Fin (n + 1), Real.exp (x 0 0 * x i 0)) ^ 2 := by
  simp only [softmaxSq, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Matrix.one_apply_eq, mul_one, ← sq]

private lemma softmaxSq_le_sq {n : ℕ} (x : Fin (n + 1) → OneEuc) :
    softmaxSq 1 x ≤ (x 0 0) ^ 2 := by
  rw [softmaxSq_one_eq]
  set w0 := Real.exp ((x 0 0) ^ 2)
  set S := ∑ i : Fin (n + 1), Real.exp (x 0 0 * x i 0)
  have hw0_pos : 0 < w0 := Real.exp_pos _
  have hw0_le_S : w0 ≤ S := by
    have hmem : (0 : Fin (n + 1)) ∈ Finset.univ := Finset.mem_univ 0
    have hle := Finset.single_le_sum (f := fun i : Fin (n + 1) => Real.exp (x 0 0 * x i 0))
      (fun i _ => (Real.exp_pos _).le) hmem
    simpa [w0, S, sq] using hle
  have hS_pos : 0 < S := lt_of_lt_of_le hw0_pos hw0_le_S
  have hratio_le : w0 / S ≤ 1 := (div_le_one hS_pos).mpr hw0_le_S
  have hratio_nonneg : 0 ≤ w0 / S := div_nonneg hw0_pos.le hS_pos.le
  have hsq_le : (w0 / S) ^ 2 ≤ 1 := by nlinarith
  calc
    (w0 * x 0 0 / S) ^ 2 = (w0 / S) ^ 2 * (x 0 0) ^ 2 := by ring
    _ ≤ 1 * (x 0 0) ^ 2 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    _ = (x 0 0) ^ 2 := one_mul _

private lemma softmaxSq_nonneg {n : ℕ} (x : Fin (n + 1) → OneEuc) :
    0 ≤ softmaxSq 1 x := by
  rw [softmaxSq_one_eq]
  exact sq_nonneg _

private lemma integrable_softmaxSq (n : ℕ) :
    Integrable (softmaxSq (n := n) 1) (Measure.pi fun _ : Fin (n + 1) => nu) := by
  have hcont : Continuous (softmaxSq (d := 1) (n := n) 1) := by
    have heq : softmaxSq (d := 1) (n := n) 1 = fun x =>
        (Real.exp ((x 0 0) ^ 2) * x 0 0 / ∑ i : Fin (n + 1), Real.exp (x 0 0 * x i 0)) ^ 2 := by
      ext x; exact softmaxSq_one_eq x
    rw [heq]
    refine Continuous.pow (Continuous.div ?_ ?_ ?_) 2
    · fun_prop
    · fun_prop
    · intro x
      exact ne_of_gt (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty)
  have hsq_g : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hmap : Measure.map (fun x : Fin (n + 1) → OneEuc => x 0 0)
      (Measure.pi fun _ : Fin (n + 1) => nu) = gaussianReal 0 1 := map_coord0_pi 0
  have hsq_pi : Integrable (fun x : Fin (n + 1) → OneEuc => (x 0 0) ^ 2)
      (Measure.pi fun _ : Fin (n + 1) => nu) := by
    have hm : AEMeasurable (fun x : Fin (n + 1) → OneEuc => x 0 0)
        (Measure.pi fun _ : Fin (n + 1) => nu) :=
      (show Measurable (fun x : Fin (n + 1) → OneEuc => x 0 0) by fun_prop).aemeasurable
    rw [← hmap] at hsq_g
    exact hsq_g.comp_aemeasurable hm
  refine hsq_pi.mono hcont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (softmaxSq_nonneg x), Real.norm_of_nonneg (sq_nonneg _)]
  exact softmaxSq_le_sq x

private lemma inner_lower_bound {n : ℕ} (hn : 1 ≤ n) (M : ℝ) (hM : 1 ≤ M)
    (hn_exp : Real.exp ((M + 1) ^ 2 / 2) ≤ 2 * (n : ℝ))
    (x0 : OneEuc) (hx0_lo : M ≤ x0 0) (hx0_hi : x0 0 ≤ M + 1) :
    M ^ 2 * Real.exp (M ^ 2) / (32 * ((n : ℝ) + 1) ^ 2) ≤
      ∫ xs : Fin n → OneEuc, softmaxSq 1 (Fin.insertNth 0 x0 xs) ∂(Measure.pi fun _ : Fin n => nu) := by
  let μn : Measure (Fin n → OneEuc) := Measure.pi fun _ : Fin n => nu
  let Z : (Fin n → OneEuc) → ℝ := fun xs => ∑ i : Fin n, Real.exp (x0 0 * xs i 0)
  have hterm_int : ∀ i : Fin n, Integrable (fun xs : Fin n → OneEuc => Real.exp (x0 0 * xs i 0)) μn := by
    intro i
    have hm : AEMeasurable (fun xs : Fin n → OneEuc => xs i 0) μn :=
      (show Measurable (fun xs : Fin n → OneEuc => xs i 0) by fun_prop).aemeasurable
    have hg : Integrable (fun t : ℝ => Real.exp (x0 0 * t)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal (x0 0)
    rw [← map_coord0_pi (n := n) i] at hg
    exact hg.comp_aemeasurable hm
  have hterm_val : ∀ i : Fin n,
      ∫ xs : Fin n → OneEuc, Real.exp (x0 0 * xs i 0) ∂μn = Real.exp ((x0 0) ^ 2 / 2) := by
    intro i
    have hmgf := mgf_gaussianReal (map_coord0_pi (n := n) i) (x0 0)
    simp only [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] at hmgf
    exact hmgf
  have hZ_int : Integrable Z μn := integrable_finsetSum Finset.univ fun i _ => hterm_int i
  have hZ_val : ∫ xs, Z xs ∂μn = (n : ℝ) * Real.exp ((x0 0) ^ 2 / 2) := by
    dsimp [Z]
    rw [integral_finsetSum Finset.univ fun i _ => hterm_int i]
    simp [hterm_val]
  let ε : ℝ := 2 * (n : ℝ) * Real.exp ((x0 0) ^ 2 / 2)
  have hε_pos : 0 < ε := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μn fun xs => Finset.sum_nonneg fun i _ => (Real.exp_pos _).le) hZ_int ε
  rw [hZ_val] at hmarkov
  have hbad_le : μn.real {xs | ε ≤ Z xs} ≤ 1 / 2 := by
    have h1 : ε * μn.real {xs | ε ≤ Z xs} ≤ ε * (1 / 2) := by
      calc
        ε * μn.real {xs | ε ≤ Z xs} ≤ (n : ℝ) * Real.exp ((x0 0) ^ 2 / 2) := hmarkov
        _ = ε * (1 / 2) := by dsimp [ε]; ring
    exact le_of_mul_le_mul_left h1 hε_pos
  let B : Set (Fin n → OneEuc) := {xs | Z xs < ε}
  have hB_meas : MeasurableSet B := by
    have hZ_meas : Measurable Z := by
      refine Finset.measurable_sum Finset.univ fun i _ => ?_
      exact Real.continuous_exp.measurable.comp (measurable_const.mul (by fun_prop))
    exact measurableSet_lt hZ_meas measurable_const
  have hB_compl : Bᶜ = {xs | ε ≤ Z xs} := by
    ext xs; simp [B]
  have hB_prob : 1 / 2 ≤ μn.real B := by
    have hprob : μn.real B + μn.real Bᶜ = 1 := by
      have := measureReal_add_measureReal_compl (μ := μn) hB_meas
      simpa using this
    rw [hB_compl] at hprob
    linarith
  have hB_lt_top : μn B ≠ ⊤ := measure_ne_top μn B
  have hpt_on_B : ∀ xs ∈ B,
      M ^ 2 * Real.exp (M ^ 2) / (16 * ((n : ℝ) + 1) ^ 2) ≤
        softmaxSq 1 (Fin.insertNth 0 x0 xs) := by
    intro xs hxs
    have hZ_lt : Z xs < ε := hxs
    rw [softmaxSq_one_eq]
    have hins0 : (Fin.insertNth (α := fun _ => OneEuc) 0 x0 xs 0) 0 = x0 0 := rfl
    have hsum_eq : ∑ i : Fin (n + 1), Real.exp (x0 0 * (Fin.insertNth (α := fun _ => OneEuc) 0 x0 xs i) 0) =
        Real.exp ((x0 0) ^ 2) + Z xs := by
      rw [Fin.sum_univ_succ]
      simp [Z, sq]
    rw [hins0, hsum_eq]
    have hexp_x0_le : Real.exp ((x0 0) ^ 2) ≤ 2 * (n : ℝ) * Real.exp ((x0 0) ^ 2 / 2) := by
      have hhalf : (x0 0) ^ 2 / 2 ≤ (M + 1) ^ 2 / 2 := by
        have hx0_nonneg : 0 ≤ x0 0 := by linarith
        nlinarith
      have h1 : Real.exp ((x0 0) ^ 2 / 2) ≤ 2 * (n : ℝ) :=
        (Real.exp_le_exp.mpr hhalf).trans hn_exp
      calc
        Real.exp ((x0 0) ^ 2) = Real.exp ((x0 0) ^ 2 / 2 + (x0 0) ^ 2 / 2) := by ring_nf
        _ = Real.exp ((x0 0) ^ 2 / 2) * Real.exp ((x0 0) ^ 2 / 2) := Real.exp_add _ _
        _ ≤ (2 * (n : ℝ)) * Real.exp ((x0 0) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 2 * (n : ℝ) * Real.exp ((x0 0) ^ 2 / 2) := by ring
    have hdenom_le : Real.exp ((x0 0) ^ 2) + Z xs ≤ 4 * ((n : ℝ) + 1) * Real.exp ((x0 0) ^ 2 / 2) := by
      have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hexp_pos := (Real.exp_pos ((x0 0) ^ 2 / 2)).le
      have h4 : 4 * (n : ℝ) * Real.exp ((x0 0) ^ 2 / 2) ≤ 4 * ((n : ℝ) + 1) * Real.exp ((x0 0) ^ 2 / 2) := by
        nlinarith
      dsimp [ε] at hZ_lt
      linarith
    have hdenom_pos : 0 < Real.exp ((x0 0) ^ 2) + Z xs := by
      have hZ_nonneg : 0 ≤ Z xs := Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
      linarith [Real.exp_pos ((x0 0) ^ 2)]
    have hnum_ge : M * Real.exp ((x0 0) ^ 2) ≤ Real.exp ((x0 0) ^ 2) * x0 0 := by
      rw [mul_comm (Real.exp ((x0 0) ^ 2)) (x0 0)]
      exact mul_le_mul_of_nonneg_right hx0_lo (Real.exp_pos _).le
    have hfrac_ge : M * Real.exp ((x0 0) ^ 2 / 2) / (4 * ((n : ℝ) + 1)) ≤
        Real.exp ((x0 0) ^ 2) * x0 0 / (Real.exp ((x0 0) ^ 2) + Z xs) := by
      have h4pos : 0 < 4 * ((n : ℝ) + 1) * Real.exp ((x0 0) ^ 2 / 2) := by positivity
      calc
        M * Real.exp ((x0 0) ^ 2 / 2) / (4 * ((n : ℝ) + 1))
            = M * Real.exp ((x0 0) ^ 2) / (4 * ((n : ℝ) + 1) * Real.exp ((x0 0) ^ 2 / 2)) := by
              have hsplit : Real.exp ((x0 0) ^ 2) = Real.exp ((x0 0) ^ 2 / 2) * Real.exp ((x0 0) ^ 2 / 2) := by
                rw [← Real.exp_add]; ring_nf
              rw [hsplit]
              field_simp
        _ ≤ Real.exp ((x0 0) ^ 2) * x0 0 / (4 * ((n : ℝ) + 1) * Real.exp ((x0 0) ^ 2 / 2)) :=
          div_le_div_of_nonneg_right hnum_ge h4pos.le
        _ ≤ Real.exp ((x0 0) ^ 2) * x0 0 / (Real.exp ((x0 0) ^ 2) + Z xs) := by
          apply div_le_div_of_nonneg_left _ hdenom_pos hdenom_le
          have : 0 ≤ x0 0 := by linarith
          positivity
    have hfrac_nonneg : 0 ≤ M * Real.exp ((x0 0) ^ 2 / 2) / (4 * ((n : ℝ) + 1)) := by positivity
    have hsq_ge : (M * Real.exp ((x0 0) ^ 2 / 2) / (4 * ((n : ℝ) + 1))) ^ 2 ≤
        (Real.exp ((x0 0) ^ 2) * x0 0 / (Real.exp ((x0 0) ^ 2) + Z xs)) ^ 2 :=
      pow_le_pow_left₀ hfrac_nonneg hfrac_ge 2
    have hM_sq : M ^ 2 ≤ (x0 0) ^ 2 := by nlinarith
    have hexp_M : Real.exp (M ^ 2) ≤ Real.exp ((x0 0) ^ 2) := Real.exp_le_exp.mpr hM_sq
    have hlhs_eq : (M * Real.exp ((x0 0) ^ 2 / 2) / (4 * ((n : ℝ) + 1))) ^ 2 =
        M ^ 2 * Real.exp ((x0 0) ^ 2) / (16 * ((n : ℝ) + 1) ^ 2) := by
      have hsq_exp : (Real.exp ((x0 0) ^ 2 / 2)) ^ 2 = Real.exp ((x0 0) ^ 2) := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [div_pow, mul_pow, hsq_exp]
      ring
    rw [hlhs_eq] at hsq_ge
    calc
      M ^ 2 * Real.exp (M ^ 2) / (16 * ((n : ℝ) + 1) ^ 2)
          ≤ M ^ 2 * Real.exp ((x0 0) ^ 2) / (16 * ((n : ℝ) + 1) ^ 2) := by
            gcongr
      _ ≤ _ := hsq_ge
  have hg_int : Integrable (fun xs : Fin n → OneEuc => softmaxSq 1 (Fin.insertNth 0 x0 xs)) μn := by
    have hcont : Continuous (fun xs : Fin n → OneEuc => softmaxSq 1 (Fin.insertNth 0 x0 xs)) := by
      have heq : (fun xs : Fin n → OneEuc => softmaxSq 1 (Fin.insertNth 0 x0 xs)) = fun xs =>
          (Real.exp ((x0 0) ^ 2) * x0 0 /
            (Real.exp ((x0 0) ^ 2) + ∑ i : Fin n, Real.exp (x0 0 * xs i 0))) ^ 2 := by
        ext xs
        rw [softmaxSq_one_eq, Fin.sum_univ_succ]
        simp [sq]
      rw [heq]
      refine Continuous.pow (Continuous.div ?_ ?_ ?_) 2
      · exact continuous_const
      · fun_prop
      · intro xs
        have : 0 ≤ ∑ i : Fin n, Real.exp (x0 0 * xs i 0) :=
          Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
        linarith [Real.exp_pos ((x0 0) ^ 2)]
    have hbound_int : Integrable (fun _ : Fin n → OneEuc => (x0 0) ^ 2) μn := integrable_const _
    refine hbound_int.mono hcont.aestronglyMeasurable ?_
    filter_upwards with xs
    rw [Real.norm_of_nonneg (softmaxSq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    simpa using softmaxSq_le_sq (Fin.insertNth 0 x0 xs)
  have hset_le : ∫ xs in B, softmaxSq 1 (Fin.insertNth 0 x0 xs) ∂μn ≤
      ∫ xs, softmaxSq 1 (Fin.insertNth 0 x0 xs) ∂μn :=
    setIntegral_le_integral hg_int (ae_of_all μn fun xs => softmaxSq_nonneg _)
  have hconst_int : IntegrableOn (fun _ : Fin n → OneEuc =>
      M ^ 2 * Real.exp (M ^ 2) / (16 * ((n : ℝ) + 1) ^ 2)) B μn :=
    integrableOn_const (hs := hB_lt_top)
  have hmono := setIntegral_mono_on hconst_int hg_int.integrableOn hB_meas hpt_on_B
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
  calc
    M ^ 2 * Real.exp (M ^ 2) / (32 * ((n : ℝ) + 1) ^ 2)
        = (M ^ 2 * Real.exp (M ^ 2) / (16 * ((n : ℝ) + 1) ^ 2)) * (1 / 2) := by field_simp; ring
    _ ≤ (M ^ 2 * Real.exp (M ^ 2) / (16 * ((n : ℝ) + 1) ^ 2)) * μn.real B := by
      gcongr
    _ ≤ ∫ xs in B, softmaxSq 1 (Fin.insertNth 0 x0 xs) ∂μn := hmono
    _ ≤ ∫ xs, softmaxSq 1 (Fin.insertNth 0 x0 xs) ∂μn := hset_le

private lemma nu_real_Icc_ge {M : ℝ} (hM : 4 ≤ M) :
    (√(2 * Real.pi))⁻¹ * Real.exp (-(M + 1) ^ 2 / 2) ≤
      nu.real {x0 : OneEuc | M ≤ x0 0 ∧ x0 0 ≤ M + 1} := by
  have hA_eq : {x0 : OneEuc | M ≤ x0 0 ∧ x0 0 ≤ M + 1} =
      (fun y : OneEuc => y 0) ⁻¹' Set.Icc M (M + 1) := rfl
  rw [hA_eq, measureReal_def, ← Measure.map_apply (by fun_prop) measurableSet_Icc, map_eval0_nu]
  rw [← measureReal_def, show (gaussianReal 0 1).real (Set.Icc M (M + 1)) =
      ∫ t : ℝ, (Set.Icc M (M + 1)).indicator (fun _ => (1 : ℝ)) t ∂gaussianReal 0 1 by
    simp [integral_indicator measurableSet_Icc, smul_eq_mul]]
  have h1 : ∫ t : ℝ, (Set.Icc M (M + 1)).indicator (fun _ => (1 : ℝ)) t ∂gaussianReal 0 1 =
      ∫ t : ℝ, gaussianPDFReal 0 1 t * (Set.Icc M (M + 1)).indicator (fun _ => (1 : ℝ)) t ∂volume := by
    rw [integral_gaussianReal_eq_integral_smul (v := 1) one_ne_zero]
    rfl
  rw [h1]
  have hsplit : ∫ t : ℝ, gaussianPDFReal 0 1 t * (Set.Icc M (M + 1)).indicator (fun _ => (1 : ℝ)) t ∂volume =
      ∫ t in Set.Icc M (M + 1), gaussianPDFReal 0 1 t ∂volume := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1; ext t
    by_cases ht : t ∈ Set.Icc M (M + 1)
    · simp [ht]
    · simp [ht]
  rw [hsplit]
  have hpdf_int : IntegrableOn (gaussianPDFReal 0 1) (Set.Icc M (M + 1)) volume := by
    have hcont : Continuous (gaussianPDFReal 0 1) := by
      unfold gaussianPDFReal
      fun_prop
    exact hcont.continuousOn.integrableOn_Icc
  have hconst_int : IntegrableOn
      (fun _ : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(M + 1) ^ 2 / 2)) (Set.Icc M (M + 1)) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hpt : ∀ t ∈ Set.Icc M (M + 1),
      (√(2 * Real.pi))⁻¹ * Real.exp (-(M + 1) ^ 2 / 2) ≤ gaussianPDFReal 0 1 t := by
    intro t ht
    unfold gaussianPDFReal
    rw [NNReal.coe_one, mul_one, sub_zero, mul_one]
    have hsq : t ^ 2 ≤ (M + 1) ^ 2 := by
      have ht0 : 0 ≤ t := by linarith [ht.1]
      nlinarith [ht.1, ht.2]
    have hneg : -(M + 1) ^ 2 / 2 ≤ -(t ^ 2) / 2 := by linarith
    gcongr
  have hmono := setIntegral_mono_on hconst_int hpdf_int measurableSet_Icc hpt
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)] at hmono
  simpa using hmono

end OMA.Proof_mo_486182

section
open MeasureTheory ProbabilityTheory
open OMA.S_mo_486182 OMA.Proof_mo_486182

theorem OMA.solution : type_of% @OMA.S_mo_486182.main := by
  intro hall
  obtain ⟨C, hC⟩ := hall 1 one_pos 1 1 Matrix.PosDef.one
  let c0 : ℝ := 32 * √(2 * Real.pi)
  have hc0_pos : 0 < c0 := by positivity [Real.pi_pos]
  let M : ℝ := max 4 (c0 * max C 0 + 1)
  have hM4 : 4 ≤ M := le_max_left 4 _
  have hM1 : 1 ≤ M := by linarith
  have hMC : c0 * C < M := by
    have h1 : c0 * max C 0 + 1 ≤ M := le_max_right 4 _
    have h2 : c0 * C ≤ c0 * max C 0 := mul_le_mul_of_nonneg_left (le_max_left C 0) hc0_pos.le
    linarith
  obtain ⟨n0, hn0⟩ := exists_nat_gt (Real.exp ((M + 1) ^ 2 / 2))
  let n : ℕ := max 1 n0
  have hn1 : 1 ≤ n := le_max_left 1 n0
  have hn_exp : Real.exp ((M + 1) ^ 2 / 2) ≤ 2 * (n : ℝ) := by
    have h1 : Real.exp ((M + 1) ^ 2 / 2) ≤ (n : ℝ) :=
      hn0.le.trans (by exact_mod_cast le_max_right 1 n0)
    linarith
  have hupper := hC n
  change ∫ x, softmaxSq 1 x ∂(Measure.pi fun _ : Fin (n + 1) => nu) ≤ C / ((n : ℝ) + 1) ^ 2 at hupper
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => nu) 0
  have heq_prod : ∫ x, softmaxSq 1 x ∂(Measure.pi fun _ : Fin (n + 1) => nu) =
      ∫ p : OneEuc × (Fin n → OneEuc), softmaxSq 1 (Fin.insertNth 0 p.1 p.2)
        ∂(nu.prod (Measure.pi fun _ : Fin n => nu)) := by
    rw [← hmp.symm.integral_comp']
    rfl
  have hint_all : Integrable (softmaxSq (n := n) 1) (Measure.pi fun _ : Fin (n + 1) => nu) :=
    integrable_softmaxSq n
  have hint_prod : Integrable
      (fun p : OneEuc × (Fin n → OneEuc) => softmaxSq 1 (Fin.insertNth 0 p.1 p.2))
      (nu.prod (Measure.pi fun _ : Fin n => nu)) :=
    (hmp.symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding).mpr hint_all
  have hsplit_int : ∫ x, softmaxSq 1 x ∂(Measure.pi fun _ : Fin (n + 1) => nu) =
      ∫ x0 : OneEuc, ∫ xs : Fin n → OneEuc, softmaxSq 1 (Fin.insertNth 0 x0 xs)
        ∂(Measure.pi fun _ : Fin n => nu) ∂nu := by
    rw [heq_prod, integral_prod _ hint_prod]
  let g : OneEuc → ℝ := fun x0 =>
    ∫ xs : Fin n → OneEuc, softmaxSq 1 (Fin.insertNth 0 x0 xs) ∂(Measure.pi fun _ : Fin n => nu)
  have hg_int : Integrable g nu := hint_prod.integral_prod_left
  have hg_nonneg : ∀ x0 : OneEuc, 0 ≤ g x0 := fun x0 =>
    integral_nonneg fun xs => softmaxSq_nonneg _
  let A0 : Set OneEuc := {x0 : OneEuc | M ≤ x0 0 ∧ x0 0 ≤ M + 1}
  have hA0_meas : MeasurableSet A0 :=
    (show Measurable (fun y : OneEuc => y 0) by fun_prop) measurableSet_Icc
  have hset_le : ∫ x0 in A0, g x0 ∂nu ≤ ∫ x0, g x0 ∂nu :=
    setIntegral_le_integral hg_int (ae_of_all nu hg_nonneg)
  have hA0_const_int : IntegrableOn
      (fun _ : OneEuc => M ^ 2 * Real.exp (M ^ 2) / (32 * ((n : ℝ) + 1) ^ 2)) A0 nu :=
    integrableOn_const (hs := measure_ne_top nu A0)
  have hmono_outer := setIntegral_mono_on hA0_const_int hg_int.integrableOn hA0_meas
    fun x0 hx0 => inner_lower_bound hn1 M hM1 hn_exp x0 hx0.1 hx0.2
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono_outer
  have hA0_vol := nu_real_Icc_ge hM4
  have hexp_ge1 : 1 ≤ Real.exp (M ^ 2) * Real.exp (-(M + 1) ^ 2 / 2) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have : 0 ≤ M ^ 2 - (M + 1) ^ 2 / 2 := by nlinarith
    linarith
  have hlower : M ^ 2 / (c0 * ((n : ℝ) + 1) ^ 2) ≤
      ∫ x, softmaxSq 1 x ∂(Measure.pi fun _ : Fin (n + 1) => nu) := by
    rw [hsplit_int]
    calc
      M ^ 2 / (c0 * ((n : ℝ) + 1) ^ 2)
          = (M ^ 2 / (32 * ((n : ℝ) + 1) ^ 2)) * (√(2 * Real.pi))⁻¹ * 1 := by
            dsimp [c0]; field_simp
      _ ≤ (M ^ 2 / (32 * ((n : ℝ) + 1) ^ 2)) * (√(2 * Real.pi))⁻¹ *
            (Real.exp (M ^ 2) * Real.exp (-(M + 1) ^ 2 / 2)) := by
          gcongr
      _ = (M ^ 2 * Real.exp (M ^ 2) / (32 * ((n : ℝ) + 1) ^ 2)) *
            ((√(2 * Real.pi))⁻¹ * Real.exp (-(M + 1) ^ 2 / 2)) := by ring
      _ ≤ (M ^ 2 * Real.exp (M ^ 2) / (32 * ((n : ℝ) + 1) ^ 2)) * nu.real A0 := by
          gcongr
      _ ≤ ∫ x0 in A0, g x0 ∂nu := hmono_outer
      _ ≤ ∫ x0, g x0 ∂nu := hset_le
  have hcomb : M ^ 2 / (c0 * ((n : ℝ) + 1) ^ 2) ≤ C / ((n : ℝ) + 1) ^ 2 :=
    hlower.trans hupper
  have hden_pos : 0 < c0 * ((n : ℝ) + 1) ^ 2 := by positivity
  have hM2_le : M ^ 2 ≤ c0 * C := by
    have h1 := mul_le_mul_of_nonneg_right hcomb hden_pos.le
    calc
      M ^ 2 = (M ^ 2 / (c0 * ((n : ℝ) + 1) ^ 2)) * (c0 * ((n : ℝ) + 1) ^ 2) := by
        field_simp
      _ ≤ (C / ((n : ℝ) + 1) ^ 2) * (c0 * ((n : ℝ) + 1) ^ 2) := h1
      _ = c0 * C := by field_simp
  have hM_le_M2 : M ≤ M ^ 2 := by nlinarith
  linarith

end
