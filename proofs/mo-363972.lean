import OMAStatements.S_mo_363972

open MeasureTheory ProbabilityTheory

private noncomputable def He : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => Polynomial.X * He n + Polynomial.derivative (He n)

private lemma He_succ (n : ℕ) :
    He (n + 1) = Polynomial.X * He n + Polynomial.derivative (He n) := rfl

private lemma hasDerivAt_He_mul_exp (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (He n).eval x * Real.exp (x ^ 2 / 2))
      ((He (n + 1)).eval t * Real.exp (t ^ 2 / 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ => (He n).eval x) ((Polynomial.derivative (He n)).eval t) t :=
    (He n).hasDerivAt t
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (x ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2)
    convert hpow.exp using 1
    ring
  have hmul := h1.mul h2
  have heq : (Polynomial.derivative (He n)).eval t * Real.exp (t ^ 2 / 2) +
      (He n).eval t * (t * Real.exp (t ^ 2 / 2)) =
      (He (n + 1)).eval t * Real.exp (t ^ 2 / 2) := by
    rw [He_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    ring
  rw [heq] at hmul
  exact hmul

private lemma iteratedDeriv_exp_half_sq (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun x : ℝ => Real.exp (x ^ 2 / 2)) t =
      (He n).eval t * Real.exp (t ^ 2 / 2) := by
  induction n generalizing t with
  | zero => simp [He]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun x : ℝ => Real.exp (x ^ 2 / 2)) =
        fun x : ℝ => (He n).eval x * Real.exp (x ^ 2 / 2) := funext ih
    rw [hfun]
    exact (hasDerivAt_He_mul_exp n t).deriv

private lemma gaussianReal_moment (n : ℕ) :
    ∫ x : ℝ, x ^ n ∂(gaussianReal 0 1) = (He n).eval 0 := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]
    trivial
  have hm := iteratedDeriv_mgf_zero h0 n
  have hmgf : mgf id (gaussianReal 0 1) = fun t : ℝ => Real.exp (t ^ 2 / 2) := by
    rw [mgf_id_gaussianReal]
    ext t
    simp
  rw [hmgf, iteratedDeriv_exp_half_sq] at hm
  simpa using hm.symm

private lemma He_eval_zero_two : (He 2).eval 0 = 1 := by
  simp [He, Polynomial.derivative_X, Polynomial.derivative_one]

private lemma He_eval_zero_four : (He 4).eval 0 = 3 := by
  simp [He]
  norm_num

private lemma He_eval_zero_six : (He 6).eval 0 = 15 := by
  simp [He]
  norm_num

private lemma He_eval_zero_eight : (He 8).eval 0 = 105 := by
  simp [He]
  norm_num

private lemma integrable_pow_gaussianReal (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m) (gaussianReal 0 1) := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]
    trivial
  simpa using integrable_pow_of_mem_interior_integrableExpSet h0 m

private lemma integrable_Z_pow {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} (hXm : Measurable X) (hX : P.map X = gaussianReal 0 1) (m : ℕ) :
    Integrable (fun ω => (X ω ^ 2 - 1) ^ m) P := by
  change Integrable ((fun x : ℝ => (x ^ 2 - 1) ^ m) ∘ X) P
  rw [← integrable_map_measure (by fun_prop) hXm.aemeasurable, hX]
  induction m with
  | zero => simp
  | succ m _ =>
    have hpoly : ∀ x : ℝ, (x ^ 2 - 1) ^ (m + 1) =
        ∑ k ∈ Finset.range (m + 2),
          ((-1 : ℝ) ^ (m + 1 - k) * ((m + 1).choose k : ℝ)) * x ^ (2 * k) := by
      intro x
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun k hk => ?_
      ring
    simp_rw [hpoly]
    refine integrable_finsetSum _ fun k _ => ?_
    exact (integrable_pow_gaussianReal (2 * k)).const_mul _

private lemma integral_Z_one {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} (hXm : Measurable X) (hX : P.map X = gaussianReal 0 1) :
    ∫ ω, (X ω ^ 2 - 1) ∂P = 0 := by
  have hm : ∫ ω, (X ω ^ 2 - 1) ∂P = ∫ x : ℝ, (x ^ 2 - 1) ∂(gaussianReal 0 1) := by
    rw [← hX, integral_map hXm.aemeasurable (by fun_prop)]
  rw [hm, integral_sub (integrable_pow_gaussianReal 2) (integrable_const 1)]
  have h2 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    rw [gaussianReal_moment 2, He_eval_zero_two]
  simp [h2]

private lemma integral_Z_two {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} (hXm : Measurable X) (hX : P.map X = gaussianReal 0 1) :
    ∫ ω, (X ω ^ 2 - 1) ^ 2 ∂P = 2 := by
  have hm : ∫ ω, (X ω ^ 2 - 1) ^ 2 ∂P = ∫ x : ℝ, (x ^ 4 - 2 * x ^ 2 + 1) ∂(gaussianReal 0 1) := by
    rw [← hX, integral_map hXm.aemeasurable (by fun_prop)]
    congr 1; ext x; ring
  rw [hm]
  have hi4 := integrable_pow_gaussianReal 4
  have hi2 := (integrable_pow_gaussianReal 2).const_mul (2 : ℝ)
  have hsub : Integrable (fun x : ℝ => x ^ 4 - 2 * x ^ 2) (gaussianReal 0 1) := hi4.sub hi2
  have hsplit : ∫ x : ℝ, (x ^ 4 - 2 * x ^ 2 + 1) ∂(gaussianReal 0 1) =
      (∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1)) - 2 * (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1)) +
      (∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1)) := by
    rw [integral_add hsub (integrable_const 1), integral_sub hi4 hi2, integral_const_mul]
  rw [hsplit]
  have h4 : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
    rw [gaussianReal_moment 4, He_eval_zero_four]
  have h2 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    rw [gaussianReal_moment 2, He_eval_zero_two]
  simp [h4, h2]
  norm_num

private lemma integral_Z_four {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} (hXm : Measurable X) (hX : P.map X = gaussianReal 0 1) :
    ∫ ω, (X ω ^ 2 - 1) ^ 4 ∂P = 60 := by
  have hm : ∫ ω, (X ω ^ 2 - 1) ^ 4 ∂P =
      ∫ x : ℝ, (x ^ 8 - 4 * x ^ 6 + 6 * x ^ 4 - 4 * x ^ 2 + 1) ∂(gaussianReal 0 1) := by
    rw [← hX, integral_map hXm.aemeasurable (by fun_prop)]
    congr 1; ext x; ring
  rw [hm]
  have hi8 := integrable_pow_gaussianReal 8
  have hi6 := (integrable_pow_gaussianReal 6).const_mul (4 : ℝ)
  have hi4 := (integrable_pow_gaussianReal 4).const_mul (6 : ℝ)
  have hi2 := (integrable_pow_gaussianReal 2).const_mul (4 : ℝ)
  have h1 : Integrable (fun x : ℝ => x ^ 8 - 4 * x ^ 6) (gaussianReal 0 1) := hi8.sub hi6
  have h2i : Integrable (fun x : ℝ => x ^ 8 - 4 * x ^ 6 + 6 * x ^ 4) (gaussianReal 0 1) := h1.add hi4
  have h3 : Integrable (fun x : ℝ => x ^ 8 - 4 * x ^ 6 + 6 * x ^ 4 - 4 * x ^ 2) (gaussianReal 0 1) := h2i.sub hi2
  have hsplit : ∫ x : ℝ, (x ^ 8 - 4 * x ^ 6 + 6 * x ^ 4 - 4 * x ^ 2 + 1) ∂(gaussianReal 0 1) =
      (∫ x : ℝ, x ^ 8 ∂(gaussianReal 0 1)) - 4 * (∫ x : ℝ, x ^ 6 ∂(gaussianReal 0 1)) +
      6 * (∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1)) - 4 * (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1)) +
      (∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1)) := by
    rw [integral_add h3 (integrable_const 1), integral_sub h2i hi2, integral_add h1 hi4,
      integral_sub hi8 hi6, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hsplit]
  have h8 : ∫ x : ℝ, x ^ 8 ∂(gaussianReal 0 1) = 105 := by
    rw [gaussianReal_moment 8, He_eval_zero_eight]
  have h6 : ∫ x : ℝ, x ^ 6 ∂(gaussianReal 0 1) = 15 := by
    rw [gaussianReal_moment 6, He_eval_zero_six]
  have h4 : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
    rw [gaussianReal_moment 4, He_eval_zero_four]
  have h2 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    rw [gaussianReal_moment 2, He_eval_zero_two]
  simp [h8, h6, h4, h2]
  norm_num

private lemma abs_mul_four_le_sum_pow_four (a b c d : ℝ) :
    ‖a * b * c * d‖ ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  rw [Real.norm_eq_abs]
  have hab : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hcd : |c * d| ≤ (c ^ 2 + d ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|c| - |d|), sq_abs c, sq_abs d]
  have hmul : |a * b * c * d| ≤ ((a ^ 2 + b ^ 2) / 2) * ((c ^ 2 + d ^ 2) / 2) := by
    calc |a * b * c * d| = |a * b| * |c * d| := by rw [mul_assoc, abs_mul]
      _ ≤ ((a ^ 2 + b ^ 2) / 2) * ((c ^ 2 + d ^ 2) / 2) :=
        mul_le_mul hab hcd (abs_nonneg _) (by positivity)
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2),
    sq_nonneg ((a ^ 2 + b ^ 2) - (c ^ 2 + d ^ 2)), sq_nonneg a, sq_nonneg b,
    sq_nonneg c, sq_nonneg d]

private lemma abs_mul_two_le_sum_sq (a b : ℝ) :
    ‖a * b‖ ≤ a ^ 2 + b ^ 2 := by
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

theorem OMA.solution : type_of% @OMA.S_mo_363972.main := by
  refine ⟨1 / 2000, by norm_num, ?_⟩
  intro n hn a ha Ω _ P _ X hXm hIndep hLaw
  let Z : Fin n → Ω → ℝ := fun k ω => (X k ω) ^ 2 - 1
  let Y : Ω → ℝ := fun ω => ∑ k : Fin n, a k * Z k ω
  have hZm : ∀ k, Measurable (Z k) := fun k => ((hXm k).pow_const 2).sub measurable_const
  have hYm : Measurable Y := Finset.measurable_sum _ fun k _ => (hZm k).const_mul (a k)
  have hZint1 : ∀ k, Integrable (Z k) P := fun k => by
    simpa [Z] using integrable_Z_pow P (hXm k) (hLaw k) 1
  have hZint2 : ∀ k, Integrable (fun ω => (Z k ω) ^ 2) P := fun k =>
    integrable_Z_pow P (hXm k) (hLaw k) 2
  have hZint4 : ∀ k, Integrable (fun ω => (Z k ω) ^ 4) P := fun k =>
    integrable_Z_pow P (hXm k) (hLaw k) 4
  have hEZ1 : ∀ k, ∫ ω, Z k ω ∂P = 0 := fun k => integral_Z_one P (hXm k) (hLaw k)
  have hEZ2 : ∀ k, ∫ ω, (Z k ω) ^ 2 ∂P = 2 := fun k => integral_Z_two P (hXm k) (hLaw k)
  have hEZ4 : ∀ k, ∫ ω, (Z k ω) ^ 4 ∂P = 60 := fun k => integral_Z_four P (hXm k) (hLaw k)
  have hZmul2_int : ∀ i j, Integrable (fun ω => Z i ω * Z j ω) P := fun i j => by
    refine ((hZint2 i).add (hZint2 j)).mono (((hZm i).mul (hZm j)).aestronglyMeasurable) ?_
    filter_upwards with ω
    have hnn : 0 ≤ (Z i ω) ^ 2 + (Z j ω) ^ 2 := by positivity
    simpa [Real.norm_of_nonneg hnn] using abs_mul_two_le_sum_sq (Z i ω) (Z j ω)
  have hZmul4_int : ∀ i j k l, Integrable (fun ω => Z i ω * Z j ω * Z k ω * Z l ω) P :=
    fun i j k l => by
    refine ((((hZint4 i).add (hZint4 j)).add (hZint4 k)).add (hZint4 l)).mono
      (((((hZm i).mul (hZm j)).mul (hZm k)).mul (hZm l)).aestronglyMeasurable) ?_
    filter_upwards with ω
    have hnn : 0 ≤ (Z i ω) ^ 4 + (Z j ω) ^ 4 + (Z k ω) ^ 4 + (Z l ω) ^ 4 := by positivity
    simpa [Real.norm_of_nonneg hnn] using abs_mul_four_le_sum_pow_four (Z i ω) (Z j ω) (Z k ω) (Z l ω)
  have hYint1 : Integrable Y P :=
    integrable_finsetSum _ fun k _ => (hZint1 k).const_mul (a k)
  have hYint2 : Integrable (fun ω => (Y ω) ^ 2) P := by
    have hEq : (fun ω => (Y ω) ^ 2) = fun ω => ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * (Z i ω * Z j ω) := by
      ext ω
      simp only [Y, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hEq]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    exact (hZmul2_int i j).const_mul _
  have hYint4 : Integrable (fun ω => (Y ω) ^ 4) P := by
    have hEq : (fun ω => (Y ω) ^ 4) = fun ω =>
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (a i * a j * a k * a l) * (Z i ω * Z j ω * Z k ω * Z l ω) := by
      ext ω
      simp only [Y, pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hEq]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
    exact (hZmul4_int i j k l).const_mul _
  have hYabs_int : Integrable (fun ω => |Y ω|) P := by
    refine ((integrable_const (1 : ℝ)).add hYint2).mono hYm.abs.aestronglyMeasurable ?_
    filter_upwards with ω
    have hnn : 0 ≤ ((fun _ : Ω => (1 : ℝ)) + fun ω => (Y ω) ^ 2) ω := by
      change 0 ≤ 1 + (Y ω) ^ 2; positivity
    rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg hnn]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|Y ω| - 1), sq_abs (Y ω)]
  have hEY1 : ∫ ω, Y ω ∂P = 0 := by
    simp only [Y]
    rw [integral_finsetSum _ fun k _ => (hZint1 k).const_mul (a k)]
    simp [integral_const_mul, hEZ1]
  let S : ℝ := ∑ k : Fin n, (a k) ^ 2
  have hS_pos : 0 < S := by
    have ⟨k0⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos' (fun k _ => sq_nonneg (a k)) ⟨k0, Finset.mem_univ k0, sq_pos_of_pos (ha k0)⟩
  have hEY2 : ∫ ω, (Y ω) ^ 2 ∂P = 2 * S := by
    have hEq : (fun ω => (Y ω) ^ 2) = fun ω => ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * (Z i ω * Z j ω) := by
      ext ω
      simp only [Y, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hEq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hZmul2_int i j).const_mul _]
    have hrow : ∀ i : Fin n, ∫ ω, (∑ j : Fin n, (a i * a j) * (Z i ω * Z j ω)) ∂P = 2 * (a i) ^ 2 := by
      intro i
      rw [integral_finsetSum _ fun j _ => (hZmul2_int i j).const_mul _]
      rw [Finset.sum_eq_single i]
      · rw [integral_const_mul]
        have hsq : (fun ω => Z i ω * Z i ω) = fun ω => (Z i ω) ^ 2 := by ext ω; ring
        rw [hsq, hEZ2 i]
        ring
      · intro j _ hji
        rw [integral_const_mul]
        have hind : ∫ ω, (Z i ω * Z j ω) ∂P = (∫ ω, Z i ω ∂P) * (∫ ω, Z j ω ∂P) := by
          have := (hIndep.indepFun hji.symm).integral_fun_comp_mul_comp
            (f := fun x => x ^ 2 - 1) (g := fun x => x ^ 2 - 1)
            (hXm i).aemeasurable (hXm j).aemeasurable
            (by fun_prop) (by fun_prop)
          simpa [Z] using this
        rw [hind, hEZ1 i, hEZ1 j]
        ring
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hrow, ← Finset.mul_sum, S]
  have hZ4_bound : ∀ i j k l : Fin n,
      ∫ ω, Z i ω * Z j ω * Z k ω * Z l ω ∂P ≤
        (if i = j ∧ k = l then (60 : ℝ) else 0) +
        (if i = k ∧ j = l then (60 : ℝ) else 0) +
        (if i = l ∧ j = k then (60 : ℝ) else 0) := by
    intro i j k l
    let c : Fin n → ℕ := fun r =>
      (if r = i then 1 else 0) + (if r = j then 1 else 0) +
      (if r = k then 1 else 0) + (if r = l then 1 else 0)
    have hprod_eq : (fun ω => Z i ω * Z j ω * Z k ω * Z l ω) =
        fun ω => ∏ r : Fin n, (fun x : ℝ => (x ^ 2 - 1) ^ (c r)) (X r ω) := by
      ext ω
      have h1 : ∀ u : Fin n, Z u ω = ∏ r : Fin n, (Z r ω) ^ (if r = u then 1 else 0) := by
        intro u
        rw [Finset.prod_eq_single u]
        · simp
        · intro r _ hru; simp [hru]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      conv_lhs =>
        rw [h1 i, h1 j, h1 k, h1 l]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp only [Z, c, pow_add, mul_assoc]
    rw [hprod_eq]
    have hfact := hIndep.integral_fun_prod_comp (fun r => (hXm r).aemeasurable)
      (fun r => (by fun_prop : Measurable (fun x : ℝ => (x ^ 2 - 1) ^ (c r))).aestronglyMeasurable)
    rw [hfact]
    by_cases hsingleton : ∃ r : Fin n, c r = 1
    · obtain ⟨r0, hr0⟩ := hsingleton
      have hzero : ∫ ω, (X r0 ω ^ 2 - 1) ^ c r0 ∂P = 0 := by
        rw [hr0]; simpa [Z] using hEZ1 r0
      have hprod0 : ∏ r : Fin n, ∫ ω, (X r ω ^ 2 - 1) ^ c r ∂P = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r0) hzero
      rw [hprod0]
      positivity
    · push Not at hsingleton
      have hc_le : ∀ r, c r ≤ 4 := by
        intro r
        dsimp [c]
        split_ifs <;> omega
      have hval : ∏ r : Fin n, ∫ ω, (X r ω ^ 2 - 1) ^ c r ∂P ≤ 60 := by
        by_cases hall : i = j ∧ j = k ∧ k = l
        · rcases hall with ⟨rfl, rfl, rfl⟩
          rw [Finset.prod_eq_single i]
          · have hc4 : c i = 4 := by simp [c]
            rw [hc4]
            simpa [Z] using (hEZ4 i).le
          · intro r _ hri
            have hc0 : c r = 0 := by simp [c, hri]
            simp [hc0]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · have hc_not4 : ∀ r, c r ≠ 4 := by
            intro r hr4
            apply hall
            dsimp [c] at hr4
            have : r = i ∧ r = j ∧ r = k ∧ r = l := by
              by_contra h
              split_ifs at hr4 <;> simp_all <;> omega
            rcases this with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨rfl, rfl, rfl⟩
          have hc_not3 : ∀ r, c r ≠ 3 := by
            intro r hr3
            have hsum_other : (∑ u : Fin n, c u) = 4 := by
              simp only [c, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have hlt : ∃ u ≠ r, c u = 1 := by
              by_contra hnone
              push Not at hnone
              have hge : ∀ u ≠ r, c u = 0 ∨ 2 ≤ c u := by
                intro u hur
                have := hsingleton u
                omega
              have : ∃ u ≠ r, 1 ≤ c u := by
                by_contra h0
                push Not at h0
                have hzero : ∀ u ∈ Finset.univ.erase r, c u = 0 := fun u hu => by
                  have := h0 u (Finset.ne_of_mem_erase hu); omega
                have hsum' : ∑ u : Fin n, c u = c r := by
                  rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ r), Finset.sum_eq_zero hzero, add_zero]
                omega
              obtain ⟨u, hur, hu1⟩ := this
              have hu2 : 2 ≤ c u := by cases hge u hur with | inl h => omega | inr h => exact h
              have hle : c r + c u ≤ ∑ w : Fin n, c w := by
                have := Finset.add_le_sum (fun w _ => Nat.zero_le (c w)) (Finset.mem_univ r) (Finset.mem_univ u) hur.symm
                exact this
              omega
            obtain ⟨u, _, hu1⟩ := hlt
            exact hsingleton u hu1
          have hterm : ∀ r, ∫ ω, (X r ω ^ 2 - 1) ^ c r ∂P ≤ 2 := by
            intro r
            have h1 := hsingleton r
            have h3 := hc_not3 r
            have h4 := hc_not4 r
            have hle := hc_le r
            have hcases : c r = 0 ∨ c r = 2 := by omega
            cases hcases with
            | inl h0 => simp [h0]
            | inr h2 => rw [h2]; simpa [Z] using (hEZ2 r).le
          have hnn : ∀ r, 0 ≤ ∫ ω, (X r ω ^ 2 - 1) ^ c r ∂P := by
            intro r
            have h1 := hsingleton r
            have h3 := hc_not3 r
            have h4 := hc_not4 r
            have hle := hc_le r
            have hcases : c r = 0 ∨ c r = 2 := by omega
            cases hcases with
            | inl h0 => simp [h0]
            | inr h2 => rw [h2]; linarith [show ∫ ω, (X r ω ^ 2 - 1) ^ 2 ∂P = 2 by simpa [Z] using hEZ2 r]
          calc ∏ r : Fin n, ∫ ω, (X r ω ^ 2 - 1) ^ c r ∂P
              ≤ ∏ r : Fin n, (if c r = 2 then (2 : ℝ) else 1) := by
                refine Finset.prod_le_prod (fun r _ => hnn r) fun r _ => ?_
                have h1 := hsingleton r; have h3 := hc_not3 r; have h4 := hc_not4 r; have hle := hc_le r
                have hcases : c r = 0 ∨ c r = 2 := by omega
                cases hcases with
                | inl h0 => simp [h0]
                | inr h2 => simp [h2, hEZ2 r, Z]
            _ = (2 : ℝ) ^ (Finset.univ.filter fun r => c r = 2).card := by
                rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            _ ≤ 60 := by
                have hcard : 2 * (Finset.univ.filter fun r => c r = 2).card ≤ 4 := by
                  have hsum_eq : ∑ r : Fin n, c r = 4 := by
                    simp only [c, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                  calc 2 * (Finset.univ.filter fun r => c r = 2).card
                      = ∑ r ∈ Finset.univ.filter (fun r => c r = 2), c r := by
                        symm
                        rw [Finset.sum_congr rfl fun r hr => (Finset.mem_filter.mp hr).2,
                          Finset.sum_const, smul_eq_mul, mul_comm]
                    _ ≤ ∑ r : Fin n, c r := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
                    _ = 4 := hsum_eq
                have hle2 : (Finset.univ.filter fun r => c r = 2).card ≤ 2 := by omega
                calc (2 : ℝ) ^ (Finset.univ.filter fun r => c r = 2).card
                    ≤ (2 : ℝ) ^ 2 := by gcongr; norm_num
                  _ ≤ 60 := by norm_num
      have hpair : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
        by_cases hij : i = j
        · by_cases hkl : k = l
          · exact Or.inl ⟨hij, hkl⟩
          · subst hij
            by_cases hik : i = k
            · subst hik
              exfalso; exact hsingleton l (by simp [c, Ne.symm hkl])
            · exfalso; exact hsingleton k (by simp [c, Ne.symm hik, hkl])
        · by_cases hik : i = k
          · by_cases hjl : j = l
            · exact Or.inr (Or.inl ⟨hik, hjl⟩)
            · subst hik
              by_cases hil : i = l
              · subst hil
                exfalso; exact hsingleton j (by simp [c, Ne.symm hij])
              · exfalso; exact hsingleton l (by simp [c, Ne.symm hil, Ne.symm hjl])
          · by_cases hil : i = l
            · by_cases hjk : j = k
              · exact Or.inr (Or.inr ⟨hil, hjk⟩)
              · subst hil
                exfalso; exact hsingleton j (by simp [c, Ne.symm hij, hjk])
            · exfalso; exact hsingleton i (by simp [c, hij, hik, hil])
      have hite_nn : ∀ p : Prop, ∀ [Decidable p], (0 : ℝ) ≤ if p then 60 else 0 := fun p _ => by
        split_ifs <;> norm_num
      rcases hpair with ⟨hij, hkl⟩ | ⟨hik, hjl⟩ | ⟨hil, hjk⟩
      · calc ∏ r : Fin n, ∫ ω, (X r ω ^ 2 - 1) ^ c r ∂P
            ≤ 60 := hval
          _ ≤ (if i = j ∧ k = l then (60 : ℝ) else 0) +
              (if i = k ∧ j = l then (60 : ℝ) else 0) +
              (if i = l ∧ j = k then (60 : ℝ) else 0) := by
            have h1 := hite_nn (i = k ∧ j = l)
            have h2 := hite_nn (i = l ∧ j = k)
            rw [if_pos ⟨hij, hkl⟩]
            linarith
      · calc ∏ r : Fin n, ∫ ω, (X r ω ^ 2 - 1) ^ c r ∂P
            ≤ 60 := hval
          _ ≤ (if i = j ∧ k = l then (60 : ℝ) else 0) +
              (if i = k ∧ j = l then (60 : ℝ) else 0) +
              (if i = l ∧ j = k then (60 : ℝ) else 0) := by
            have h0 : (60 : ℝ) ≤ if i = k ∧ j = l then 60 else 0 := by rw [if_pos ⟨hik, hjl⟩]
            have h1 := hite_nn (i = j ∧ k = l)
            have h2 := hite_nn (i = l ∧ j = k)
            linarith
      · calc ∏ r : Fin n, ∫ ω, (X r ω ^ 2 - 1) ^ c r ∂P
            ≤ 60 := hval
          _ ≤ (if i = j ∧ k = l then (60 : ℝ) else 0) +
              (if i = k ∧ j = l then (60 : ℝ) else 0) +
              (if i = l ∧ j = k then (60 : ℝ) else 0) := by
            have h0 : (60 : ℝ) ≤ if i = l ∧ j = k then 60 else 0 := by rw [if_pos ⟨hil, hjk⟩]
            have h1 := hite_nn (i = j ∧ k = l)
            have h2 := hite_nn (i = k ∧ j = l)
            linarith
  have hEY4 : ∫ ω, (Y ω) ^ 4 ∂P ≤ 180 * S ^ 2 := by
    have hEq : (fun ω => (Y ω) ^ 4) = fun ω =>
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (a i * a j * a k * a l) * (Z i ω * Z j ω * Z k ω * Z l ω) := by
      ext ω
      simp only [Y, pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hEq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hZmul4_int i j k l).const_mul _]
    have hsum1 : ∑ i : Fin n, ∫ ω, (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (a i * a j * a k * a l) * (Z i ω * Z j ω * Z k ω * Z l ω)) ∂P =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (a i * a j * a k * a l) * ∫ ω, (Z i ω * Z j ω * Z k ω * Z l ω) ∂P := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
        integrable_finsetSum _ fun l _ => (hZmul4_int i j k l).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hZmul4_int i j k l).const_mul _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => (hZmul4_int i j k l).const_mul _]
      refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
    rw [hsum1]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (a i * a j * a k * a l) * ∫ ω, (Z i ω * Z j ω * Z k ω * Z l ω) ∂P
        ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (a i * a j * a k * a l) *
              ((if i = j ∧ k = l then (60 : ℝ) else 0) +
               (if i = k ∧ j = l then (60 : ℝ) else 0) +
               (if i = l ∧ j = k then (60 : ℝ) else 0)) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          exact mul_le_mul_of_nonneg_left (hZ4_bound i j k l)
            (mul_nonneg (mul_nonneg (mul_nonneg (ha i).le (ha j).le) (ha k).le) (ha l).le)
      _ = 180 * S ^ 2 := by
          simp only [mul_add, Finset.sum_add_distrib]
          have hs1 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (a i * a j * a k * a l) * (if i = j ∧ k = l then (60 : ℝ) else 0) = 60 * S ^ 2 := by
            have hinner : ∀ i j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
                (a i * a j * a k * a l) * (if i = j ∧ k = l then (60 : ℝ) else 0) =
                (if i = j then 60 * (a i) ^ 2 * S else 0) := by
              intro i j
              by_cases hij : i = j
              · subst hij
                simp only [true_and, ↓reduceIte]
                have : ∀ k : Fin n, ∑ l : Fin n, (a i * a i * a k * a l) * (if k = l then (60 : ℝ) else 0) =
                    60 * (a i) ^ 2 * (a k) ^ 2 := by
                  intro k
                  rw [Finset.sum_eq_single k]
                  · simp; ring
                  · intro l _ hkl; simp [Ne.symm hkl]
                  · intro hk; exact absurd (Finset.mem_univ k) hk
                simp_rw [this, ← Finset.mul_sum, S]
              · simp [hij]
            simp_rw [hinner]
            have houter : ∀ i : Fin n, ∑ j : Fin n, (if i = j then 60 * (a i) ^ 2 * S else 0) =
                60 * (a i) ^ 2 * S := by
              intro i
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Ne.symm hji]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            simp_rw [houter, ← Finset.sum_mul, ← Finset.mul_sum, S]
            ring
          have hs2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (a i * a j * a k * a l) * (if i = k ∧ j = l then (60 : ℝ) else 0) = 60 * S ^ 2 := by
            rw [← hs1]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
              by_cases h1 : i = k <;> by_cases h2 : j = l
              · simp only [h1, h2, and_self, ↓reduceIte]; ring
              · simp only [h1, h2, Ne.symm h2, and_false, ↓reduceIte, mul_zero]
              · simp only [h1, h2, false_and, ↓reduceIte, mul_zero]
              · simp only [h1, h2, false_and, ↓reduceIte, mul_zero]
          have hs3 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (a i * a j * a k * a l) * (if i = l ∧ j = k then (60 : ℝ) else 0) = 60 * S ^ 2 := by
            rw [← hs1]
            refine Finset.sum_congr rfl fun i _ => ?_
            have := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) =>
              Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
                (f := fun k l => (a i * a j * a k * a l) * (if i = l ∧ j = k then (60 : ℝ) else 0)))
            rw [this, Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
              by_cases h1 : i = l <;> by_cases h2 : j = k
              · simp only [h1, h2, and_self, ↓reduceIte]; ring
              · simp only [h1, h2, Ne.symm h2, and_false, ↓reduceIte, mul_zero]
              · simp only [h1, h2, false_and, ↓reduceIte, mul_zero]
              · simp only [h1, h2, false_and, ↓reduceIte, mul_zero]
          linarith
  -- Now finish via 4th-moment lower bound on E[|Y|] and E[Y_+]
  let s : ℝ := Real.sqrt S
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hS_pos
  have hs_sq : s ^ 2 = S := Real.sq_sqrt hS_pos.le
  let M : ℝ := 15 * s
  have hM_pos : 0 < M := by positivity
  have h_pt1 : ∀ ω, (Y ω) ^ 2 ≤ M * |Y ω| + (Y ω) ^ 4 / M ^ 2 := by
    intro ω
    by_cases h : |Y ω| ≤ M
    · have h1 : (Y ω) ^ 2 ≤ M * |Y ω| := by
        calc (Y ω) ^ 2 = |Y ω| * |Y ω| := by rw [← sq_abs, sq]
          _ ≤ M * |Y ω| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
      have h2 : 0 ≤ (Y ω) ^ 4 / M ^ 2 := by positivity
      linarith
    · push Not at h
      have h1 : (Y ω) ^ 2 * M ^ 2 ≤ (Y ω) ^ 4 := by
        have hsq : M ^ 2 ≤ (Y ω) ^ 2 := by
          calc M ^ 2 ≤ |Y ω| ^ 2 := by gcongr
            _ = (Y ω) ^ 2 := sq_abs _
        calc (Y ω) ^ 2 * M ^ 2 ≤ (Y ω) ^ 2 * (Y ω) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
          _ = (Y ω) ^ 4 := by ring
      have h2 : (Y ω) ^ 2 ≤ (Y ω) ^ 4 / M ^ 2 := (le_div_iff₀ (sq_pos_of_pos hM_pos)).mpr h1
      have h3 : 0 ≤ M * |Y ω| := by positivity
      linarith
  have h_int1 : 2 * s ^ 2 ≤ M * (∫ ω, |Y ω| ∂P) + 180 * s ^ 4 / M ^ 2 := by
    have hint : ∫ ω, (Y ω) ^ 2 ∂P ≤ ∫ ω, (M * |Y ω| + (Y ω) ^ 4 / M ^ 2) ∂P :=
      integral_mono hYint2 ((hYabs_int.const_mul M).add (hYint4.div_const (M ^ 2))) h_pt1
    have hdiv : ∫ ω, (Y ω) ^ 4 / M ^ 2 ∂P = (∫ ω, (Y ω) ^ 4 ∂P) / M ^ 2 := by
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const]
    rw [integral_add (hYabs_int.const_mul M) (hYint4.div_const (M ^ 2)),
      integral_const_mul, hdiv, hEY2, ← hs_sq] at hint
    have h4 : (∫ ω, (Y ω) ^ 4 ∂P) / M ^ 2 ≤ 180 * s ^ 4 / M ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg M)
      calc ∫ ω, (Y ω) ^ 4 ∂P ≤ 180 * S ^ 2 := hEY4
        _ = 180 * s ^ 4 := by rw [← hs_sq]; ring
    linarith
  have hEabs : (2 / 25 : ℝ) * s ≤ ∫ ω, |Y ω| ∂P := by
    have hM2 : M ^ 2 = 225 * s ^ 2 := by simp only [M]; ring
    have hfrac : 180 * s ^ 4 / M ^ 2 = (4 / 5 : ℝ) * s ^ 2 := by
      rw [hM2]
      field_simp [hs_pos.ne']
      ring
    rw [hfrac] at h_int1
    have h25 : (6 / 5 : ℝ) * s ^ 2 ≤ 15 * s * ∫ ω, |Y ω| ∂P := by
      simpa [M] using (by linarith : (6 / 5 : ℝ) * s ^ 2 ≤ M * ∫ ω, |Y ω| ∂P)
    nlinarith [hs_pos]
  let Ypos : Ω → ℝ := fun ω => max (Y ω) 0
  have hYpos_int : Integrable Ypos P := by
    have : Ypos = fun ω => (|Y ω| + Y ω) / 2 := by
      ext ω
      by_cases h : 0 ≤ Y ω
      · simp [Ypos, max_eq_left h, abs_of_nonneg h]
      · simp [Ypos, max_eq_right (le_of_not_ge h), abs_of_neg (lt_of_not_ge h)]
    rw [this]
    exact (hYabs_int.add hYint1).div_const 2
  have hEYpos : (1 / 25 : ℝ) * s ≤ ∫ ω, Ypos ω ∂P := by
    have hEq : (fun ω => |Y ω|) = fun ω => 2 * Ypos ω - Y ω := by
      ext ω
      by_cases h : 0 ≤ Y ω
      · simp [Ypos, max_eq_left h, abs_of_nonneg h]; ring
      · simp [Ypos, max_eq_right (le_of_not_ge h), abs_of_neg (lt_of_not_ge h)]
    have hint : ∫ ω, |Y ω| ∂P = 2 * (∫ ω, Ypos ω ∂P) - ∫ ω, Y ω ∂P := by
      rw [hEq, integral_sub (hYpos_int.const_mul 2) hYint1, integral_const_mul]
    rw [hEY1, sub_zero] at hint
    linarith
  let A : Set Ω := {ω | Y ω > (1 / 2000 : ℝ) * s}
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hYm
  let t : ℝ := 1 / (50 * s)
  have ht_pos : 0 < t := by positivity
  have h_pt2 : ∀ ω, Ypos ω ≤ (1 / 2000 : ℝ) * s + (t / 2) * (Y ω) ^ 2 +
      (1 / (2 * t)) * A.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · have hind : A.indicator (fun _ => (1 : ℝ)) ω = 1 := Set.indicator_of_mem hω _
      rw [hind, mul_one]
      have hsq1 : 2 * Ypos ω ≤ t * (Ypos ω) ^ 2 + 1 / t := by
        have h0 : 0 ≤ (t * Ypos ω - 1) ^ 2 := sq_nonneg _
        have h1 : 2 * t * Ypos ω ≤ t ^ 2 * (Ypos ω) ^ 2 + 1 := by linarith
        calc 2 * Ypos ω = (2 * t * Ypos ω) / t := by field_simp [ht_pos.ne']
          _ ≤ (t ^ 2 * (Ypos ω) ^ 2 + 1) / t := div_le_div_of_nonneg_right h1 ht_pos.le
          _ = t * (Ypos ω) ^ 2 + 1 / t := by field_simp [ht_pos.ne']
      have hYpos_sq : (Ypos ω) ^ 2 ≤ (Y ω) ^ 2 := by
        by_cases hy : 0 ≤ Y ω
        · simp [Ypos, max_eq_left hy]
        · simp [Ypos, max_eq_right (le_of_not_ge hy)]; exact sq_nonneg _
      have : Ypos ω ≤ (t / 2) * (Y ω) ^ 2 + 1 / (2 * t) := by
        have hhalf : (t * (Ypos ω) ^ 2 + 1 / t) / 2 = (t / 2) * (Ypos ω) ^ 2 + 1 / (2 * t) := by
          field_simp [ht_pos.ne']
        have h12 : (t / 2) * (Ypos ω) ^ 2 ≤ (t / 2) * (Y ω) ^ 2 := by gcongr
        linarith
      have hcs : 0 ≤ (1 / 2000 : ℝ) * s := by positivity
      linarith
    · have hind : A.indicator (fun _ => (1 : ℝ)) ω = 0 := Set.indicator_of_notMem hω _
      rw [hind, mul_zero, add_zero]
      have hy_le : Y ω ≤ (1 / 2000 : ℝ) * s := by
        simpa [A] using hω
      have hypos_le : Ypos ω ≤ (1 / 2000 : ℝ) * s := max_le hy_le (by positivity)
      have hsq : 0 ≤ (t / 2) * (Y ω) ^ 2 := by positivity
      linarith
  have hind_int : Integrable (fun ω => A.indicator (fun _ => (1 : ℝ)) ω) P :=
    (integrable_const (1 : ℝ)).indicator hAm
  have h_int2 : (1 / 25 : ℝ) * s ≤ (1 / 2000 : ℝ) * s + (t / 2) * (2 * s ^ 2) +
      (1 / (2 * t)) * P.real A := by
    have hmono : ∫ ω, Ypos ω ∂P ≤ ∫ ω, ((1 / 2000 : ℝ) * s + (t / 2) * (Y ω) ^ 2 +
        (1 / (2 * t)) * A.indicator (fun _ => (1 : ℝ)) ω) ∂P :=
      integral_mono hYpos_int
        (((integrable_const ((1 / 2000 : ℝ) * s)).add (hYint2.const_mul (t / 2))).add
          (hind_int.const_mul (1 / (2 * t)))) h_pt2
    have hf1 : Integrable (fun ω => (1 / 2000 : ℝ) * s + (t / 2) * (Y ω) ^ 2) P :=
      (integrable_const _).add (hYint2.const_mul _)
    have hsplit : ∫ ω, ((1 / 2000 : ℝ) * s + (t / 2) * (Y ω) ^ 2 +
        (1 / (2 * t)) * A.indicator (fun _ => (1 : ℝ)) ω) ∂P =
        (∫ _ : Ω, (1 / 2000 : ℝ) * s ∂P) + (∫ ω, (t / 2) * (Y ω) ^ 2 ∂P) +
        (∫ ω, (1 / (2 * t)) * A.indicator (fun _ => (1 : ℝ)) ω ∂P) :=
      (integral_add hf1 (hind_int.const_mul (1 / (2 * t)))).trans
        (congrArg (· + ∫ ω, (1 / (2 * t)) * A.indicator (fun _ => (1 : ℝ)) ω ∂P)
          (integral_add (integrable_const ((1 / 2000 : ℝ) * s)) (hYint2.const_mul (t / 2))))
    have hi1 : ∫ _ : Ω, (1 / 2000 : ℝ) * s ∂P = (1 / 2000 : ℝ) * s := by simp
    have hi2 : ∫ ω, (t / 2) * (Y ω) ^ 2 ∂P = (t / 2) * (2 * s ^ 2) := by
      rw [integral_const_mul, hEY2, ← hs_sq]
    have hi3 : ∫ ω, (1 / (2 * t)) * A.indicator (fun _ => (1 : ℝ)) ω ∂P = (1 / (2 * t)) * P.real A := by
      rw [integral_const_mul, integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one]
    linarith [hEYpos, hmono, hsplit, hi1, hi2, hi3]
  have ht_simp1 : (t / 2) * (2 * s ^ 2) = (1 / 50 : ℝ) * s := by
    simp only [t]
    field_simp [hs_pos.ne']
  have ht_simp2 : 1 / (2 * t) = 25 * s := by
    simp only [t]
    field_simp [hs_pos.ne']
    norm_num
  rw [ht_simp1, ht_simp2] at h_int2
  have hPA : (1 / 2000 : ℝ) < P.real A := by
    have hlin : (39 / 2000 : ℝ) * s ≤ 25 * s * P.real A := by linarith
    have hlin2 : (39 / 50000 : ℝ) * s ≤ s * P.real A := by linarith
    have hPA_le : (39 / 50000 : ℝ) ≤ P.real A := by
      nlinarith [hs_pos]
    linarith
  have hset_eq : {ω | ∑ k : Fin n, a k * (X k ω) ^ 2 >
      ∑ k : Fin n, a k + (1 / 2000 : ℝ) * Real.sqrt (∑ k : Fin n, (a k) ^ 2)} = A := by
    ext ω
    simp only [Set.mem_ofPred_eq, A, Y, Z, s, S]
    constructor
    · intro h
      have heq : ∑ k : Fin n, a k * (X k ω ^ 2 - 1) =
          (∑ k : Fin n, a k * X k ω ^ 2) - ∑ k : Fin n, a k := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one]
      linarith
    · intro h
      have heq : ∑ k : Fin n, a k * (X k ω ^ 2 - 1) =
          (∑ k : Fin n, a k * X k ω ^ 2) - ∑ k : Fin n, a k := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one]
      linarith
  rw [hset_eq]
  exact hPA
