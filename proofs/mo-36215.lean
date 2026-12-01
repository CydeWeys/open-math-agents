import OMAStatements.S_mo_36215

namespace OMA.S_mo_36215.Proof

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

-- Basic real inequalities

lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u)
    linarith
  have h2 : 0 < 1 - u := by linarith
  have h3 : Real.exp u = (Real.exp (-u))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  have h4 : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [h3]
    exact inv_anti₀ h2 h1
  have h5 : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    rw [inv_eq_one_div, div_sub_one (ne_of_gt h2), div_le_iff₀ h2]
    nlinarith
  linarith

lemma exp_le_one_add_ten_ninths {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 10) :
    Real.exp u ≤ 1 + (10 / 9) * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u)
    linarith
  have h2 : 0 < 1 - u := by linarith
  have h3 : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [← inv_inv (Real.exp u), ← Real.exp_neg]
    exact inv_anti₀ h2 h1
  have h4 : (1 - u)⁻¹ ≤ 1 + (10 / 9) * u := by
    rw [inv_eq_one_div, div_le_iff₀ h2]
    nlinarith
  linarith

lemma exp_one_third_le_two : Real.exp (1 / 3 : ℝ) ≤ 2 := by
  have := exp_sub_one_le_two_mul (u := 1 / 3) (by norm_num) (by norm_num)
  linarith

lemma sqrt_le_am_gm {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    Real.sqrt u ≤ r / 2 + u / (2 * r) := by
  have hsq : 0 ≤ (Real.sqrt u - r) ^ 2 := sq_nonneg _
  have hsqrt : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have h2 : 2 * r * Real.sqrt u ≤ r ^ 2 + u := by nlinarith
  have hdiv : r / 2 + u / (2 * r) = (r ^ 2 + u) / (2 * r) := by field_simp
  rw [hdiv, le_div_iff₀ (by linarith)]
  linarith

-- `ennExp`, `ennSqrt`, and `ennExpSqrt` on `ℝ≥0∞`

noncomputable def ennExp (c : ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (c * r.toReal))

noncomputable def ennSqrt (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = ⊤ then ⊤ else ENNReal.ofReal (Real.sqrt r.toReal)

noncomputable def ennExpSqrt (c : ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (c * Real.sqrt r.toReal))

lemma ennExp_ofReal_eq {c x : ℝ} (hx : 0 ≤ x) :
    ennExp c (ENNReal.ofReal x) = ENNReal.ofReal (Real.exp (c * x)) := by
  simp [ennExp, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]

lemma ennExp_coe_eq {c : ℝ} {x : ℝ≥0} :
    ennExp c (x : ℝ≥0∞) = ENNReal.ofReal (Real.exp (c * (x : ℝ))) := by
  simp [ennExp]

lemma ennExpSqrt_coe_eq {c : ℝ} {x : ℝ≥0} :
    ennExpSqrt c (x : ℝ≥0∞) = ENNReal.ofReal (Real.exp (c * Real.sqrt (x : ℝ))) := by
  simp [ennExpSqrt]

lemma measurable_ennExp {c : ℝ} : Measurable (ennExp c) := by
  refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
  fun_prop

lemma measurable_ennSqrt : Measurable ennSqrt := by
  refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
  fun_prop

lemma measurable_ennExpSqrt {c : ℝ} : Measurable (ennExpSqrt c) := by
  refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
  fun_prop

lemma ennExp_mono {c : ℝ} (hc : 0 ≤ c) {a b : ℝ≥0∞} (hab : a ≤ b) :
    ennExp c a ≤ ennExp c b := by
  by_cases hb : b = ⊤
  · subst hb; simp [ennExp]
  · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
    simp only [ennExp, ha, hb, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hb hab) hc))

lemma ennExp_iSup {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ≥0∞} (hf : Monotone f) :
    ennExp c (⨆ k, f k) = ⨆ k, ennExp c (f k) := by
  refine le_antisymm ?_ (iSup_le fun k => ennExp_mono hc.le (le_iSup f k))
  by_cases htop : (⨆ k, f k) = ⊤
  · rw [htop]
    simp only [ennExp, ↓reduceIte, top_le_iff]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    let bound : ℝ := max ((Real.log (max (r : ℝ) 1)) / c + 1) 0
    have hlt : ENNReal.ofReal bound < ⨆ k, f k := htop ▸ ENNReal.ofReal_lt_top
    rcases lt_iSup_iff.mp hlt with ⟨k, hk⟩
    refine le_trans ?_ (le_iSup (fun j => ennExp c (f j)) k)
    by_cases hfk : f k = ⊤
    · simp [ennExp, hfk]
    · simp only [ennExp, hfk, ↓reduceIte]
      have hbk : bound ≤ (f k).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hfk).mp hk.le
      have hlog : Real.log (max (r : ℝ) 1) < c * (f k).toReal := by
        have h1 : Real.log (max (r : ℝ) 1) / c + 1 ≤ bound := le_max_left _ _
        have h2 : Real.log (max (r : ℝ) 1) / c < (f k).toReal := by linarith
        exact mul_comm _ c ▸ (div_lt_iff₀ hc).mp h2
      have hexp : (r : ℝ) ≤ Real.exp (c * (f k).toReal) := by
        have hm := Real.exp_le_exp.mpr hlog.le
        rw [Real.exp_log (by positivity)] at hm
        exact le_trans (le_max_left _ _) hm
      exact le_trans (by simp) (ENNReal.ofReal_le_ofReal hexp)
  · by_cases hzero : (⨆ k, f k) = 0
    · rw [hzero]
      have hf0 : f 0 = 0 := le_antisymm (hzero ▸ le_iSup f 0) bot_le
      refine le_trans ?_ (le_iSup (fun j => ennExp c (f j)) 0)
      simp [ennExp, hf0]
    · simp only [ennExp, htop, ↓reduceIte]
      let S : ℝ := (⨆ k, f k).toReal
      have hS_pos : 0 < S := ENNReal.toReal_pos hzero htop
      have hsup_ne : (⨆ k, ennExp c (f k)) ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt (iSup_le (a := ENNReal.ofReal (Real.exp (c * S))) fun k => ?_)
          ENNReal.ofReal_lt_top)
        have hfk : f k ≠ ⊤ := ne_top_of_le_ne_top htop (le_iSup f k)
        simp only [ennExp, hfk, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono htop (le_iSup f k)) hc.le))
      refine (ENNReal.ofReal_le_iff_le_toReal hsup_ne).mpr ?_
      have hle : ∀ ε > 0, Real.exp (c * (S - ε)) ≤ (⨆ k, ennExp c (f k)).toReal := by
        intro ε hε
        have hlt : ENNReal.ofReal (S - ε) < ⨆ k, f k := by
          rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_lt_ofReal_iff hS_pos).mpr (by linarith)
        rcases lt_iSup_iff.mp hlt with ⟨k, hk⟩
        have hfk : f k ≠ ⊤ := ne_top_of_le_ne_top htop (le_iSup f k)
        have hSk : S - ε ≤ (f k).toReal := (ENNReal.ofReal_le_iff_le_toReal hfk).mp hk.le
        have h1 : Real.exp (c * (S - ε)) ≤ Real.exp (c * (f k).toReal) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSk hc.le)
        have h2 : ennExp c (f k) ≤ ⨆ j, ennExp c (f j) := le_iSup (fun j => ennExp c (f j)) k
        have h3 : (ennExp c (f k)).toReal ≤ (⨆ j, ennExp c (f j)).toReal :=
          ENNReal.toReal_mono hsup_ne h2
        have h4 : (ennExp c (f k)).toReal = Real.exp (c * (f k).toReal) := by
          simp only [ennExp, hfk, ↓reduceIte]
          exact ENNReal.toReal_ofReal (Real.exp_pos _).le
        linarith
      have hcont : Continuous (fun ε : ℝ => Real.exp (c * (S - ε))) := by fun_prop
      have hlim : Filter.Tendsto (fun ε : ℝ => Real.exp (c * (S - ε))) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (Real.exp (c * S))) := by
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto hlim
        (Filter.Eventually.mono (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1)) fun ε hε => hle ε hε.1)

-- 1D Poisson exponential moment lemmas

lemma hasSum_exp_real (x : ℝ) : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  have h := (Real.summable_pow_div_factorial x).hasSum
  have heq : (∑' n : ℕ, x ^ n / (n.factorial : ℝ)) = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rwa [← heq]

lemma lintegral_poisson_exp (r : ℝ≥0) (a : ℝ) :
    (∫⁻ k : ℕ, ENNReal.ofReal (Real.exp (a * (k : ℝ))) ∂poissonMeasure r) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp a - 1))) := by
  rw [lintegral_countable']
  have hterm : ∀ k : ℕ, ENNReal.ofReal (Real.exp (a * (k : ℝ))) * poissonMeasure r {k} =
      ENNReal.ofReal (Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp a) ^ k / (k.factorial : ℝ))) := by
    intro k
    rw [poissonMeasure_singleton, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hpow : Real.exp (a * (k : ℝ)) = (Real.exp a) ^ k := by
      rw [← Real.exp_nat_mul, mul_comm (k : ℝ) a]
    rw [hpow, mul_pow]
    ring
  simp_rw [hterm]
  have hsum : HasSum (fun k : ℕ => Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp a) ^ k / (k.factorial : ℝ)))
      (Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * Real.exp a)) :=
    (hasSum_exp_real ((r : ℝ) * Real.exp a)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable, hsum.tsum_eq]
  congr 1
  rw [← Real.exp_add]
  congr 1
  ring

lemma lintegral_poisson_mul_exp (r : ℝ≥0) (a : ℝ) :
    (∫⁻ k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp (a * (k : ℝ))) ∂poissonMeasure r) =
      ENNReal.ofReal ((r : ℝ) * Real.exp a * Real.exp ((r : ℝ) * (Real.exp a - 1))) := by
  rw [lintegral_countable']
  let g : ℕ → ℝ := fun k => (k : ℝ) * Real.exp (a * (k : ℝ)) *
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ))
  have hterm0 : ∀ k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp (a * (k : ℝ))) *
      poissonMeasure r {k} = ENNReal.ofReal (g k) := by
    intro k
    rw [poissonMeasure_singleton]
    have hcoe : (k : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) := by simp
    rw [hcoe, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hterm0]
  have hshift : ∀ k : ℕ, g (k + 1) = (r : ℝ) * Real.exp a *
      (Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp a) ^ k / (k.factorial : ℝ))) := by
    intro k
    dsimp only [g]
    have hpow : Real.exp (a * ((k + 1 : ℕ) : ℝ)) = Real.exp a * (Real.exp a) ^ k := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, mul_comm a (k : ℝ),
        Real.exp_nat_mul, mul_comm]
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hpow, mul_pow, pow_succ', hfac]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hsum_tail : HasSum (fun k : ℕ => g (k + 1))
      ((r : ℝ) * Real.exp a * (Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * Real.exp a))) := by
    simp_rw [hshift]
    exact ((hasSum_exp_real ((r : ℝ) * Real.exp a)).mul_left _).mul_left _
  have hsum : HasSum g ((r : ℝ) * Real.exp a * (Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * Real.exp a))) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [g] using hsum_tail
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by dsimp [g]; positivity) hsum.summable, hsum.tsum_eq]
  congr 1
  rw [← Real.exp_add]
  congr 2
  ring

-- Exponential and first moments of `offspring m` under `counts m s`

lemma m_lt_third {m : ℕ → ℝ≥0} (hm_sum : Summable (fun i => (m i : ℝ) ^ 2))
    (hm_lt : (∑' i, (m i : ℝ) ^ 2) < 1 / 10) (i : ℕ) : (m i : ℝ) < 1 / 3 := by
  have hsq : (m i : ℝ) ^ 2 ≤ ∑' j, (m j : ℝ) ^ 2 :=
    hm_sum.le_tsum i (fun j _ => sq_nonneg _)
  have h9 : (m i : ℝ) ^ 2 < (1 / 3 : ℝ) ^ 2 := by linarith
  nlinarith [(m i).coe_nonneg]

lemma offspring_eq_iSup (m : ℕ → ℝ≥0) (v : ℕ → ℕ) :
    offspring m v = ⨆ K, ∑ i ∈ range K, (m i : ℝ≥0∞) * (v i : ℝ≥0∞) := by
  unfold offspring
  exact ENNReal.tsum_eq_iSup_nat

lemma ennExp_partial_eq_prod (m : ℕ → ℝ≥0) (η : ℝ) (K : ℕ) (v : ℕ → ℕ) :
    ennExp η (∑ i ∈ range K, (m i : ℝ≥0∞) * (v i : ℝ≥0∞)) =
      ∏ i ∈ range K, ENNReal.ofReal (Real.exp (η * (m i : ℝ) * (v i : ℝ))) := by
  have hsum_coe : (∑ i ∈ range K, (m i : ℝ≥0∞) * (v i : ℝ≥0∞)) =
      ((∑ i ∈ range K, m i * (v i : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    push_cast; rfl
  rw [hsum_coe, ennExp_coe_eq]
  push_cast
  rw [Finset.mul_sum, Real.exp_sum]
  have hprod : ∀ i ∈ range K, 0 ≤ Real.exp (η * ((m i : ℝ) * (v i : ℝ))) :=
    fun _ _ => (Real.exp_pos _).le
  rw [ENNReal.ofReal_prod_of_nonneg hprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring_nf

lemma prod_poisson_exp_le {m : ℕ → ℝ≥0} (hm_sum : Summable (fun i => (m i : ℝ) ^ 2))
    (hm_lt : (∑' i, (m i : ℝ) ^ 2) < 1 / 10) (s : ℝ≥0) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (K : ℕ) :
    (∏ i ∈ range K, ENNReal.ofReal (Real.exp ((s : ℝ) * (m i : ℝ) * (Real.exp (η * (m i : ℝ)) - 1)))) ≤
      ENNReal.ofReal (Real.exp (2 * (∑' i, (m i : ℝ) ^ 2) * η * (s : ℝ))) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hterm : ∀ i ∈ range K, (s : ℝ) * (m i : ℝ) * (Real.exp (η * (m i : ℝ)) - 1) ≤
      2 * (m i : ℝ) ^ 2 * η * (s : ℝ) := by
    intro i _
    have hmi := m_lt_third hm_sum hm_lt i
    have hu0 : 0 ≤ η * (m i : ℝ) := mul_nonneg hη0 (m i).coe_nonneg
    have hu1 : η * (m i : ℝ) ≤ 1 / 2 := by nlinarith
    have hexp := exp_sub_one_le_two_mul hu0 hu1
    have hsm : 0 ≤ (s : ℝ) * (m i : ℝ) := mul_nonneg s.coe_nonneg (m i).coe_nonneg
    calc
      (s : ℝ) * (m i : ℝ) * (Real.exp (η * (m i : ℝ)) - 1)
          ≤ (s : ℝ) * (m i : ℝ) * (2 * (η * (m i : ℝ))) := mul_le_mul_of_nonneg_left hexp hsm
      _ = 2 * (m i : ℝ) ^ 2 * η * (s : ℝ) := by ring
  calc
    ∑ i ∈ range K, (s : ℝ) * (m i : ℝ) * (Real.exp (η * (m i : ℝ)) - 1)
        ≤ ∑ i ∈ range K, 2 * (m i : ℝ) ^ 2 * η * (s : ℝ) := Finset.sum_le_sum hterm
    _ = 2 * (∑ i ∈ range K, (m i : ℝ) ^ 2) * η * (s : ℝ) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 2 * (∑' i, (m i : ℝ) ^ 2) * η * (s : ℝ) := by
        have hsum_le : ∑ i ∈ range K, (m i : ℝ) ^ 2 ≤ ∑' i, (m i : ℝ) ^ 2 :=
          hm_sum.sum_le_tsum (range K) (fun _ _ => sq_nonneg _)
        have h2ηs : 0 ≤ 2 * η * (s : ℝ) := by positivity
        nlinarith

lemma lintegral_counts_ennExp {m : ℕ → ℝ≥0} (hm_sum : Summable (fun i => (m i : ℝ) ^ 2))
    (hm_lt : (∑' i, (m i : ℝ) ^ 2) < 1 / 10) (s : ℝ≥0) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (∫⁻ v, ennExp η (offspring m v) ∂counts m s) ≤
      ENNReal.ofReal (Real.exp (2 * (∑' i, (m i : ℝ) ^ 2) * η * (s : ℝ))) := by
  have hmono : ∀ v : ℕ → ℕ, Monotone (fun K => ∑ i ∈ range K, (m i : ℝ≥0∞) * (v i : ℝ≥0∞)) :=
    fun v a b hab => Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  let gX : ℕ → ℕ → ℝ≥0∞ := fun i k => ENNReal.ofReal (Real.exp (η * (m i : ℝ) * (k : ℝ)))
  let X : ℕ → (ℕ → ℕ) → ℝ≥0∞ := fun i v => gX i (v i)
  have hX_ge1 : ∀ i v, 1 ≤ X i v := fun i v =>
    ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity))
  have hX_meas : ∀ i, Measurable (X i) := fun i =>
    (measurable_of_countable (gX i)).comp (measurable_pi_apply i)
  have heq : ∀ v, ennExp η (offspring m v) = ⨆ K, ∏ i ∈ range K, X i v := by
    intro v
    rw [offspring_eq_iSup, ennExp_iSup hη0 (hmono v)]
    exact iSup_congr fun K => ennExp_partial_eq_prod m η K v
  simp_rw [heq]
  have hmono_prod : Monotone (fun K (v : ℕ → ℕ) => ∏ i ∈ range K, X i v) := by
    intro a b hab v
    exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hab) (fun i _ _ => hX_ge1 i v)
  rw [lintegral_iSup (fun K => Finset.measurable_prod _ fun i _ => hX_meas i) hmono_prod]
  refine iSup_le fun K => ?_
  have hindep : iIndepFun X (counts m s) :=
    iIndepFun_infinitePi (X := gX) (fun i => measurable_of_countable _)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (range K) X hindep hX_meas]
  have hfac : ∀ i, (∫⁻ v, X i v ∂counts m s) =
      ENNReal.ofReal (Real.exp ((s : ℝ) * (m i : ℝ) * (Real.exp (η * (m i : ℝ)) - 1))) := by
    intro i
    have hmap := Measure.infinitePi_map_eval (fun j => poissonMeasure (s * m j)) i
    have hlint : (∫⁻ v, X i v ∂counts m s) =
        ∫⁻ k : ℕ, ENNReal.ofReal (Real.exp (η * (m i : ℝ) * (k : ℝ))) ∂poissonMeasure (s * m i) := by
      rw [← hmap, lintegral_map (measurable_of_countable _) (measurable_pi_apply i)]
      rfl
    rw [hlint, lintegral_poisson_exp]
    push_cast
    rfl
  simp_rw [hfac]
  exact prod_poisson_exp_le hm_sum hm_lt s hη0.le hη1 K

lemma lintegral_counts_offspring {m : ℕ → ℝ≥0} (hm_sum : Summable (fun i => (m i : ℝ) ^ 2))
    (s : ℝ≥0) :
    (∫⁻ v, offspring m v ∂counts m s) = ENNReal.ofReal ((∑' i, (m i : ℝ) ^ 2) * (s : ℝ)) := by
  unfold offspring
  have hm_term : ∀ i : ℕ, AEMeasurable (fun v : ℕ → ℕ => (m i : ℝ≥0∞) * (v i : ℝ≥0∞)) (counts m s) :=
    fun i => (measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp
      (measurable_pi_apply i))).aemeasurable
  rw [lintegral_tsum hm_term]
  have hterm : ∀ i : ℕ, (∫⁻ v, (m i : ℝ≥0∞) * (v i : ℝ≥0∞) ∂counts m s) =
      ENNReal.ofReal ((m i : ℝ) ^ 2 * (s : ℝ)) := by
    intro i
    have hm_vi : Measurable (fun v : ℕ → ℕ => (v i : ℝ≥0∞)) :=
      (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_pi_apply i)
    rw [lintegral_const_mul _ hm_vi]
    have hmap := Measure.infinitePi_map_eval (fun j => poissonMeasure (s * m j)) i
    have hlint : (∫⁻ v, (v i : ℝ≥0∞) ∂counts m s) =
        ∫⁻ k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp (0 * (k : ℝ))) ∂poissonMeasure (s * m i) := by
      unfold counts
      rw [← hmap, lintegral_map (measurable_of_countable _) (measurable_pi_apply i)]
      simp
    rw [hlint, lintegral_poisson_mul_exp]
    simp only [Real.exp_zero, sub_self, mul_zero, mul_one, NNReal.coe_mul]
    have hcoe : (m i : ℝ≥0∞) = ENNReal.ofReal (m i : ℝ) := by simp
    rw [hcoe, ← ENNReal.ofReal_mul (m i).coe_nonneg]
    congr 1
    ring
  simp_rw [hterm]
  have hsum : HasSum (fun i => (m i : ℝ) ^ 2 * (s : ℝ)) ((∑' i, (m i : ℝ) ^ 2) * (s : ℝ)) :=
    hm_sum.hasSum.mul_right _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hsum.summable, hsum.tsum_eq]

lemma lintegral_counts_offspring_mul_ennExp {m : ℕ → ℝ≥0}
    (hm_sum : Summable (fun i => (m i : ℝ) ^ 2)) (hm_lt : (∑' i, (m i : ℝ) ^ 2) < 1 / 10)
    (s : ℝ≥0) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (∫⁻ v, offspring m v * ennExp η (offspring m v) ∂counts m s) ≤
      ENNReal.ofReal (2 * (∑' i, (m i : ℝ) ^ 2) * (s : ℝ) *
        Real.exp (2 * (∑' i, (m i : ℝ) ^ 2) * η * (s : ℝ))) := by
  have heq1 : (fun v => offspring m v * ennExp η (offspring m v)) =
      fun v => ∑' i, (m i : ℝ≥0∞) * ((v i : ℝ≥0∞) * ennExp η (offspring m v)) := by
    ext v
    change (∑' i, (m i : ℝ≥0∞) * (v i : ℝ≥0∞)) * ennExp η (offspring m v) = _
    rw [← ENNReal.tsum_mul_right]
    simp_rw [mul_assoc]
  rw [heq1, lintegral_tsum (fun i => by
    exact (measurable_const.mul (((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_pi_apply i)).mul
      (measurable_ennExp.comp (Measurable.tsum fun j =>
        measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_pi_apply j)))))).aemeasurable)]
  let gX : ℕ → ℕ → ℝ≥0∞ := fun j k => ENNReal.ofReal (Real.exp (η * (m j : ℝ) * (k : ℝ)))
  let X : ℕ → (ℕ → ℕ) → ℝ≥0∞ := fun j v => gX j (v j)
  have hX_ge1 : ∀ j v, 1 ≤ X j v := fun j v =>
    ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity))
  have hX_meas : ∀ j, Measurable (X j) := fun j =>
    (measurable_of_countable (gX j)).comp (measurable_pi_apply j)
  have hmono : ∀ v : ℕ → ℕ, Monotone (fun K => ∑ j ∈ range K, (m j : ℝ≥0∞) * (v j : ℝ≥0∞)) :=
    fun v a b hab => Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hterm : ∀ i : ℕ, (∫⁻ v, (m i : ℝ≥0∞) * ((v i : ℝ≥0∞) * ennExp η (offspring m v)) ∂counts m s) ≤
      ENNReal.ofReal (2 * (m i : ℝ) ^ 2 * (s : ℝ) *
        Real.exp (2 * (∑' j, (m j : ℝ) ^ 2) * η * (s : ℝ))) := by
    intro i
    rw [lintegral_const_mul _ (by
      exact ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_pi_apply i)).mul
        (measurable_ennExp.comp (Measurable.tsum fun j =>
          measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_pi_apply j)))))]
    have hsup_eq : ∀ v, ennExp η (offspring m v) =
        ⨆ K, ∏ j ∈ range (K + i + 1), X j v := by
      intro v
      rw [offspring_eq_iSup, ennExp_iSup hη0 (hmono v)]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun K => ?_
        rw [ennExp_partial_eq_prod]
        refine le_trans ?_ (le_iSup (fun K' => ∏ j ∈ range (K' + i + 1), X j v) K)
        exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono (by omega))
          (fun j _ _ => hX_ge1 j v)
      · refine iSup_le fun K => ?_
        exact le_trans (ennExp_partial_eq_prod m η (K + i + 1) v).ge
          (le_iSup (fun K' => ennExp η (∑ j ∈ range K', (m j : ℝ≥0∞) * (v j : ℝ≥0∞))) (K + i + 1))
    have hsup_mul : ∀ v, (v i : ℝ≥0∞) * ennExp η (offspring m v) =
        ⨆ K, (v i : ℝ≥0∞) * ∏ j ∈ range (K + i + 1), X j v := by
      intro v; rw [hsup_eq v, ENNReal.mul_iSup]
    simp_rw [hsup_mul]
    have hmono_k : Monotone (fun K (v : ℕ → ℕ) => (v i : ℝ≥0∞) * ∏ j ∈ range (K + i + 1), X j v) := by
      intro a b hab v
      refine mul_le_mul' le_rfl (Finset.prod_le_prod_of_subset_of_one_le'
        (Finset.range_mono (by omega)) (fun j _ _ => hX_ge1 j v))
    have hK_meas : ∀ K, Measurable (fun v : ℕ → ℕ => (v i : ℝ≥0∞) * ∏ j ∈ range (K + i + 1), X j v) :=
      fun K => ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_pi_apply i)).mul
        (Finset.measurable_prod _ fun j _ => hX_meas j)
    rw [lintegral_iSup hK_meas hmono_k]
    refine le_trans (mul_le_mul' le_rfl (iSup_le (a := ENNReal.ofReal (2 * (s : ℝ) * (m i : ℝ) *
        Real.exp (2 * (∑' j, (m j : ℝ) ^ 2) * η * (s : ℝ)))) fun K => ?_)) ?_
    · let gY : ℕ → ℕ → ℝ≥0∞ := fun j k =>
        if j = i then (k : ℝ≥0∞) * gX i k else gX j k
      let Y : ℕ → (ℕ → ℕ) → ℝ≥0∞ := fun j v => gY j (v j)
      have hprod_eq : ∀ v, (v i : ℝ≥0∞) * ∏ j ∈ range (K + i + 1), X j v =
          ∏ j ∈ range (K + i + 1), Y j v := by
        intro v
        have hi_mem : i ∈ range (K + i + 1) := mem_range.mpr (by omega)
        rw [← Finset.mul_prod_erase (range (K + i + 1)) (fun j => X j v) hi_mem]
        rw [← Finset.mul_prod_erase (range (K + i + 1)) (fun j => Y j v) hi_mem]
        have hY_i : Y i v = (v i : ℝ≥0∞) * X i v := by simp [Y, gY, X]
        rw [hY_i, ← mul_assoc]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [Y, gY, hji, X]
      simp_rw [hprod_eq]
      have hY_meas : ∀ j, Measurable (Y j) := fun j =>
        (measurable_of_countable (gY j)).comp (measurable_pi_apply j)
      have hY_indep : iIndepFun Y (counts m s) :=
        iIndepFun_infinitePi (X := gY) (fun j => measurable_of_countable _)
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun (range (K + i + 1)) Y hY_indep hY_meas]
      have hY_int : ∀ j, (∫⁻ v, Y j v ∂counts m s) =
          (if j = i then ENNReal.ofReal ((s : ℝ) * (m i : ℝ) * Real.exp (η * (m i : ℝ))) else 1) *
            ENNReal.ofReal (Real.exp ((s : ℝ) * (m j : ℝ) * (Real.exp (η * (m j : ℝ)) - 1))) := by
        intro j
        have hmap := Measure.infinitePi_map_eval (fun k => poissonMeasure (s * m k)) j
        have heval : (∫⁻ v, Y j v ∂counts m s) =
            ∫⁻ k : ℕ, gY j k ∂Measure.map (fun x => x j) (Measure.infinitePi fun k => poissonMeasure (s * m k)) := by
          unfold counts
          rw [lintegral_map (measurable_of_countable (gY j)) (measurable_pi_apply j)]
        rw [heval, hmap]
        by_cases hj : j = i
        · subst hj
          have hlint : (∫⁻ k : ℕ, gY j k ∂poissonMeasure (s * m j)) =
              ∫⁻ k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp (η * (m j : ℝ) * (k : ℝ)))
                ∂poissonMeasure (s * m j) := by
            simp [gY, gX]
          rw [hlint, lintegral_poisson_mul_exp, if_pos rfl]
          rw [← ENNReal.ofReal_mul (by positivity)]
          push_cast; ring_nf
        · have hlint : (∫⁻ k : ℕ, gY j k ∂poissonMeasure (s * m j)) =
              ∫⁻ k : ℕ, ENNReal.ofReal (Real.exp (η * (m j : ℝ) * (k : ℝ)))
                ∂poissonMeasure (s * m j) := by
            simp [gY, gX, hj]
          rw [hlint, lintegral_poisson_exp, if_neg hj, one_mul]
          push_cast; rfl
      simp_rw [hY_int]
      rw [Finset.prod_mul_distrib]
      have hi_mem : i ∈ range (K + i + 1) := mem_range.mpr (by omega)
      have hpref : (∏ j ∈ range (K + i + 1),
          if j = i then ENNReal.ofReal ((s : ℝ) * (m i : ℝ) * Real.exp (η * (m i : ℝ))) else 1) =
          ENNReal.ofReal ((s : ℝ) * (m i : ℝ) * Real.exp (η * (m i : ℝ))) := by
        rw [Finset.prod_eq_single i]
        · simp
        · intro b _ hbi; simp [hbi]
        · intro hnot; exact absurd hi_mem hnot
      rw [hpref]
      have hpref_le : ENNReal.ofReal ((s : ℝ) * (m i : ℝ) * Real.exp (η * (m i : ℝ))) ≤
          ENNReal.ofReal (2 * (s : ℝ) * (m i : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hmi := m_lt_third hm_sum hm_lt i
        have hexp2 : Real.exp (η * (m i : ℝ)) ≤ 2 :=
          le_trans (Real.exp_le_exp.mpr (by nlinarith [(m i).coe_nonneg])) exp_one_third_le_two
        have hsm : 0 ≤ (s : ℝ) * (m i : ℝ) := mul_nonneg s.coe_nonneg (m i).coe_nonneg
        nlinarith
      calc
        ENNReal.ofReal ((s : ℝ) * (m i : ℝ) * Real.exp (η * (m i : ℝ))) *
            ∏ j ∈ range (K + i + 1), ENNReal.ofReal (Real.exp ((s : ℝ) * (m j : ℝ) *
              (Real.exp (η * (m j : ℝ)) - 1)))
            ≤ ENNReal.ofReal (2 * (s : ℝ) * (m i : ℝ)) *
                ENNReal.ofReal (Real.exp (2 * (∑' j, (m j : ℝ) ^ 2) * η * (s : ℝ))) :=
              mul_le_mul' hpref_le (prod_poisson_exp_le hm_sum hm_lt s hη0.le hη1 (K + i + 1))
        _ = ENNReal.ofReal (2 * (s : ℝ) * (m i : ℝ) *
              Real.exp (2 * (∑' j, (m j : ℝ) ^ 2) * η * (s : ℝ))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
    · have hcoe : (m i : ℝ≥0∞) = ENNReal.ofReal (m i : ℝ) := by simp
      rw [hcoe, ← ENNReal.ofReal_mul (m i).coe_nonneg]
      refine ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  calc
    ∑' i, (∫⁻ v, (m i : ℝ≥0∞) * ((v i : ℝ≥0∞) * ennExp η (offspring m v)) ∂counts m s)
        ≤ ∑' i, ENNReal.ofReal (2 * (m i : ℝ) ^ 2 * (s : ℝ) *
            Real.exp (2 * (∑' j, (m j : ℝ) ^ 2) * η * (s : ℝ))) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (2 * (∑' i, (m i : ℝ) ^ 2) * (s : ℝ) *
            Real.exp (2 * (∑' j, (m j : ℝ) ^ 2) * η * (s : ℝ))) := by
        have hsum : HasSum (fun i => 2 * (m i : ℝ) ^ 2 * (s : ℝ) *
              Real.exp (2 * (∑' j, (m j : ℝ) ^ 2) * η * (s : ℝ)))
            (2 * (∑' i, (m i : ℝ) ^ 2) * (s : ℝ) *
              Real.exp (2 * (∑' j, (m j : ℝ) ^ 2) * η * (s : ℝ))) := by
          have := ((hm_sum.hasSum.mul_left 2).mul_right (s : ℝ)).mul_right
            (Real.exp (2 * (∑' j, (m j : ℝ) ^ 2) * η * (s : ℝ)))
          refine this.congr_fun fun i => ?_
          ring
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hsum.summable, hsum.tsum_eq]

-- One-step square-root exponential moment bound

lemma lintegral_counts_ennExpSqrt {m : ℕ → ℝ≥0} (hm0 : 0 < m 0)
    (hm_sum : Summable (fun i => (m i : ℝ) ^ 2)) (hm_lt : (∑' i, (m i : ℝ) ^ 2) < 1 / 10)
    (s : ℝ≥0) :
    (∫⁻ v, ennExpSqrt (1 / 10) (offspring m v) ∂counts m s) ≤
      ENNReal.ofReal (Real.exp ((6 / 100 : ℝ) * Real.sqrt (s : ℝ))) := by
  let α : ℝ := ∑' i, (m i : ℝ) ^ 2
  have hα0 : 0 ≤ α := tsum_nonneg fun i => sq_nonneg _
  by_cases hs_ge : 1 / 20 ≤ Real.sqrt (s : ℝ)
  · have hs_pos : 0 < Real.sqrt (s : ℝ) := lt_of_lt_of_le (by norm_num) hs_ge
    let η : ℝ := (1 / 10 : ℝ) / (2 * Real.sqrt (s : ℝ))
    have hη0 : 0 < η := div_pos (by norm_num) (by linarith)
    have hη1 : η ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hpw : ∀ r : ℝ≥0∞, ennExpSqrt (1 / 10) r ≤
        ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * Real.sqrt (s : ℝ))) * ennExp η r := by
      intro r
      by_cases hr : r = ⊤
      · subst hr
        simp only [ennExpSqrt, ennExp, ↓reduceIte]
        rw [ENNReal.mul_top]
        simp [Real.exp_pos]
      · simp only [ennExpSqrt, ennExp, hr, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have ham := sqrt_le_am_gm (u := r.toReal) ENNReal.toReal_nonneg hs_pos
        calc
          (1 / 10 : ℝ) * Real.sqrt r.toReal
              ≤ (1 / 10 : ℝ) * (Real.sqrt (s : ℝ) / 2 + r.toReal / (2 * Real.sqrt (s : ℝ))) :=
                mul_le_mul_of_nonneg_left ham (by norm_num)
          _ = (1 / 20 : ℝ) * Real.sqrt (s : ℝ) + η * r.toReal := by simp [η]; ring
    calc
      (∫⁻ v, ennExpSqrt (1 / 10) (offspring m v) ∂counts m s)
          ≤ ∫⁻ v, ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * Real.sqrt (s : ℝ))) *
              ennExp η (offspring m v) ∂counts m s := lintegral_mono fun v => hpw _
      _ = ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * Real.sqrt (s : ℝ))) *
            ∫⁻ v, ennExp η (offspring m v) ∂counts m s := by
            have hm : Measurable (fun v => ennExp η (offspring m v)) :=
              measurable_ennExp.comp (Measurable.tsum fun i =>
                measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_pi_apply i)))
            exact lintegral_const_mul _ hm
      _ ≤ ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * Real.sqrt (s : ℝ))) *
            ENNReal.ofReal (Real.exp (2 * α * η * (s : ℝ))) :=
            mul_le_mul' le_rfl (lintegral_counts_ennExp hm_sum hm_lt s hη0 hη1)
      _ = ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * Real.sqrt (s : ℝ) + 2 * α * η * (s : ℝ))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      _ ≤ ENNReal.ofReal (Real.exp ((6 / 100 : ℝ) * Real.sqrt (s : ℝ))) := by
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have hs_sq : (s : ℝ) = Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) :=
              (Real.mul_self_sqrt s.coe_nonneg).symm
            have h2aηs : 2 * α * η * (s : ℝ) = (α / 10) * Real.sqrt (s : ℝ) := by
              simp only [η]
              conv_lhs => rhs; rw [hs_sq]
              have hne : Real.sqrt (s : ℝ) ≠ 0 := ne_of_gt hs_pos
              field_simp
            rw [h2aηs]
            nlinarith [hm_lt]
  · have hs_lt : Real.sqrt (s : ℝ) < 1 / 20 := lt_of_not_ge hs_ge
    by_cases hs0 : s = 0
    · subst hs0
      have hzero : (∫⁻ v, offspring m v ∂counts m 0) = 0 := by
        rw [lintegral_counts_offspring hm_sum 0]
        simp
      have hae : ∀ᵐ v ∂counts m 0, offspring m v = 0 := by
        refine (lintegral_eq_zero_iff (Measurable.tsum fun i =>
          measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp
            (measurable_pi_apply i)))).mp hzero
      have hae2 : ∀ᵐ v ∂counts m 0, ennExpSqrt (1 / 10) (offspring m v) = 1 :=
        hae.mono fun v hv => by simp [hv, ennExpSqrt]
      have hprob0 : IsProbabilityMeasure (counts m 0) := by unfold counts; infer_instance
      have huniv0 : (counts m 0) Set.univ = 1 := @measure_univ _ _ (counts m 0) hprob0
      have hcongr : (∫⁻ v, ennExpSqrt (1 / 10) (offspring m v) ∂counts m 0) = 1 := by
        rw [lintegral_congr_ae hae2, lintegral_const, huniv0, one_mul]
      rw [hcongr]
      simp
    · have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs0)
      have hsqrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
      have hm0_sq : (0 : ℝ) < (m 0 : ℝ) ^ 2 := sq_pos_of_pos (NNReal.coe_pos.mpr hm0)
      have hα_pos : 0 < α := lt_of_lt_of_le hm0_sq (hm_sum.le_tsum 0 fun _ _ => sq_nonneg _)
      have hr0_pos : 0 < Real.sqrt (α * (s : ℝ)) := Real.sqrt_pos.mpr (mul_pos hα_pos hs_pos)
      have hpw1 : ∀ r : ℝ≥0∞, ennExpSqrt (1 / 10) r ≤
          1 + ENNReal.ofReal (1 / 9 : ℝ) * ennSqrt r + r * ennExp (1 / 10) r := by
        intro r
        by_cases hr : r = ⊤
        · subst hr
          simp [ennExpSqrt, ennExp]
        · by_cases hr1 : r.toReal ≤ 1
          · simp only [ennExpSqrt, ennSqrt, hr, ↓reduceIte]
            have h0 : 0 ≤ (1 / 10 : ℝ) * Real.sqrt r.toReal := by positivity
            have h1 : (1 / 10 : ℝ) * Real.sqrt r.toReal ≤ 1 / 10 := by
              have : Real.sqrt r.toReal ≤ 1 := by
                calc Real.sqrt r.toReal ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hr1
                  _ = 1 := Real.sqrt_one
              linarith
            have hexp := exp_le_one_add_ten_ninths h0 h1
            have hle1 : ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * Real.sqrt r.toReal)) ≤
                1 + ENNReal.ofReal (1 / 9 : ℝ) * ENNReal.ofReal (Real.sqrt r.toReal) := by
              rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
                ← ENNReal.ofReal_add zero_le_one (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              linarith
            exact le_trans hle1 le_self_add
          · have hr1_gt : 1 < r.toReal := lt_of_not_ge hr1
            simp only [ennExpSqrt, ennExp, hr, ↓reduceIte]
            have hsq_le : Real.sqrt r.toReal ≤ r.toReal := by
              have hsq : Real.sqrt r.toReal ^ 2 = r.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
              nlinarith [Real.sqrt_nonneg r.toReal]
            have h_er : Real.exp ((1 / 10 : ℝ) * Real.sqrt r.toReal) ≤
                r.toReal * Real.exp ((1 / 10 : ℝ) * r.toReal) := by
              have hle_exp : Real.exp ((1 / 10 : ℝ) * Real.sqrt r.toReal) ≤
                  Real.exp ((1 / 10 : ℝ) * r.toReal) :=
                Real.exp_le_exp.mpr (by linarith)
              calc Real.exp ((1 / 10 : ℝ) * Real.sqrt r.toReal)
                  ≤ 1 * Real.exp ((1 / 10 : ℝ) * r.toReal) := by linarith
                _ ≤ r.toReal * Real.exp ((1 / 10 : ℝ) * r.toReal) :=
                    mul_le_mul_of_nonneg_right hr1_gt.le (Real.exp_pos _).le
            have h_enn : ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * Real.sqrt r.toReal)) ≤
                r * ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * r.toReal)) := by
              conv_rhs => arg 1; rw [← ENNReal.ofReal_toReal hr]
              rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
              exact ENNReal.ofReal_le_ofReal h_er
            exact le_trans h_enn le_add_self
      have hpw_sqrt : ∀ r : ℝ≥0∞, ennSqrt r ≤
          ENNReal.ofReal (Real.sqrt (α * (s : ℝ)) / 2) +
            ENNReal.ofReal (1 / (2 * Real.sqrt (α * (s : ℝ)))) * r := by
        intro r
        by_cases hr : r = ⊤
        · subst hr
          simp only [ennSqrt, ↓reduceIte]
          rw [ENNReal.mul_top]
          · simp
          · exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
        · simp only [ennSqrt, hr, ↓reduceIte]
          conv_rhs =>
            rw [← ENNReal.ofReal_toReal hr, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := sqrt_le_am_gm (u := r.toReal) ENNReal.toReal_nonneg hr0_pos
          linarith [show 1 / (2 * Real.sqrt (α * (s : ℝ))) * r.toReal =
            r.toReal / (2 * Real.sqrt (α * (s : ℝ))) by ring]
      have h_off_meas : Measurable (fun v : ℕ → ℕ => offspring m v) :=
        Measurable.tsum fun i =>
          measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_pi_apply i))
      have hprob_c : IsProbabilityMeasure (counts m s) := by unfold counts; infer_instance
      have huniv_c : (counts m s) Set.univ = 1 := @measure_univ _ _ (counts m s) hprob_c
      have hint_sqrt : (∫⁻ v, ennSqrt (offspring m v) ∂counts m s) ≤
          ENNReal.ofReal (Real.sqrt (α * (s : ℝ))) := by
        calc
          (∫⁻ v, ennSqrt (offspring m v) ∂counts m s)
              ≤ ∫⁻ v, ENNReal.ofReal (Real.sqrt (α * (s : ℝ)) / 2) +
                  ENNReal.ofReal (1 / (2 * Real.sqrt (α * (s : ℝ)))) * offspring m v ∂counts m s :=
                  lintegral_mono fun v => hpw_sqrt _
          _ = ENNReal.ofReal (Real.sqrt (α * (s : ℝ)) / 2) +
                ENNReal.ofReal (1 / (2 * Real.sqrt (α * (s : ℝ)))) *
                  ∫⁻ v, offspring m v ∂counts m s := by
                  rw [lintegral_add_left measurable_const,
                    lintegral_const_mul _ h_off_meas, lintegral_const, huniv_c, mul_one]
          _ = ENNReal.ofReal (Real.sqrt (α * (s : ℝ)) / 2) +
                ENNReal.ofReal (1 / (2 * Real.sqrt (α * (s : ℝ)))) *
                  ENNReal.ofReal (α * (s : ℝ)) := by
                  rw [lintegral_counts_offspring hm_sum s]
          _ = ENNReal.ofReal (Real.sqrt (α * (s : ℝ))) := by
                  rw [← ENNReal.ofReal_mul (by positivity),
                    ← ENNReal.ofReal_add (by positivity) (by positivity)]
                  congr 1
                  have hdiv : 1 / (2 * Real.sqrt (α * (s : ℝ))) * (α * (s : ℝ)) =
                      Real.sqrt (α * (s : ℝ)) / 2 := by
                    have hne : Real.sqrt (α * (s : ℝ)) ≠ 0 := ne_of_gt hr0_pos
                    rw [one_div, inv_mul_eq_div, div_eq_div_iff (by positivity) (by norm_num)]
                    linarith [Real.mul_self_sqrt (mul_nonneg hα0 s.coe_nonneg)]
                  linarith
      have hint_main : (∫⁻ v, ennExpSqrt (1 / 10) (offspring m v) ∂counts m s) ≤
          1 + ENNReal.ofReal (1 / 9 : ℝ) * ENNReal.ofReal (Real.sqrt (α * (s : ℝ))) +
            ENNReal.ofReal (2 * α * (s : ℝ) * Real.exp (2 * α * (1 / 10 : ℝ) * (s : ℝ))) := by
        have hm_sq : Measurable (fun v => ennSqrt (offspring m v)) :=
          measurable_ennSqrt.comp h_off_meas
        calc
          (∫⁻ v, ennExpSqrt (1 / 10) (offspring m v) ∂counts m s)
              ≤ ∫⁻ v, 1 + ENNReal.ofReal (1 / 9 : ℝ) * ennSqrt (offspring m v) +
                  offspring m v * ennExp (1 / 10) (offspring m v) ∂counts m s :=
                  lintegral_mono fun v => hpw1 _
          _ = (∫⁻ v, (1 : ℝ≥0∞) + ENNReal.ofReal (1 / 9 : ℝ) * ennSqrt (offspring m v) ∂counts m s) +
                ∫⁻ v, offspring m v * ennExp (1 / 10) (offspring m v) ∂counts m s :=
                  lintegral_add_left (measurable_const.add (measurable_const.mul hm_sq)) _
          _ = 1 + ENNReal.ofReal (1 / 9 : ℝ) * (∫⁻ v, ennSqrt (offspring m v) ∂counts m s) +
                ∫⁻ v, offspring m v * ennExp (1 / 10) (offspring m v) ∂counts m s := by
                  rw [lintegral_add_left measurable_const, lintegral_const_mul _ hm_sq,
                    lintegral_const, huniv_c, one_mul]
          _ ≤ 1 + ENNReal.ofReal (1 / 9 : ℝ) * ENNReal.ofReal (Real.sqrt (α * (s : ℝ))) +
                ENNReal.ofReal (2 * α * (s : ℝ) * Real.exp (2 * α * (1 / 10 : ℝ) * (s : ℝ))) :=
                  add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hint_sqrt))
                    (lintegral_counts_offspring_mul_ennExp hm_sum hm_lt s (by norm_num) (by norm_num))
      refine le_trans hint_main ?_
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hα_lt9 : α ≤ 1 / 9 := by linarith [hm_lt]
      have hsq_α : Real.sqrt (α * (s : ℝ)) ≤ (1 / 3 : ℝ) * Real.sqrt (s : ℝ) := by
        rw [Real.sqrt_mul hα0]
        have : Real.sqrt α ≤ 1 / 3 := by
          calc Real.sqrt α ≤ Real.sqrt (1 / 9) := Real.sqrt_le_sqrt hα_lt9
            _ = 1 / 3 := by norm_num
        exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      have hs_sq : (s : ℝ) = Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) :=
        (Real.mul_self_sqrt s.coe_nonneg).symm
      have hs_le_lin : (s : ℝ) ≤ (1 / 20 : ℝ) * Real.sqrt (s : ℝ) := by
        nlinarith [hs_lt, hs_sq, Real.sqrt_nonneg (s : ℝ)]
      have hexp2 : Real.exp (2 * α * (1 / 10 : ℝ) * (s : ℝ)) ≤ 2 := by
        have hs_b : (s : ℝ) ≤ 1 / 400 := by nlinarith [hs_lt, hs_sq, Real.sqrt_nonneg (s : ℝ)]
        have harg : 2 * α * (1 / 10 : ℝ) * (s : ℝ) ≤ 1 / 3 := by nlinarith [hm_lt]
        exact le_trans (Real.exp_le_exp.mpr harg) exp_one_third_le_two
      have hterm3 : 2 * α * (s : ℝ) * Real.exp (2 * α * (1 / 10 : ℝ) * (s : ℝ)) ≤
          (1 / 50 : ℝ) * Real.sqrt (s : ℝ) := by
        have h1 : 2 * α * (s : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt (s : ℝ) := by nlinarith [hm_lt]
        calc 2 * α * (s : ℝ) * Real.exp (2 * α * (1 / 10 : ℝ) * (s : ℝ))
            ≤ ((1 / 100 : ℝ) * Real.sqrt (s : ℝ)) * 2 :=
                mul_le_mul h1 hexp2 (Real.exp_pos _).le (by positivity)
          _ = (1 / 50 : ℝ) * Real.sqrt (s : ℝ) := by ring
      have h1add : 1 + (6 / 100 : ℝ) * Real.sqrt (s : ℝ) ≤ Real.exp ((6 / 100 : ℝ) * Real.sqrt (s : ℝ)) :=
        Real.add_one_le_exp _ |>.trans_eq' (add_comm _ _)
      linarith

noncomputable def pathWeight (N : ℕ) (z : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((4 / 100 : ℝ) * (∑ k ∈ range N, Real.sqrt (z k : ℝ)) +
    (1 / 10 : ℝ) * Real.sqrt (z N : ℝ)))

lemma solution_aux :
    ∀ (m : ℕ → ℝ≥0), (∀ i, 0 < m i) →
    Summable (fun i => (m i : ℝ) ^ 2) → (∑' i, (m i : ℝ) ^ 2) < 1 / 10 →
    ∀ (x : ℝ≥0), 0 < x →
    ∀ (P : Measure (ℕ → ℝ≥0)) [IsProbabilityMeasure P],
    (∀ᵐ z ∂P, z 0 = x) →
    (∀ n (F : (Fin (n + 1) → ℝ≥0) → ℝ≥0∞ → ℝ≥0∞),
      Measurable (Function.uncurry F) →
      (∫⁻ z, F (fun j => z j.val) (z (n + 1)) ∂P) =
        ∫⁻ z, (∫⁻ v, F (fun j => z j.val) (offspring m v) ∂counts m (z n)) ∂P) →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      P {z | ENNReal.ofReal t < ∑' n, ENNReal.ofReal (Real.sqrt (z n : ℝ))} ≤
        ENNReal.ofReal (C * Real.exp (-(c * t))) := by
  intro m hm_pos hm_sum hm_lt x hx P hP hz0 hcond
  have hweight : ∀ N : ℕ, (∫⁻ z, pathWeight N z ∂P) ≤
      ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * Real.sqrt (x : ℝ))) := by
    intro N
    induction N with
    | zero =>
      have hae : ∀ᵐ z ∂P, pathWeight 0 z =
          ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * Real.sqrt (x : ℝ))) :=
        hz0.mono fun z hz => by simp [pathWeight, hz]
      rw [lintegral_congr_ae hae]
      simp
    | succ N ih =>
      let F : (Fin (N + 1) → ℝ≥0) → ℝ≥0∞ → ℝ≥0∞ := fun hist next =>
        ENNReal.ofReal (Real.exp ((4 / 100 : ℝ) * ∑ j : Fin (N + 1), Real.sqrt (hist j : ℝ))) *
          ennExpSqrt (1 / 10) next
      have hF_meas : Measurable (Function.uncurry F) := by
        refine Measurable.mul ?_ (measurable_ennExpSqrt.comp measurable_snd)
        refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)))
        exact Real.continuous_sqrt.measurable.comp (measurable_coe_nnreal_real.comp
          ((measurable_pi_apply j).comp measurable_fst))
      have hF_lhs : ∀ z : ℕ → ℝ≥0, F (fun j => z j.val) (z (N + 1)) = pathWeight (N + 1) z := by
        intro z
        simp only [F, ennExpSqrt_coe_eq, pathWeight]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        rw [Fin.sum_univ_eq_sum_range (fun k => Real.sqrt (z k : ℝ))]
      have hF_rhs : ∀ z : ℕ → ℝ≥0,
          (∫⁻ v, F (fun j => z j.val) (offspring m v) ∂counts m (z N)) ≤ pathWeight N z := by
        intro z
        dsimp only [F]
        have h_off_meas : Measurable (fun v : ℕ → ℕ => offspring m v) :=
          Measurable.tsum fun i =>
            measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_pi_apply i))
        have hm_e : Measurable (fun v => ennExpSqrt (1 / 10) (offspring m v)) :=
          measurable_ennExpSqrt.comp h_off_meas
        rw [lintegral_const_mul _ hm_e]
        refine le_trans (mul_le_mul' le_rfl (lintegral_counts_ennExpSqrt (hm_pos 0) hm_sum hm_lt (z N))) ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_of_eq ?_))
        rw [Fin.sum_univ_eq_sum_range (fun k => Real.sqrt (z k : ℝ)), Finset.sum_range_succ]
        ring
      have hcond_N := hcond N F hF_meas
      simp_rw [hF_lhs] at hcond_N
      rw [hcond_N]
      exact le_trans (lintegral_mono hF_rhs) ih
  have hprefix : ∀ N : ℕ,
      (∫⁻ z, ennExp (4 / 100) (∑ k ∈ range N, ENNReal.ofReal (Real.sqrt (z k : ℝ))) ∂P) ≤
        ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * Real.sqrt (x : ℝ))) := by
    intro N
    refine le_trans (lintegral_mono fun z => ?_) (hweight N)
    have hsum_ofReal : (∑ k ∈ range N, ENNReal.ofReal (Real.sqrt (z k : ℝ))) =
        ENNReal.ofReal (∑ k ∈ range N, Real.sqrt (z k : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _)]
    rw [hsum_ofReal, ennExp_ofReal_eq (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    linarith [Real.sqrt_nonneg (z N : ℝ)]
  have htotal : (∫⁻ z, ennExp (4 / 100) (∑' n, ENNReal.ofReal (Real.sqrt (z n : ℝ))) ∂P) ≤
      ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * Real.sqrt (x : ℝ))) := by
    have hmono : ∀ z : ℕ → ℝ≥0,
        Monotone (fun N => ∑ k ∈ range N, ENNReal.ofReal (Real.sqrt (z k : ℝ))) :=
      fun z a b hab => Finset.sum_le_sum_of_subset (Finset.range_mono hab)
    have heq : ∀ z : ℕ → ℝ≥0,
        ennExp (4 / 100) (∑' n, ENNReal.ofReal (Real.sqrt (z n : ℝ))) =
          ⨆ N, ennExp (4 / 100) (∑ k ∈ range N, ENNReal.ofReal (Real.sqrt (z k : ℝ))) := by
      intro z
      rw [ENNReal.tsum_eq_iSup_nat, ennExp_iSup (by norm_num) (hmono z)]
    simp_rw [heq]
    have hmeas_n : ∀ N, Measurable (fun z : ℕ → ℝ≥0 =>
        ennExp (4 / 100) (∑ k ∈ range N, ENNReal.ofReal (Real.sqrt (z k : ℝ)))) := fun N =>
      measurable_ennExp.comp (Finset.measurable_sum _ fun k _ =>
        ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
          (measurable_coe_nnreal_real.comp (measurable_pi_apply k))))
    have hmono_fn : Monotone (fun N (z : ℕ → ℝ≥0) =>
        ennExp (4 / 100) (∑ k ∈ range N, ENNReal.ofReal (Real.sqrt (z k : ℝ)))) :=
      fun a b hab z => ennExp_mono (by norm_num) (hmono z hab)
    rw [lintegral_iSup hmeas_n hmono_fn]
    exact iSup_le hprefix
  refine ⟨Real.exp ((1 / 10 : ℝ) * Real.sqrt (x : ℝ)), 4 / 100, Real.exp_pos _, by norm_num, ?_⟩
  intro t ht
  let f : (ℕ → ℝ≥0) → ℝ≥0∞ := fun z =>
    ennExp (4 / 100) (∑' n, ENNReal.ofReal (Real.sqrt (z n : ℝ)))
  have hf_meas : Measurable f :=
    measurable_ennExp.comp (Measurable.tsum fun n =>
      ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
        (measurable_coe_nnreal_real.comp (measurable_pi_apply n))))
  have hsub : {z : ℕ → ℝ≥0 | ENNReal.ofReal t < ∑' n, ENNReal.ofReal (Real.sqrt (z n : ℝ))} ⊆
      {z : ℕ → ℝ≥0 | ENNReal.ofReal (Real.exp ((4 / 100 : ℝ) * t)) ≤ f z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, f] at hz ⊢
    rw [← ennExp_ofReal_eq ht]
    exact ennExp_mono (by norm_num) hz.le
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P) hf_meas.aemeasurable
    (ENNReal.ofReal (Real.exp ((4 / 100 : ℝ) * t)))
  have hle1 : ENNReal.ofReal (Real.exp ((4 / 100 : ℝ) * t)) *
      P {z | ENNReal.ofReal t < ∑' n, ENNReal.ofReal (Real.sqrt (z n : ℝ))} ≤
      ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * Real.sqrt (x : ℝ))) :=
    le_trans (mul_le_mul' le_rfl (measure_mono hsub)) (le_trans hmarkov htotal)
  have hpos : ENNReal.ofReal (Real.exp ((4 / 100 : ℝ) * t)) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  have htop : ENNReal.ofReal (Real.exp ((4 / 100 : ℝ) * t)) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    P {z | ENNReal.ofReal t < ∑' n, ENNReal.ofReal (Real.sqrt (z n : ℝ))}
        ≤ ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * Real.sqrt (x : ℝ))) /
            ENNReal.ofReal (Real.exp ((4 / 100 : ℝ) * t)) :=
          (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop)).mpr (by rw [mul_comm]; exact hle1)
    _ = ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * Real.sqrt (x : ℝ)) *
          Real.exp (-((4 / 100 : ℝ) * t))) := by
          rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]

end OMA.S_mo_36215.Proof

theorem OMA.solution : type_of% @OMA.S_mo_36215.main :=
  OMA.S_mo_36215.Proof.solution_aux
