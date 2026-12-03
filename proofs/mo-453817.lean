import OMAStatements.S_mo_453817

open OMA.S_mo_453817

noncomputable section

namespace PUDisproof

abbrev H := lp (fun _ : ℕ => ℂ) 2

lemma separable_H : TopologicalSpace.SeparableSpace H := by
  let φ : (ℕ →₀ (ℚ × ℚ)) → H :=
    fun g => g.sum (fun n q => lp.single 2 n ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
  refine ⟨⟨Set.range φ, Set.countable_range φ, ?_⟩⟩
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hsum := lp.hasSum_single (E := fun _ : ℕ => ℂ) ENNReal.ofNat_ne_top x
  rw [HasSum, Metric.tendsto_nhds] at hsum
  obtain ⟨s, hs⟩ := (hsum (ε / 2) (half_pos hε)).exists
  have hq : ∀ n : ℕ, ∃ q : ℚ × ℚ,
      ‖x n - ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ < ε / (2 * ((s.card : ℝ) + 1)) := by
    intro n
    have hδ : 0 < ε / (2 * ((s.card : ℝ) + 1)) := by positivity
    have hδ2 : 0 < ε / (4 * ((s.card : ℝ) + 1)) := by positivity
    obtain ⟨q₁, hq₁⟩ := Rat.denseRange_cast.exists_dist_lt (x n).re hδ2
    obtain ⟨q₂, hq₂⟩ := Rat.denseRange_cast.exists_dist_lt (x n).im hδ2
    refine ⟨(q₁, q₂), ?_⟩
    have hdecomp : x n - ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) =
        (((x n).re - (q₁ : ℝ) : ℝ) : ℂ) + (((x n).im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hdecomp]
    calc ‖(((x n).re - (q₁ : ℝ) : ℝ) : ℂ) + (((x n).im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(((x n).re - (q₁ : ℝ) : ℝ) : ℂ)‖ + ‖(((x n).im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
      _ = |(x n).re - (q₁ : ℝ)| + |(x n).im - (q₂ : ℝ)| := by
          simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      _ < ε / (4 * ((s.card : ℝ) + 1)) + ε / (4 * ((s.card : ℝ) + 1)) := by
          rw [Real.dist_eq] at hq₁ hq₂
          exact add_lt_add hq₁ hq₂
      _ = ε / (2 * ((s.card : ℝ) + 1)) := by field_simp; ring
  choose q hq_dist using hq
  let g : ℕ →₀ (ℚ × ℚ) := ∑ n ∈ s, Finsupp.single n (q n)
  refine ⟨φ g, Set.mem_range_self g, ?_⟩
  have hφ_aux : ∀ t : Finset ℕ, (∑ n ∈ t, Finsupp.single n (q n)).sum
      (fun n r => lp.single (E := fun _ : ℕ => ℂ) 2 n ((r.1 : ℂ) + (r.2 : ℂ) * Complex.I)) =
      ∑ n ∈ t, lp.single 2 n ((q n).1 + (q n).2 * Complex.I) := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finsupp.sum_add_index' (by simp) (fun n r₁ r₂ => by
        apply lp.ext; funext m; change _ = ((lp.single (E := fun _ : ℕ => ℂ) 2 n _ : H) m) + _
        by_cases hm : m = n <;> simp [lp.single_apply, hm]; ring)]
      rw [ih, Finset.sum_insert ha]
      congr 1
      by_cases hqa : q a = (0, 0)
      · simp [hqa]
      · simp [Finsupp.sum_single_index]
  have hφ : φ g = ∑ n ∈ s, lp.single 2 n ((q n).1 + (q n).2 * Complex.I) := hφ_aux s
  have hdiff : dist x (φ g) = ‖x - φ g‖ := dist_eq_norm x (φ g)
  have hsplit : x - φ g = (x - ∑ n ∈ s, lp.single 2 n (x n)) +
      ∑ n ∈ s, lp.single 2 n (x n - ((q n).1 + (q n).2 * Complex.I)) := by
    rw [hφ]
    simp_rw [lp.single_sub, Finset.sum_sub_distrib]
    abel
  rw [hdiff, hsplit]
  have hs' : ‖x - ∑ n ∈ s, lp.single 2 n (x n)‖ < ε / 2 := by
    simpa [dist_eq_norm, norm_sub_rev] using hs
  have hterm : ‖∑ n ∈ s, lp.single (E := fun _ : ℕ => ℂ) 2 n (x n - ((q n).1 + (q n).2 * Complex.I))‖ ≤
      ∑ n ∈ s, ‖lp.single (E := fun _ : ℕ => ℂ) 2 n (x n - ((q n).1 + (q n).2 * Complex.I))‖ :=
    norm_sum_le _ _
  have hbound : ∑ n ∈ s, ‖lp.single (E := fun _ : ℕ => ℂ) 2 n (x n - ((q n).1 + (q n).2 * Complex.I))‖ ≤
      (s.card : ℝ) * (ε / (2 * ((s.card : ℝ) + 1))) := by
    calc ∑ n ∈ s, ‖lp.single (E := fun _ : ℕ => ℂ) 2 n (x n - ((q n).1 + (q n).2 * Complex.I))‖
        = ∑ n ∈ s, ‖x n - ((q n).1 + (q n).2 * Complex.I)‖ := by
          refine Finset.sum_congr rfl fun n _ => lp.norm_single (by norm_num) n _
      _ ≤ ∑ _n ∈ s, (ε / (2 * ((s.card : ℝ) + 1))) :=
          Finset.sum_le_sum fun n _ => le_of_lt (hq_dist n)
      _ = (s.card : ℝ) * (ε / (2 * ((s.card : ℝ) + 1))) := by simp
  have hlt : (s.card : ℝ) * (ε / (2 * ((s.card : ℝ) + 1))) < ε / 2 := by
    have hs_pos : (0 : ℝ) < (s.card : ℝ) + 1 := by positivity
    have : (s.card : ℝ) / ((s.card : ℝ) + 1) < 1 := (div_lt_one hs_pos).mpr (by linarith)
    calc (s.card : ℝ) * (ε / (2 * ((s.card : ℝ) + 1)))
        = (ε / 2) * ((s.card : ℝ) / ((s.card : ℝ) + 1)) := by field_simp
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left this (half_pos hε)
      _ = ε / 2 := mul_one _
  calc ‖(x - ∑ n ∈ s, lp.single 2 n (x n)) +
          ∑ n ∈ s, lp.single 2 n (x n - ((q n).1 + (q n).2 * Complex.I))‖
      ≤ ‖x - ∑ n ∈ s, lp.single 2 n (x n)‖ +
          ‖∑ n ∈ s, lp.single 2 n (x n - ((q n).1 + (q n).2 * Complex.I))‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hs' (le_trans hterm (le_of_lt (lt_of_le_of_lt hbound hlt)))
    _ = ε := add_halves ε

def shiftFun (x : H) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

lemma shift_memℓp (x : H) : Memℓp (shiftFun x) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hx : Summable (fun n => ‖x n‖ ^ (2 : ENNReal).toReal) :=
    (lp.memℓp x).summable (by norm_num)
  rwa [← summable_nat_add_iff 1]

def shiftOp : H →L[ℂ] H :=
  LinearIsometry.toContinuousLinearMap
    { toFun := fun x => ⟨shiftFun x, shift_memℓp x⟩
      map_add' := fun x y => by
        apply lp.ext; funext n; change shiftFun (x + y) n = shiftFun x n + shiftFun y n
        cases n <;> simp [shiftFun]
      map_smul' := fun c x => by
        apply lp.ext; funext n; change shiftFun (c • x) n = c • shiftFun x n
        cases n <;> simp [shiftFun]
      norm_map' := fun x => by
        have h1 : ‖(⟨shiftFun x, shift_memℓp x⟩ : H)‖ ^ (2 : ℝ) =
            ∑' n, ‖shiftFun x n‖ ^ (2 : ℝ) := by
          simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
            (⟨shiftFun x, shift_memℓp x⟩ : H)
        have h2 : ‖x‖ ^ (2 : ℝ) = ∑' n, ‖x n‖ ^ (2 : ℝ) := by
          simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
        have hsum : ∑' n, ‖shiftFun x n‖ ^ (2 : ℝ) = ∑' n, ‖x n‖ ^ (2 : ℝ) := by
          have hs : Summable (fun n => ‖shiftFun x n‖ ^ (2 : ℝ)) :=
            (shift_memℓp x).summable (by norm_num)
          rw [hs.tsum_eq_zero_add]
          simp [shiftFun]
        have heq : ‖(⟨shiftFun x, shift_memℓp x⟩ : H)‖ ^ (2 : ℕ) = ‖x‖ ^ (2 : ℕ) := by
          simpa [Real.rpow_two] using h1.trans (hsum.trans h2.symm)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq }

lemma shiftOp_single (n : ℕ) :
    shiftOp (lp.single 2 n (1 : ℂ)) = lp.single 2 (n + 1) (1 : ℂ) := by
  apply lp.ext; funext m
  cases m with
  | zero => simp [shiftOp, shiftFun, lp.single_apply]
  | succ k => simp [shiftOp, shiftFun, lp.single_apply, Pi.single_apply]

def reflFun (k : ℕ) (x : H) : ℕ → ℂ := fun n => if n = k then -x n else x n

lemma refl_memℓp (k : ℕ) (x : H) : Memℓp (reflFun k x) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hx : Summable (fun n => ‖x n‖ ^ (2 : ENNReal).toReal) :=
    (lp.memℓp x).summable (by norm_num)
  refine hx.congr fun n => ?_
  by_cases h : n = k <;> simp [reflFun, h]

def reflOp (k : ℕ) : H →L[ℂ] H :=
  LinearIsometry.toContinuousLinearMap
    { toFun := fun x => ⟨reflFun k x, refl_memℓp k x⟩
      map_add' := fun x y => by
        apply lp.ext; funext n; change reflFun k (x + y) n = reflFun k x n + reflFun k y n
        by_cases h : n = k
        · subst h; simp [reflFun]; ring
        · simp [reflFun, h]
      map_smul' := fun c x => by
        apply lp.ext; funext n; change reflFun k (c • x) n = c • reflFun k x n
        by_cases h : n = k <;> simp [reflFun, h]
      norm_map' := fun x => by
        have h1 : ‖(⟨reflFun k x, refl_memℓp k x⟩ : H)‖ ^ (2 : ℝ) =
            ∑' n, ‖reflFun k x n‖ ^ (2 : ℝ) := by
          simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
            (⟨reflFun k x, refl_memℓp k x⟩ : H)
        have h2 : ‖x‖ ^ (2 : ℝ) = ∑' n, ‖x n‖ ^ (2 : ℝ) := by
          simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
        have hsum : ∑' n, ‖reflFun k x n‖ ^ (2 : ℝ) = ∑' n, ‖x n‖ ^ (2 : ℝ) := by
          refine tsum_congr fun n => ?_
          by_cases h : n = k <;> simp [reflFun, h]
        have heq : ‖(⟨reflFun k x, refl_memℓp k x⟩ : H)‖ ^ (2 : ℕ) = ‖x‖ ^ (2 : ℕ) := by
          simpa [Real.rpow_two] using h1.trans (hsum.trans h2.symm)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq }

lemma reflOp_single (k m : ℕ) :
    reflOp k (lp.single 2 m (1 : ℂ)) =
      if m = k then -lp.single 2 m (1 : ℂ) else lp.single 2 m (1 : ℂ) := by
  apply lp.ext; funext n
  by_cases hmk : m = k
  · subst hmk
    by_cases hnm : n = m <;> simp [reflOp, reflFun, lp.single_apply, hnm]
  · by_cases hnm : n = m <;> by_cases hnk : n = k <;>
      simp [reflOp, reflFun, lp.single_apply, hmk, hnm, hnk]

lemma reflOp_sq (k : ℕ) : reflOp k ∘L reflOp k = 1 := by
  ext x n
  by_cases h : n = k <;> simp [reflOp, reflFun, h]

lemma reflOp_selfAdjoint (k : ℕ) : star (reflOp k) = reflOp k := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (reflOp k x) y
  have h2 := lp.hasSum_inner (𝕜 := ℂ) x (reflOp k y)
  have heq : (fun n => @inner ℂ ℂ _ ((reflOp k x) n) (y n)) =
      (fun n => @inner ℂ ℂ _ (x n) ((reflOp k y) n)) := by
    funext n
    by_cases h : n = k <;> simp [reflOp, reflFun, h]
  rw [heq] at h1
  exact h1.unique h2

def reflUnitary (k : ℕ) : unitary (H →L[ℂ] H) :=
  ⟨reflOp k, by
    constructor
    · rw [reflOp_selfAdjoint]; exact reflOp_sq k
    · rw [reflOp_selfAdjoint]; exact reflOp_sq k⟩

theorem disproof_aux : ¬ (pointNormTopology H = sotQuotientTopology H) := by
  intro heq
  let U : ℕ → unitary (H →L[ℂ] H) := reflUnitary
  let q : ℕ → PU H := fun k => Quotient.mk (unitarySetoid H) (U k)
  let q₁ : PU H := Quotient.mk (unitarySetoid H) 1
  have hsot : Filter.Tendsto U Filter.atTop (@nhds _ (sotTopology H) 1) := by
    rw [sotTopology, nhds_iInf, Filter.tendsto_iInf]
    intro x
    rw [nhds_induced, Filter.tendsto_comap_iff, Metric.tendsto_nhds]
    intro ε hε
    have hx_sum : Summable (fun k => ‖x k‖ ^ (2 : ℝ)) := by
      simpa using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    have h0 : Filter.Tendsto (fun k => ‖x k‖ ^ (2 : ℝ)) Filter.atTop (nhds 0) :=
      hx_sum.tendsto_atTop_zero
    have hnorm0 : Filter.Tendsto (fun k => ‖x k‖) Filter.atTop (nhds 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h0
      have hfn : ((fun t => Real.sqrt t) ∘ fun k => ‖x k‖ ^ (2 : ℝ)) = fun k => ‖x k‖ := by
        funext k; simp [Real.sqrt_sq (norm_nonneg _)]
      rwa [hfn, Real.sqrt_zero] at hsqrt
    rw [Metric.tendsto_nhds] at hnorm0
    obtain ⟨N, hN⟩ := (hnorm0 (ε / 2) (half_pos hε)).exists_forall_of_atTop
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    have hdiff : (U k : H →L[ℂ] H) x - ((1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x =
        lp.single 2 k (-2 * x k) := by
      apply lp.ext; funext n
      change reflFun k x n - x n = (lp.single (E := fun _ : ℕ => ℂ) 2 k (-2 * x k) : H) n
      by_cases hnk : n = k
      · subst hnk; simp [reflFun, lp.single_apply]; ring
      · simp [reflFun, lp.single_apply, hnk]
    dsimp only [Function.comp_apply]
    rw [dist_eq_norm, hdiff, lp.norm_single (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num)]
    have hxk : ‖x k‖ < ε / 2 := by simpa [dist_zero_right] using hN k hk
    calc ‖(-2 : ℂ) * x k‖ = 2 * ‖x k‖ := by simp
      _ < 2 * (ε / 2) := by linarith
      _ = ε := by ring
  have hquot : Filter.Tendsto q Filter.atTop (@nhds _ (sotQuotientTopology H) q₁) := by
    have hcont : @Continuous (unitary (H →L[ℂ] H)) (PU H) (sotTopology H) (sotQuotientTopology H)
        (Quotient.mk (unitarySetoid H)) :=
      @continuous_quotient_mk' _ (sotTopology H) (unitarySetoid H)
    exact (@Continuous.tendsto _ _ (sotTopology H) (sotQuotientTopology H) _ hcont 1).comp hsot
  rw [← heq] at hquot
  have hpn : Filter.Tendsto (fun k => adQ H (q k) shiftOp) Filter.atTop
      (nhds (adQ H q₁ shiftOp)) := by
    rw [pointNormTopology, nhds_iInf, Filter.tendsto_iInf] at hquot
    have hq' := hquot shiftOp
    rwa [nhds_induced, Filter.tendsto_comap_iff] at hq'
  rw [Metric.tendsto_nhds] at hpn
  obtain ⟨k, hk⟩ := (hpn 1 one_pos).exists
  have had1 : adQ H q₁ shiftOp = shiftOp := by
    ext x n; simp [q₁, adQ, ad]
  have hadk : adQ H (q k) shiftOp = reflOp k ∘L shiftOp ∘L reflOp k := by
    simp [q, adQ, ad, U, reflUnitary, reflOp_selfAdjoint]
  rw [had1, hadk, dist_eq_norm] at hk
  let ek : H := lp.single 2 k (1 : ℂ)
  have hek_norm : ‖ek‖ = 1 := by
    simp [ek, lp.norm_single (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num) k (1 : ℂ)]
  have heval : (reflOp k ∘L shiftOp ∘L reflOp k - shiftOp) ek = (-2 : ℂ) • lp.single 2 (k + 1) (1 : ℂ) := by
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply, ek,
      reflOp_single k k, ↓reduceIte, map_neg, shiftOp_single, reflOp_single k (k + 1),
      if_neg (by omega : k + 1 ≠ k)]
    module
  have h2 : (2 : ℝ) ≤ ‖reflOp k ∘L shiftOp ∘L reflOp k - shiftOp‖ := by
    calc (2 : ℝ) = ‖(-2 : ℂ)‖ * ‖lp.single (E := fun _ : ℕ => ℂ) 2 (k + 1) (1 : ℂ)‖ := by
          rw [lp.norm_single (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num) (k + 1) (1 : ℂ)]; norm_num
      _ = ‖(-2 : ℂ) • lp.single (E := fun _ : ℕ => ℂ) 2 (k + 1) (1 : ℂ)‖ := (norm_smul _ _).symm
      _ = ‖(reflOp k ∘L shiftOp ∘L reflOp k - shiftOp) ek‖ := by rw [heval]
      _ ≤ ‖reflOp k ∘L shiftOp ∘L reflOp k - shiftOp‖ * ‖ek‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖reflOp k ∘L shiftOp ∘L reflOp k - shiftOp‖ := by rw [hek_norm, mul_one]
  linarith

end PUDisproof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453817.main) := by
  intro h
  let : TopologicalSpace.SeparableSpace PUDisproof.H := PUDisproof.separable_H
  exact PUDisproof.disproof_aux (h PUDisproof.H).2
