import OMAStatements.S_mo_200668

namespace OMA.Mo200668

open scoped Pointwise

private lemma sum_apply_euclid {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, (f j) i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private noncomputable def stdVec (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Pi.single i 1)

private lemma stdVec_apply {n : ℕ} (i j : Fin n) :
    stdVec n i j = if j = i then 1 else 0 := by
  simp [stdVec]

private lemma eq_sum_stdVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x = ∑ i : Fin n, (x i) • stdVec n i := by
  ext j
  rw [sum_apply_euclid]
  rw [Finset.sum_eq_single j]
  · simp [stdVec_apply]
  · intro i _ hij
    simp [stdVec_apply, hij.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma coord_abs_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ := by
  have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg x))

private lemma linearEquiv_apply_coord {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (L x) i = ∑ j : Fin n, (L (stdVec n j)) i * x j := by
  conv_lhs => rw [eq_sum_stdVec x]
  rw [map_sum, sum_apply_euclid]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

private def sgn (b : Bool) : ℝ := if b then 1 else -1

private lemma sgn_abs (b : Bool) : |sgn b| = 1 := by
  cases b <;> norm_num [sgn]

private lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

private lemma sum_sgn_mul_sgn {n : ℕ} (j j' : Fin n) :
    ∑ ε : Fin n → Bool, sgn (ε j) * sgn (ε j') = if j = j' then (2 : ℝ) ^ n else 0 := by
  split_ifs with h
  · subst h
    simp [sgn_sq]
  · let flip : (Fin n → Bool) → (Fin n → Bool) := fun ε i => if i = j then !ε i else ε i
    have hinv : Function.Involutive flip := by
      intro ε
      ext i
      by_cases hi : i = j <;> simp [flip, hi]
    have hsum : ∑ ε : Fin n → Bool, sgn (flip ε j) * sgn (flip ε j') =
        ∑ ε : Fin n → Bool, sgn (ε j) * sgn (ε j') :=
      Fintype.sum_equiv hinv.toPerm _ _ (fun _ => rfl)
    have hneg : ∀ ε : Fin n → Bool,
        sgn (flip ε j) * sgn (flip ε j') = -(sgn (ε j) * sgn (ε j')) := by
      intro ε
      have hne : j' ≠ j := Ne.symm h
      have hj : sgn (flip ε j) = -sgn (ε j) := by
        cases hε : ε j <;> simp [flip, sgn, hε]
      have hj' : sgn (flip ε j') = sgn (ε j') := by
        simp [flip, hne]
      rw [hj, hj', neg_mul]
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum
    linarith

private lemma sum_rad_sq_1d {n : ℕ} (f : Fin n → ℝ) :
    ∑ ε : Fin n → Bool, (∑ j : Fin n, f j * sgn (ε j)) ^ 2 =
      (2 : ℝ) ^ n * ∑ j : Fin n, (f j) ^ 2 := by
  have h1 : ∀ ε : Fin n → Bool,
      (∑ j : Fin n, f j * sgn (ε j)) ^ 2 =
        ∑ j : Fin n, ∑ j' : Fin n, (f j * f j') * (sgn (ε j) * sgn (ε j')) := by
    intro ε
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hswap : ∑ j : Fin n, ∑ ε : Fin n → Bool, ∑ j' : Fin n,
      (f j * f j') * (sgn (ε j) * sgn (ε j')) =
      ∑ j : Fin n, ∑ j' : Fin n, (f j * f j') *
        ∑ ε : Fin n → Bool, sgn (ε j) * sgn (ε j') := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  simp_rw [sum_sgn_mul_sgn]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [sq, mul_comm]
  · intro j' _ hj'
    simp [hj'.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end OMA.Mo200668

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_200668.main := by
  intro n
  let K : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, |x i| ≤ 1}
  refine ⟨K, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    calc |a * x i + b * y i|
        ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
          (mul_le_mul_of_nonneg_left (hy i) hb)
      _ = 1 := by linarith
  · intro x hx i
    simpa [K] using hx i
  · have hcont : ∀ i : Fin n, Continuous (fun x : EuclideanSpace ℝ (Fin n) => x i) := by
      intro i
      rw [Metric.continuous_iff]
      intro x ε hε
      refine ⟨ε, hε, fun y hy => ?_⟩
      rw [Real.dist_eq]
      have hsub : y i - x i = (y - x) i := by simp
      rw [hsub]
      exact (OMA.Mo200668.coord_abs_le_norm (y - x) i).trans_lt (by simpa [dist_eq_norm] using hy)
    have hK_eq : K = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) => x i) ⁻¹' Set.Icc (-1) 1 := by
      ext x
      simp [K, abs_le]
    have hK_closed : IsClosed K := by
      rw [hK_eq]
      exact isClosed_iInter fun i => isClosed_Icc.preimage (hcont i)
    have hK_bounded : Bornology.IsBounded K := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨Real.sqrt n, fun x hx => ?_⟩
      apply Real.le_sqrt_of_sq_le
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin n, (x i) ^ 2
          ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have := sq_le_sq' (abs_le.mp (hx i)).1 (abs_le.mp (hx i)).2
            simpa using this
        _ = n := by simp
    exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bounded⟩
  · refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun x hx i => ?_
    have h1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    exact (OMA.Mo200668.coord_abs_le_norm x i).trans h1.le
  · intro S T c hc hST hTK
    by_cases hn0 : n = 0
    · subst hn0; simpa using hc
    have hn_pos : (0 : ℝ) < n := by positivity
    obtain ⟨U, hU_def⟩ : ∃ U, U = T.trans S.symm := ⟨_, rfl⟩
    obtain ⟨A, hA_def⟩ : ∃ A, A = S.trans T.symm := ⟨_, rfl⟩
    have hA_in_K : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, A y ∈ K := by
      intro y hy
      have hSy : S y ∈ T '' K := hST ⟨y, hy, rfl⟩
      rcases hSy with ⟨k, hk, hTk⟩
      have hAk : A y = k := by
        rw [hA_def]
        simp [← hTk]
      rw [hAk]
      exact hk
    have hU_norm : ∀ k ∈ K, ‖U k‖ ≤ c := by
      intro k hk
      have hTk : T k ∈ c • (S '' Metric.closedBall 0 1) := hTK ⟨k, hk, rfl⟩
      rcases hTk with ⟨w, ⟨y, hy, rfl⟩, hcw⟩
      have hUk : U k = c • y := by
        rw [hU_def]
        simp [← hcw]
      rw [hUk, norm_smul, Real.norm_of_nonneg hc]
      have hy1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      exact mul_le_of_le_one_right hc hy1
    obtain ⟨a, ha_def⟩ : ∃ a : Fin n → Fin n → ℝ,
        a = fun i j => (A (OMA.Mo200668.stdVec n j)) i := ⟨_, rfl⟩
    obtain ⟨u, hu_def⟩ : ∃ u : Fin n → Fin n → ℝ,
        u = fun i j => (U (OMA.Mo200668.stdVec n j)) i := ⟨_, rfl⟩
    have htrace : (n : ℝ) = ∑ p : Fin n × Fin n, a p.1 p.2 * u p.2 p.1 := by
      rw [Fintype.sum_prod_type]
      calc (n : ℝ) = ∑ j : Fin n, (1 : ℝ) := by simp
        _ = ∑ j : Fin n, (OMA.Mo200668.stdVec n j) j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [OMA.Mo200668.stdVec_apply]
        _ = ∑ j : Fin n, (A (U (OMA.Mo200668.stdVec n j))) j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hAU : A (U (OMA.Mo200668.stdVec n j)) = OMA.Mo200668.stdVec n j := by
              rw [hA_def, hU_def]
              simp
            rw [hAU]
        _ = ∑ j : Fin n, ∑ k : Fin n, a j k * u k j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [OMA.Mo200668.linearEquiv_apply_coord A (U (OMA.Mo200668.stdVec n j)) j]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [ha_def, hu_def]
    have hCS : (n : ℝ) ^ 2 ≤ (∑ p : Fin n × Fin n, (a p.1 p.2) ^ 2) *
        (∑ p : Fin n × Fin n, (u p.2 p.1) ^ 2) := by
      rw [htrace]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : Fin n × Fin n => a p.1 p.2) (fun p : Fin n × Fin n => u p.2 p.1)
    have hA_frob : ∑ p : Fin n × Fin n, (a p.1 p.2) ^ 2 ≤ n := by
      rw [Fintype.sum_prod_type]
      calc ∑ i : Fin n, ∑ j : Fin n, (a i j) ^ 2
          ≤ ∑ _ : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            let r : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j => a i j)
            have hr_sq : ‖r‖ ^ 2 = ∑ j : Fin n, (a i j) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq]
            rw [← hr_sq]
            by_cases hr0 : ‖r‖ = 0
            · rw [hr0]; norm_num
            · have hr_pos : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg r) (Ne.symm hr0)
              let y : EuclideanSpace ℝ (Fin n) := ‖r‖⁻¹ • r
              have hy_ball : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
                simp only [Metric.mem_closedBall, dist_zero_right, y, norm_smul, norm_inv,
                  norm_norm, inv_mul_cancel₀ hr0, le_refl]
              have hAy_le : (A y) i ≤ 1 := (abs_le.mp (hA_in_K y hy_ball i)).2
              have hAy_eq : (A y) i = ‖r‖ := by
                rw [OMA.Mo200668.linearEquiv_apply_coord A y i]
                have h1 : ∀ j : Fin n, (A (OMA.Mo200668.stdVec n j)) i * y j =
                    ‖r‖⁻¹ * (a i j) ^ 2 := fun j => by
                  have ha_ij : (A (OMA.Mo200668.stdVec n j)) i = a i j := by rw [ha_def]
                  rw [ha_ij]
                  simp [y, r, PiLp.smul_apply, smul_eq_mul]
                  ring
                simp_rw [h1, ← Finset.mul_sum, ← hr_sq, sq]
                field_simp
              have hr_le1 : ‖r‖ ≤ 1 := hAy_eq ▸ hAy_le
              nlinarith
        _ = n := by simp
    have hU_frob : ∑ p : Fin n × Fin n, (u p.2 p.1) ^ 2 ≤ c ^ 2 := by
      have h2n_pos : (0 : ℝ) < 2 ^ n := by positivity
      let v : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) :=
        fun ε => WithLp.toLp 2 (fun j => OMA.Mo200668.sgn (ε j))
      have hv_in_K : ∀ ε : Fin n → Bool, v ε ∈ K := fun ε j => by
        simpa [v] using (OMA.Mo200668.sgn_abs (ε j)).le
      have huv_le : ∑ ε : Fin n → Bool, ‖U (v ε)‖ ^ 2 ≤ (2 : ℝ) ^ n * c ^ 2 := by
        calc ∑ ε : Fin n → Bool, ‖U (v ε)‖ ^ 2
            ≤ ∑ _ : Fin n → Bool, c ^ 2 := Finset.sum_le_sum fun ε _ => by
              have h1 := hU_norm (v ε) (hv_in_K ε)
              exact pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = (2 : ℝ) ^ n * c ^ 2 := by simp
      have huv_eq : ∑ ε : Fin n → Bool, ‖U (v ε)‖ ^ 2 =
          (2 : ℝ) ^ n * ∑ p : Fin n × Fin n, (u p.2 p.1) ^ 2 := by
        have hstep1 : ∀ ε : Fin n → Bool,
            ‖U (v ε)‖ ^ 2 = ∑ k : Fin n, (∑ j : Fin n, u k j * OMA.Mo200668.sgn (ε j)) ^ 2 := by
          intro ε
          rw [EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [OMA.Mo200668.linearEquiv_apply_coord U (v ε) k]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hu_def]
        simp_rw [hstep1]
        rw [Finset.sum_comm]
        calc ∑ k : Fin n, ∑ ε : Fin n → Bool,
              (∑ j : Fin n, u k j * OMA.Mo200668.sgn (ε j)) ^ 2
            = ∑ k : Fin n, (2 : ℝ) ^ n * ∑ j : Fin n, (u k j) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              exact OMA.Mo200668.sum_rad_sq_1d (u k)
          _ = (2 : ℝ) ^ n * ∑ k : Fin n, ∑ j : Fin n, (u k j) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = (2 : ℝ) ^ n * ∑ p : Fin n × Fin n, (u p.2 p.1) ^ 2 := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [huv_eq] at huv_le
      exact le_of_mul_le_mul_left huv_le h2n_pos
    have hsq_le : (n : ℝ) ^ 2 ≤ (n : ℝ) * c ^ 2 := by
      have hA_nn : 0 ≤ ∑ p : Fin n × Fin n, (a p.1 p.2) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hU_nn : 0 ≤ ∑ p : Fin n × Fin n, (u p.2 p.1) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact hCS.trans (mul_le_mul hA_frob hU_frob hU_nn (by positivity))
    have hn_le_c2 : (n : ℝ) ≤ c ^ 2 := by
      have h1 : (n : ℝ) * (n : ℝ) ≤ (n : ℝ) * c ^ 2 := by simpa [sq] using hsq_le
      exact le_of_mul_le_mul_left h1 hn_pos
    exact Real.sqrt_le_iff.mpr ⟨hc, hn_le_c2⟩
