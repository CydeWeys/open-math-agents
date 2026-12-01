import OMAStatements.S_mo_239490

open Polynomial Matrix Module

namespace Mo239490Proof

noncomputable def fZ : ℤ[X] := X ^ 3 + X ^ 2 - 2 * X + 8

noncomputable def fQ : ℚ[X] := X ^ 3 + X ^ 2 - 2 * X + 8

private lemma fZ_monic : fZ.Monic := by
  unfold fZ
  monicity!

private lemma fQ_map_fZ : fQ = fZ.map (algebraMap ℤ ℚ) := by
  simp only [fQ, fZ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]

private lemma fQ_natDegree : fQ.natDegree = 3 := by
  unfold fQ
  compute_degree!

private lemma fQ_ne_zero : fQ ≠ 0 := by
  intro h
  have := fQ_natDegree
  rw [h, natDegree_zero] at this
  omega

private lemma fQ_not_isRoot (q : ℚ) : ¬ fQ.IsRoot q := by
  intro hroot
  have haeval : aeval q fZ = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, ← fQ_map_fZ]
    exact hroot
  obtain ⟨n, hn⟩ := isInteger_of_is_root_of_monic fZ_monic haeval
  have hz : n ^ 3 + n ^ 2 - 2 * n + 8 = 0 := by
    have hq : ((n ^ 3 + n ^ 2 - 2 * n + 8 : ℤ) : ℚ) = 0 := by
      simpa [fZ, aeval_def, ← hn] using haeval
    exact_mod_cast hq
  have hz3 : ((n ^ 3 + n ^ 2 - 2 * n + 8 : ℤ) : ZMod 3) = 0 := by rw [hz]; rfl
  push_cast at hz3
  have hnone : ∀ x : ZMod 3, x ^ 3 + x ^ 2 - 2 * x + 8 ≠ 0 := by decide
  exact hnone (n : ZMod 3) hz3

private lemma fQ_irreducible : Irreducible fQ := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [fQ_natDegree]; decide
  · exact fQ_not_isRoot

instance : Fact (Irreducible fQ) := ⟨fQ_irreducible⟩

abbrev K : Type := AdjoinRoot fQ

noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis fQ_ne_zero

instance : NumberField K := by
  have : Module.Finite ℚ K := Module.Finite.of_basis pb.basis
  exact NumberField.of_module_finite ℚ K

private lemma finrank_K : Module.finrank ℚ K = 3 := by
  rw [pb.finrank]
  exact fQ_natDegree

noncomputable def α : K := AdjoinRoot.root fQ

noncomputable def β : K := (α ^ 2 + α) / 2

private lemma α_cubed : α ^ 3 = -α ^ 2 + 2 * α - 8 := by
  have h : aeval α fQ = 0 := AdjoinRoot.eval₂_root fQ
  simp only [fQ, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X] at h
  linear_combination h

private lemma α_pow_four : α ^ 4 = 3 * α ^ 2 - 10 * α + 8 := by
  calc α ^ 4 = α * α ^ 3 := by ring
    _ = α * (-α ^ 2 + 2 * α - 8) := by rw [α_cubed]
    _ = -α ^ 3 + 2 * α ^ 2 - 8 * α := by ring
    _ = -(-α ^ 2 + 2 * α - 8) + 2 * α ^ 2 - 8 * α := by rw [α_cubed]
    _ = 3 * α ^ 2 - 10 * α + 8 := by ring

private lemma α_mul_β : α * β = α - 4 := by
  dsimp [β]
  linear_combination (1 / 2 : ℚ) * α_cubed

private lemma β_sq : β ^ 2 = β - 2 * α - 2 := by
  dsimp [β]
  linear_combination (1 / 4 : ℚ) * α_pow_four + (1 / 2 : ℚ) * α_cubed

private lemma isIntegral_α : IsIntegral ℤ α := by
  refine ⟨fZ, fZ_monic, ?_⟩
  have h1 : eval₂ (algebraMap ℤ K) α fZ = (fZ.map (algebraMap ℤ ℚ)).eval₂ (algebraMap ℚ K) α := by
    rw [eval₂_map]
    rfl
  rw [h1, ← fQ_map_fZ]
  change aeval α fQ = 0
  have h0 : α ^ 3 + α ^ 2 - 2 * α + 8 = 0 := by linear_combination α_cubed
  simpa [fQ, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X] using h0

private lemma isIntegral_β : IsIntegral ℤ β := by
  refine ⟨X ^ 3 - 2 * X ^ 2 + 3 * X - 10, by monicity!, ?_⟩
  have h0 : β ^ 3 - 2 * β ^ 2 + 3 * β - 10 = 0 := by
    have hmul : β ^ 3 = -β - 4 * α + 6 := by
      calc β ^ 3 = β * β ^ 2 := by ring
        _ = β * (β - 2 * α - 2) := by rw [β_sq]
        _ = β ^ 2 - 2 * (α * β) - 2 * β := by ring
        _ = (β - 2 * α - 2) - 2 * (α - 4) - 2 * β := by rw [β_sq, α_mul_β]
        _ = -β - 4 * α + 6 := by ring
    linear_combination hmul - 2 * β_sq
  simpa [aeval_def] using h0

noncomputable def α₀ : NumberField.RingOfIntegers K := ⟨α, isIntegral_α⟩
noncomputable def β₀ : NumberField.RingOfIntegers K := ⟨β, isIntegral_β⟩

noncomputable def b3 : Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr fQ_natDegree)

private lemma b3_apply (i : Fin 3) : b3 i = α ^ (i : ℕ) := by
  simp [b3, pb, α, finCongr]
  rfl

private lemma b3_0 : b3 0 = (1 : K) := by simp [b3_apply]
private lemma b3_1 : b3 1 = α := by simp [b3_apply]
private lemma b3_2 : b3 2 = α ^ 2 := by simp [b3_apply]

private lemma trace_one : Algebra.trace ℚ K 1 = 3 := by
  rw [← map_one (algebraMap ℚ K), Algebra.trace_algebraMap, finrank_K]
  norm_num

private lemma lmm_diag (x : K) (i : Fin 3) :
    Algebra.leftMulMatrix b3 x i i = b3.repr (x * b3 i) i := by
  simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl

private lemma trace_α : Algebra.trace ℚ K α = -1 := by
  rw [Algebra.trace_eq_matrix_trace b3]
  have htr : Matrix.trace (Algebra.leftMulMatrix b3 α) =
      (Algebra.leftMulMatrix b3 α) 0 0 +
      (Algebra.leftMulMatrix b3 α) 1 1 +
      (Algebra.leftMulMatrix b3 α) 2 2 := by
    simp [Matrix.trace, Fin.sum_univ_three, add_assoc]
  rw [htr, lmm_diag, lmm_diag, lmm_diag]
  have h0 : b3.repr (α * b3 0) 0 = 0 := by
    rw [b3_0, mul_one, ← b3_1, b3.repr_self]
    simp
  have h1 : b3.repr (α * b3 1) 1 = 0 := by
    rw [b3_1, ← sq, ← b3_2, b3.repr_self]
    simp
  have h2 : b3.repr (α * b3 2) 2 = -1 := by
    rw [b3_2]
    have hmul : α * α ^ 2 = (-8 : ℚ) • b3 0 + (2 : ℚ) • b3 1 + (-1 : ℚ) • b3 2 := by
      rw [b3_0, b3_1, b3_2, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
      simp only [eq_ratCast]
      linear_combination α_cubed
    rw [hmul, map_add, map_add, map_smul, map_smul, map_smul,
      b3.repr_self, b3.repr_self, b3.repr_self]
    simp
  rw [h0, h1, h2]
  norm_num

private lemma trace_α_sq : Algebra.trace ℚ K (α ^ 2) = 5 := by
  rw [Algebra.trace_eq_matrix_trace b3]
  have htr : Matrix.trace (Algebra.leftMulMatrix b3 (α ^ 2)) =
      (Algebra.leftMulMatrix b3 (α ^ 2)) 0 0 +
      (Algebra.leftMulMatrix b3 (α ^ 2)) 1 1 +
      (Algebra.leftMulMatrix b3 (α ^ 2)) 2 2 := by
    simp [Matrix.trace, Fin.sum_univ_three, add_assoc]
  rw [htr, lmm_diag, lmm_diag, lmm_diag]
  have h0 : b3.repr (α ^ 2 * b3 0) 0 = 0 := by
    rw [b3_0, mul_one, ← b3_2, b3.repr_self]
    simp
  have h1 : b3.repr (α ^ 2 * b3 1) 1 = 2 := by
    rw [b3_1]
    have hmul : α ^ 2 * α = (-8 : ℚ) • b3 0 + (2 : ℚ) • b3 1 + (-1 : ℚ) • b3 2 := by
      rw [b3_0, b3_1, b3_2, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
      simp only [eq_ratCast]
      linear_combination α_cubed
    rw [hmul, map_add, map_add, map_smul, map_smul, map_smul,
      b3.repr_self, b3.repr_self, b3.repr_self]
    simp
  have h2 : b3.repr (α ^ 2 * b3 2) 2 = 3 := by
    rw [b3_2]
    have hmul : α ^ 2 * α ^ 2 = (8 : ℚ) • b3 0 + (-10 : ℚ) • b3 1 + (3 : ℚ) • b3 2 := by
      rw [b3_0, b3_1, b3_2, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
      simp only [eq_ratCast]
      linear_combination α_pow_four
    rw [hmul, map_add, map_add, map_smul, map_smul, map_smul,
      b3.repr_self, b3.repr_self, b3.repr_self]
    simp
  rw [h0, h1, h2]
  norm_num

private lemma trace_β : Algebra.trace ℚ K β = 2 := by
  have h : β = (1 / 2 : ℚ) • (α ^ 2 + α) := by
    rw [Algebra.smul_def]
    simp only [eq_ratCast, β]
    ring
  rw [h, map_smul, map_add, trace_α_sq, trace_α]
  norm_num

private lemma trace_α_mul_β : Algebra.trace ℚ K (α * β) = -13 := by
  have h : α * β = α - (4 : ℚ) • (1 : K) := by
    rw [Algebra.smul_def, α_mul_β]
    simp
  rw [h, map_sub, map_smul, trace_α, trace_one]
  norm_num

private lemma trace_β_sq : Algebra.trace ℚ K (β ^ 2) = -2 := by
  have h : β ^ 2 = β - (2 : ℚ) • α - (2 : ℚ) • (1 : K) := by
    rw [Algebra.smul_def, Algebra.smul_def, β_sq]
    simp
  rw [h, map_sub, map_sub, map_smul, map_smul, trace_β, trace_α, trace_one]
  norm_num

noncomputable def v : Fin 3 → NumberField.RingOfIntegers K := ![1, α₀, β₀]

private lemma discr_v : Algebra.discr ℤ v = -503 := by
  suffices h : algebraMap ℤ ℚ (Algebra.discr ℤ v) = (-503 : ℚ) by
    exact IsFractionRing.injective ℤ ℚ (by simpa using h)
  rw [Algebra.discr_def, RingHom.map_det (algebraMap ℤ ℚ)]
  have hmat : (algebraMap ℤ ℚ).mapMatrix (Algebra.traceMatrix ℤ v) =
      !![(3 : ℚ), -1, 2; -1, 5, -13; 2, -13, -2] := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
    rw [← Algebra.trace_localization (R := ℤ) (S := NumberField.RingOfIntegers K)
      (M := nonZeroDivisors ℤ) (Rₘ := ℚ) (Sₘ := K), map_mul]
    have hα₀ : algebraMap (NumberField.RingOfIntegers K) K α₀ = α := rfl
    have hβ₀ : algebraMap (NumberField.RingOfIntegers K) K β₀ = β := rfl
    fin_cases i <;> fin_cases j <;>
      simp [v, hα₀, hβ₀, trace_one, trace_α, trace_β, trace_α_mul_β, mul_comm]
    all_goals
      try (rw [← sq, trace_α_sq])
      try (rw [← sq, trace_β_sq])
  rw [hmat, Matrix.det_fin_three]
  simp
  norm_num

private lemma not_two_dvd_discr_and_span (θ : NumberField.RingOfIntegers K) :
    (¬ (2 : ℤ) ∣ NumberField.discr K) ∧
      ∃ c₀ c₁ c₂ : ℤ, θ = c₀ • 1 + c₁ • α₀ + c₂ • β₀ := by
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K)) = 3 := by
    rw [← Module.finrank_eq_card_basis (NumberField.RingOfIntegers.basis K),
      NumberField.RingOfIntegers.rank, finrank_K]
  let e := Fintype.equivFinOfCardEq hcard
  let b₀ : Basis (Fin 3) ℤ (NumberField.RingOfIntegers K) :=
    (NumberField.RingOfIntegers.basis K).reindex e
  let P : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun j i => b₀.repr (v i) j
  have hv : v = b₀ ᵥ* P.map (algebraMap ℤ (NumberField.RingOfIntegers K)) := by
    funext i
    rw [Matrix.vecMul, dotProduct]
    trans ∑ j : Fin 3, b₀.repr (v i) j • b₀ j
    · exact (b₀.sum_repr (v i)).symm
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [P, mul_comm, Algebra.smul_def]
  have hdiscr : Algebra.discr ℤ v = P.det ^ 2 * NumberField.discr K := by
    rw [hv, Algebra.discr_of_matrix_vecMul b₀ P, NumberField.discr_eq_discr K b₀]
  rw [discr_v] at hdiscr
  have hnot2 : ¬ (2 : ℤ) ∣ NumberField.discr K := by
    intro hdvd
    have h2 : (2 : ℤ) ∣ (-503 : ℤ) := by
      rw [hdiscr]
      exact dvd_mul_of_dvd_right hdvd _
    omega
  have hdet_dvd : P.det ^ 2 ∣ 503 := by
    refine ⟨-NumberField.discr K, ?_⟩
    linear_combination -hdiscr
  have hprime503 : Nat.Prime 503 := by norm_num
  have hdet_abs : P.det.natAbs = 1 := by
    have hdvd_nat : P.det.natAbs ^ 2 ∣ 503 := by
      rw [← Int.natAbs_pow, ← Int.natAbs_natCast 503]
      exact Int.natAbs_dvd_natAbs.mpr hdet_dvd
    have hdvd_base : P.det.natAbs ∣ 503 := dvd_trans (dvd_pow_self _ (by norm_num)) hdvd_nat
    rcases (Nat.dvd_prime hprime503).mp hdvd_base with h1 | h503
    · exact h1
    · rw [h503] at hdvd_nat
      exfalso
      have := Nat.le_of_dvd (by norm_num) hdvd_nat
      norm_num at this
  have hunit : IsUnit P.det := Int.isUnit_iff_natAbs_eq.mpr hdet_abs
  have hb₀ : b₀ = v ᵥ* P⁻¹.map (algebraMap ℤ (NumberField.RingOfIntegers K)) := by
    rw [hv, Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.mul_nonsing_inv P hunit,
      Matrix.map_one (algebraMap ℤ (NumberField.RingOfIntegers K)) (map_zero _) (map_one _),
      Matrix.vecMul_one]
  refine ⟨hnot2, ?_⟩
  have hmem : ∀ i : Fin 3, ∃ c₀ c₁ c₂ : ℤ, b₀ i = c₀ • 1 + c₁ • α₀ + c₂ • β₀ := by
    intro i
    refine ⟨P⁻¹ 0 i, P⁻¹ 1 i, P⁻¹ 2 i, ?_⟩
    conv_lhs => rw [hb₀]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.map_apply, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    simp_rw [Algebra.smul_def, mul_comm]
    rfl
  choose c₀ c₁ c₂ hc using hmem
  refine ⟨∑ i : Fin 3, b₀.repr θ i * c₀ i, ∑ i : Fin 3, b₀.repr θ i * c₁ i,
    ∑ i : Fin 3, b₀.repr θ i * c₂ i, ?_⟩
  conv_lhs => rw [← b₀.sum_repr θ]
  simp_rw [hc, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]

private lemma θ_sq_sub_θ_even (θ : NumberField.RingOfIntegers K)
    (hspan : ∃ c₀ c₁ c₂ : ℤ, θ = c₀ • 1 + c₁ • α₀ + c₂ • β₀) :
    ∃ γ : NumberField.RingOfIntegers K, θ ^ 2 - θ = 2 * γ := by
  obtain ⟨c₀, c₁, c₂, rfl⟩ := hspan
  have hα2 : α₀ ^ 2 - α₀ = 2 * (β₀ - α₀) := by
    apply NumberField.RingOfIntegers.ext
    rw [pow_two]
    change α * α - α = 2 * (β - α)
    dsimp [β]
    ring
  have hβ2 : β₀ ^ 2 - β₀ = 2 * (-α₀ - 1) := by
    apply NumberField.RingOfIntegers.ext
    rw [pow_two]
    change β * β - β = 2 * (-α - 1)
    linear_combination β_sq
  have hint_even : ∀ n : ℤ, ∃ k : ℤ, n ^ 2 - n = 2 * k := by
    intro n
    refine ⟨(n ^ 2 - n) / 2, ?_⟩
    have : (n ^ 2 - n) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one n with h | h <;>
        simp [pow_two, Int.sub_emod, Int.mul_emod, h]
    omega
  obtain ⟨k₀, hk₀⟩ := hint_even c₀
  obtain ⟨k₁, hk₁⟩ := hint_even c₁
  obtain ⟨k₂, hk₂⟩ := hint_even c₂
  refine ⟨k₀ • 1 + k₁ • α₀ + k₂ • β₀ + (c₁ ^ 2) • (β₀ - α₀) + (c₂ ^ 2) • (-α₀ - 1) +
    (c₀ * c₁) • α₀ + (c₀ * c₂) • β₀ + (c₁ * c₂) • (α₀ * β₀), ?_⟩
  have hpow : (c₀ • (1 : NumberField.RingOfIntegers K) + c₁ • α₀ + c₂ • β₀) ^ 2 -
      (c₀ • 1 + c₁ • α₀ + c₂ • β₀) =
      (c₀ ^ 2 - c₀) • 1 + (c₁ ^ 2 - c₁) • α₀ + (c₂ ^ 2 - c₂) • β₀ +
      (c₁ ^ 2) • (α₀ ^ 2 - α₀) + (c₂ ^ 2) • (β₀ ^ 2 - β₀) +
      (2 * (c₀ * c₁)) • α₀ + (2 * (c₀ * c₂)) • β₀ + (2 * (c₁ * c₂)) • (α₀ * β₀) := by
    simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
    ring
  rw [hpow, hk₀, hk₁, hk₂, hα2, hβ2]
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
  ring

end Mo239490Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239490.main) := by
  intro h
  have hnot2 : ¬ (2 : ℤ) ∣ NumberField.discr Mo239490Proof.K :=
    (Mo239490Proof.not_two_dvd_discr_and_span 0).1
  obtain ⟨θ, _, hθ⟩ := h Mo239490Proof.K 2 Nat.prime_two hnot2
  apply hθ
  obtain ⟨_, hspan⟩ := Mo239490Proof.not_two_dvd_discr_and_span θ
  obtain ⟨γ, hγ⟩ := Mo239490Proof.θ_sq_sub_θ_even θ hspan
  rw [Algebra.discr_def, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (Int.castRingHom (ZMod 2))
    (Algebra.traceMatrix ℤ (fun i : Fin (Module.finrank ℚ Mo239490Proof.K) => θ ^ (i : ℕ))).det = 0
  rw [RingHom.map_det (Int.castRingHom (ZMod 2))]
  have h1lt : 1 < Module.finrank ℚ Mo239490Proof.K := by
    rw [Mo239490Proof.finrank_K]; norm_num
  have h2lt : 2 < Module.finrank ℚ Mo239490Proof.K := by
    rw [Mo239490Proof.finrank_K]; norm_num
  let i₁ : Fin (Module.finrank ℚ Mo239490Proof.K) := ⟨1, h1lt⟩
  let i₂ : Fin (Module.finrank ℚ Mo239490Proof.K) := ⟨2, h2lt⟩
  have hne : i₁ ≠ i₂ := by
    intro heq
    have := congrArg Fin.val heq
    norm_num [i₁, i₂] at this
  refine Matrix.det_zero_of_row_eq hne ?_
  ext j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply, eq_intCast]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hdiff : Algebra.trace ℤ (NumberField.RingOfIntegers Mo239490Proof.K)
      (θ ^ (i₂ : ℕ) * θ ^ (j : ℕ)) -
      Algebra.trace ℤ (NumberField.RingOfIntegers Mo239490Proof.K)
      (θ ^ (i₁ : ℕ) * θ ^ (j : ℕ)) =
      2 * Algebra.trace ℤ (NumberField.RingOfIntegers Mo239490Proof.K) (γ * θ ^ (j : ℕ)) := by
    rw [← map_sub]
    have hmul : θ ^ (i₂ : ℕ) * θ ^ (j : ℕ) - θ ^ (i₁ : ℕ) * θ ^ (j : ℕ) =
        (2 : ℤ) • (γ * θ ^ (j : ℕ)) := by
      simp only [i₁, i₂, zsmul_eq_mul, Int.cast_ofNat]
      calc θ ^ 2 * θ ^ (j : ℕ) - θ ^ 1 * θ ^ (j : ℕ)
        _ = (θ ^ 2 - θ) * θ ^ (j : ℕ) := by ring
        _ = (2 * γ) * θ ^ (j : ℕ) := by rw [hγ]
        _ = 2 * (γ * θ ^ (j : ℕ)) := by ring
    rw [hmul, map_zsmul]
    rfl
  change (2 : ℤ) ∣ _
  rw [← Int.dvd_neg, neg_sub, hdiff]
  exact dvd_mul_right _ _
