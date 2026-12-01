import OMAStatements.S_mo_338161

open OMA.S_mo_338161
open scoped Matrix.Norms.Frobenius

private lemma matrixToEuclidean_norm {𝕜 c : Type*} [RCLike 𝕜] [Fintype c]
    (A : Matrix c c 𝕜) : ‖(matrixToEuclidean A : EuclideanSpace 𝕜 (c × c))‖ = ‖A‖ := by
  rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, Fintype.sum_prod_type, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ‖A i j‖ ^ (2 : ℕ) = ‖A i j‖ ^ (2 : ℝ)
  norm_cast

private lemma support_card_le_iff {𝕜 r c : Type*} [RCLike 𝕜] [Fintype r] [Fintype c]
    (X : Matrix c r 𝕜) (budget : ℕ) :
    (matrixSupport X).card ≤ budget ↔
      ∃ S ∈ allowedPatterns (r := r) (c := c) budget, X ∈ supportedMatrices S := by
  constructor
  · intro hcard
    refine ⟨matrixSupport X, ?_, ?_⟩
    · simp only [allowedPatterns, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and]
      exact hcard
    · intro ij hij
      simpa [matrixSupport] using hij
  · rintro ⟨S, hS, hX⟩
    simp only [allowedPatterns, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and] at hS
    refine le_trans (Finset.card_le_card fun ij hij => ?_) hS
    by_contra hnot
    have h0 := hX ij hnot
    simp only [matrixSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    exact hij h0

private lemma starProjection_dist_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]
    (target y : E) (hy : y ∈ K) :
    ‖target - K.starProjection target‖ ≤ ‖target - y‖ := by
  rw [K.starProjection_minimal target]
  exact ciInf_le (f := fun z : K => ‖target - (z : E)‖)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ ⟨y, hy⟩

private lemma pattern_le_iff {𝕜 r c : Type*} [RCLike 𝕜] [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c 𝕜) (S : Finset (c × r)) (ε : ℝ) :
    (∃ X : Matrix c r 𝕜, X ∈ supportedMatrices S ∧ ‖X * M - 1‖ ≤ ε) ↔ patternError M S ≤ ε := by
  let target := matrixToEuclidean (1 : Matrix c c 𝕜)
  let K := attainableProducts M S
  have : CompleteSpace K := FiniteDimensional.complete 𝕜 K
  constructor
  · rintro ⟨X, hX, hnorm⟩
    have hy : matrixToEuclidean (X * M) ∈ K := by
      change (matrixToEuclidean.comp (mulRightLinearMap c 𝕜 M)) X ∈ K
      exact Submodule.mem_map_of_mem hX
    have hopt : patternError M S ≤ ‖target - matrixToEuclidean (X * M)‖ :=
      starProjection_dist_le K target (matrixToEuclidean (X * M)) hy
    have heq : ‖target - matrixToEuclidean (X * M)‖ = ‖X * M - 1‖ := by
      rw [← map_sub, matrixToEuclidean_norm, norm_sub_rev]
    exact le_trans (hopt.trans_eq heq) hnorm
  · intro hpat
    have hmem : K.starProjection target ∈ K := K.starProjection_apply_mem target
    rcases hmem with ⟨X, hX, hXeq⟩
    refine ⟨X, hX, ?_⟩
    have heq : ‖X * M - 1‖ = patternError M S := by
      rw [← norm_sub_rev, ← matrixToEuclidean_norm, map_sub]
      change ‖target - (matrixToEuclidean.comp (mulRightLinearMap c 𝕜 M)) X‖ =
        ‖target - K.starProjection target‖
      rw [hXeq]
    exact heq.le.trans hpat

private lemma pattern_lt_iff {𝕜 r c : Type*} [RCLike 𝕜] [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c 𝕜) (S : Finset (c × r)) (ε : ℝ) :
    (∃ X : Matrix c r 𝕜, X ∈ supportedMatrices S ∧ ‖X * M - 1‖ < ε) ↔ patternError M S < ε := by
  let target := matrixToEuclidean (1 : Matrix c c 𝕜)
  let K := attainableProducts M S
  have : CompleteSpace K := FiniteDimensional.complete 𝕜 K
  constructor
  · rintro ⟨X, hX, hnorm⟩
    have hy : matrixToEuclidean (X * M) ∈ K := by
      change (matrixToEuclidean.comp (mulRightLinearMap c 𝕜 M)) X ∈ K
      exact Submodule.mem_map_of_mem hX
    have hopt : patternError M S ≤ ‖target - matrixToEuclidean (X * M)‖ :=
      starProjection_dist_le K target (matrixToEuclidean (X * M)) hy
    have heq : ‖target - matrixToEuclidean (X * M)‖ = ‖X * M - 1‖ := by
      rw [← map_sub, matrixToEuclidean_norm, norm_sub_rev]
    exact lt_of_le_of_lt (hopt.trans_eq heq) hnorm
  · intro hpat
    have hmem : K.starProjection target ∈ K := K.starProjection_apply_mem target
    rcases hmem with ⟨X, hX, hXeq⟩
    refine ⟨X, hX, ?_⟩
    have heq : ‖X * M - 1‖ = patternError M S := by
      rw [← norm_sub_rev, ← matrixToEuclidean_norm, map_sub]
      change ‖target - (matrixToEuclidean.comp (mulRightLinearMap c 𝕜 M)) X‖ =
        ‖target - K.starProjection target‖
      rw [hXeq]
    exact heq.le.trans_lt hpat

theorem OMA.solution : type_of% @OMA.S_mo_338161.main := by
  intro 𝕜 _ r c _ _ _ M inputBudget outputBudget _ ε
  have hne : (allowedPatterns (r := r) (c := c) outputBudget).Nonempty :=
    ⟨∅, by simp [allowedPatterns]⟩
  obtain ⟨Smin, hSmin_mem, hSmin_eq⟩ :=
    (allowedPatterns (r := r) (c := c) outputBudget).exists_mem_eq_inf' hne (patternError M)
  have hbest : bestError M outputBudget = patternError M Smin := hSmin_eq
  constructor
  · constructor
    · rintro ⟨X, hsupp, hnorm⟩
      obtain ⟨S, hS, hXS⟩ := (support_card_le_iff X outputBudget).mp hsupp
      have hpat := (pattern_le_iff M S ε).mp ⟨X, hXS, hnorm⟩
      exact le_trans (Finset.inf'_le (patternError M) hS) hpat
    · intro hle
      rw [hbest] at hle
      obtain ⟨X, hXS, hnorm⟩ := (pattern_le_iff M Smin ε).mpr hle
      exact ⟨X, (support_card_le_iff X outputBudget).mpr ⟨Smin, hSmin_mem, hXS⟩, hnorm⟩
  · constructor
    · rintro ⟨X, hsupp, hnorm⟩
      obtain ⟨S, hS, hXS⟩ := (support_card_le_iff X outputBudget).mp hsupp
      have hpat := (pattern_lt_iff M S ε).mp ⟨X, hXS, hnorm⟩
      exact lt_of_le_of_lt (Finset.inf'_le (patternError M) hS) hpat
    · intro hlt
      rw [hbest] at hlt
      obtain ⟨X, hXS, hnorm⟩ := (pattern_lt_iff M Smin ε).mpr hlt
      exact ⟨X, (support_card_le_iff X outputBudget).mpr ⟨Smin, hSmin_mem, hXS⟩, hnorm⟩
