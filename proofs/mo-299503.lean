import OMAStatements.S_mo_299503

open scoped InnerProductSpace Topology
open Filter OMA.S_mo_299503

namespace OMA.P_mo_299503

/-!
## Proof for MO 299503

Let `R ⊆ B(H)` be a WOT-closed unital `⋆`-subalgebra and `L(A) = ∑' i, S_i A S_i^*` an idempotent
contraction with range `R`.

1. **Bimodule property**: `L 1 = 1` and `L a = a` for all `a ∈ R`. Expanding
   `∑' i, ‖(S_i a - a S_i)^* x‖^2 = 0` yields `S_i a = a S_i` for all `a ∈ R`, so
   `L (a * A * b) = a * L A * b` for `a, b ∈ R`.
2. **Spectral projection**: For any nonzero `0 ≤ T ∈ R` with `T * p = T`, taking piecewise-linear
   `g_n` with `g_n * g_{n+1} = g_n`, the monotone SOT limit of `cfc (g_n) T` is a nonzero
   projection `q ∈ R` with `q * p = q` and `q T q ≥ (‖T‖ / 4) q`.
3. **Vanishing on rank-one operators**: If `p` dominates no minimal nonzero projection in `R`,
   Zorn's lemma and repeated halving decompose `q` as an SOT sum of pairwise orthogonal projections
   `e ∈ R` with `‖e w‖^2 < ‖T‖ / 8`. Taking a finite partial sum and its remainder gives a finite
   orthogonal decomposition `q = r_F + ∑_{e ∈ F} e` with every piece having `‖e w‖^2 < ‖T‖ / 8`.
   Pinching `rankOne w` by these pieces yields `‖A‖ ≤ ‖T‖ / 8` while `⟪L A y, y⟫ ≥ (‖T‖ / 4) ‖y‖^2`
   for `y ∈ ran q`, contradiction.
4. **Final contradiction**: Pick `x ≠ 0` with `p x = x`. Setting `w = (S_i)^* x` in
   `p * L (rankOne w) * p = 0` forces `(S_i)^* x = 0` for all `i`, contradicting `L 1 = 1`.
-/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma clm_mul (A B : H →L[ℂ] H) (x : H) : (A * B) x = A (B x) := rfl
private lemma clm_one (x : H) : (1 : H →L[ℂ] H) x = x := rfl
private lemma clm_add (A B : H →L[ℂ] H) (x : H) : (A + B) x = A x + B x := rfl
private lemma clm_sub (A B : H →L[ℂ] H) (x : H) : (A - B) x = A x - B x := rfl
private lemma clm_zero (x : H) : (0 : H →L[ℂ] H) x = 0 := rfl
private lemma clm_smul (r : ℝ) (A : H →L[ℂ] H) (x : H) : (r • A) x = r • A x := rfl
private lemma clm_sum {ι : Type*} (F : Finset ι) (f : ι → H →L[ℂ] H) (x : H) :
    (∑ i ∈ F, f i) x = ∑ i ∈ F, f i x := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma ofReal_norm_sq (x : H) : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
  rw [Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm

private lemma re_ofReal_sq (r : ℝ) : ((r : ℂ) ^ 2).re = r ^ 2 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma clm_ext_inner {A B : H →L[ℂ] H} (h : ∀ x y : H, ⟪A x, y⟫_ℂ = ⟪B x, y⟫_ℂ) :
    A = B := by
  ext x
  exact ext_inner_right ℂ fun y => h x y

private noncomputable def rankOne (w : H) : H →L[ℂ] H :=
  ContinuousLinearMap.smulRight (innerSL ℂ w) w

private lemma rankOne_apply (w x : H) : rankOne w x = ⟪w, x⟫_ℂ • w := rfl

private lemma rankOne_inner (w x y : H) :
    ⟪rankOne w x, y⟫_ℂ = ⟪x, w⟫_ℂ * ⟪w, y⟫_ℂ := by
  rw [rankOne_apply, inner_smul_left]
  simp [inner_conj_symm]

private lemma rankOne_inner_self (w x : H) :
    ⟪rankOne w x, x⟫_ℂ = ((‖⟪w, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [rankOne_inner, ← inner_conj_symm w x, mul_comm, Complex.conj_mul']
  rw [Complex.ofReal_pow, RCLike.norm_conj]

private lemma orthog_sum_norm_sq {ι : Type*} (F : Finset ι) (f : ι → H)
    (horth : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ F, f i‖ ^ 2 = ∑ i ∈ F, ‖f i‖ ^ 2 := by
  have hC : ((‖∑ i ∈ F, f i‖ ^ 2 : ℝ) : ℂ) = ((∑ i ∈ F, ‖f i‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_norm_sq, sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [← ofReal_norm_sq, Complex.ofReal_pow]
    · intro j hj hji; exact horth i hi j hj (Ne.symm hji)
    · intro h; exact absurd hi h
  exact_mod_cast hC

variable [CompleteSpace H]

private lemma star_inner_left (A : H →L[ℂ] H) (x y : H) :
    ⟪star A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

private lemma star_inner_right (A : H →L[ℂ] H) (x y : H) :
    ⟪x, star A y⟫_ℂ = ⟪A x, y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma isSelfAdjoint_iff_inner (A : H →L[ℂ] H) :
    IsSelfAdjoint A ↔ ∀ x y : H, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  rfl

private lemma proj_norm_sq {p : H →L[ℂ] H} (hp : IsProj p) (x : H) :
    ((‖p x‖ ^ 2 : ℝ) : ℂ) = ⟪p x, x⟫_ℂ := by
  rw [ofReal_norm_sq]
  calc ⟪p x, p x⟫_ℂ = ⟪(star p * p) x, x⟫_ℂ := by rw [clm_mul, star_inner_left]
    _ = ⟪p x, x⟫_ℂ := by rw [hp.1.star_eq, hp.2]

private lemma proj_re_inner {p : H →L[ℂ] H} (hp : IsProj p) (x : H) :
    RCLike.re ⟪p x, x⟫_ℂ = ‖p x‖ ^ 2 := by
  rw [← proj_norm_sq hp x]; exact Complex.ofReal_re _

private lemma proj_norm_le {p : H →L[ℂ] H} (hp : IsProj p) (x : H) : ‖p x‖ ≤ ‖x‖ := by
  by_cases hx : ‖p x‖ = 0
  · rw [hx]; exact norm_nonneg x
  · have hsq : ‖p x‖ ^ 2 ≤ ‖p x‖ * ‖x‖ := by
      calc ‖p x‖ ^ 2 = RCLike.re ⟪p x, x⟫_ℂ := (proj_re_inner hp x).symm
        _ ≤ ‖⟪p x, x⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖p x‖ * ‖x‖ := norm_inner_le_norm (p x) x
    have hpos : 0 < ‖p x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    nlinarith

private lemma proj_comm_of_le {q p : H →L[ℂ] H} (hq : IsProj q) (hp : IsProj p)
    (hqp : q * p = q) : p * q = q := by
  calc p * q = star p * star q := by rw [hp.1.star_eq, hq.1.star_eq]
    _ = star (q * p) := (star_mul q p).symm
    _ = star q := by rw [hqp]
    _ = q := hq.1.star_eq

private lemma proj_sub {p q : H →L[ℂ] H} (hp : IsProj p) (hq : IsProj q) (hqp : q * p = q) :
    IsProj (p - q) ∧ (p - q) * p = p - q ∧ (p - q) * q = 0 ∧ q * (p - q) = 0 := by
  have hpq : p * q = q := proj_comm_of_le hq hp hqp
  refine ⟨⟨hp.1.sub hq.1, ?_⟩, ?_, ?_, ?_⟩
  · rw [sub_mul, mul_sub, mul_sub, hp.2, hq.2, hpq, hqp]; abel
  · rw [sub_mul, hp.2, hqp]
  · rw [sub_mul, hpq, hq.2, sub_self]
  · rw [mul_sub, hqp, hq.2, sub_self]

private lemma nonneg_norm_sq_le_re_inner {B : H →L[ℂ] H} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (x : H) :
    ‖B x‖ ^ 2 ≤ RCLike.re ⟪B x, x⟫_ℂ := by
  have hBsa : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg hB0
  have hspec0 : ∀ t ∈ spectrum ℝ B, 0 ≤ t := fun t ht => spectrum_nonneg_of_nonneg hB0 ht
  have hspec1 : ∀ t ∈ spectrum ℝ B, t ≤ 1 := by
    have hle : cfc (id : ℝ → ℝ) B ≤ 1 := by rwa [cfc_id ℝ B]
    exact (cfc_le_one_iff (R := ℝ) id B (by fun_prop) hBsa).mp hle
  let C : H →L[ℂ] H := cfc Real.sqrt B
  have hCsa : IsSelfAdjoint C := IsSelfAdjoint.cfc
  have hCC : C * C = B := by
    rw [← cfc_mul Real.sqrt Real.sqrt B (by fun_prop) (by fun_prop)]
    have heq : Set.EqOn (fun t => Real.sqrt t * Real.sqrt t) id (spectrum ℝ B) :=
      fun t ht => Real.mul_self_sqrt (hspec0 t ht)
    rw [cfc_congr heq, cfc_id ℝ B]
  have hCnorm : ‖C‖ ≤ 1 := by
    refine norm_cfc_le (𝕜 := ℝ) (c := 1) zero_le_one fun t ht => ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    exact Real.sqrt_le_one.mpr (hspec1 t ht)
  have hCx : ‖B x‖ ≤ ‖C x‖ := by
    calc ‖B x‖ = ‖C (C x)‖ := by rw [← clm_mul, hCC]
      _ ≤ ‖C‖ * ‖C x‖ := C.le_opNorm _
      _ ≤ 1 * ‖C x‖ := mul_le_mul_of_nonneg_right hCnorm (norm_nonneg _)
      _ = ‖C x‖ := one_mul _
  have hCx_sq : ‖C x‖ ^ 2 = RCLike.re ⟪B x, x⟫_ℂ := by
    have h1 : ((‖C x‖ ^ 2 : ℝ) : ℂ) = ⟪B x, x⟫_ℂ := by
      rw [ofReal_norm_sq]
      calc ⟪C x, C x⟫_ℂ = ⟪(star C * C) x, x⟫_ℂ := by rw [clm_mul, star_inner_left]
        _ = ⟪B x, x⟫_ℂ := by rw [hCsa.star_eq, hCC]
    rw [← h1]; exact (Complex.ofReal_re _).symm
  nlinarith [norm_nonneg (B x), norm_nonneg (C x)]

private lemma proj_rankOne_norm (e : H →L[ℂ] H) (he : IsProj e) (w x : H) :
    ‖(e * rankOne w * e) x‖ ≤ ‖e w‖ ^ 2 * ‖e x‖ := by
  have h1 : (e * rankOne w * e) x = ⟪e w, e x⟫_ℂ • e w := by
    simp only [clm_mul,
      rankOne_apply, map_smul]
    congr 1
    calc ⟪w, e x⟫_ℂ = ⟪w, (e * e) x⟫_ℂ := by rw [he.2]
      _ = ⟪star e w, e x⟫_ℂ := by
          rw [clm_mul,
            star_inner_left]
      _ = ⟪e w, e x⟫_ℂ := by rw [he.1.star_eq]
  rw [h1, norm_smul]
  calc ‖⟪e w, e x⟫_ℂ‖ * ‖e w‖ ≤ (‖e w‖ * ‖e x‖) * ‖e w‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖e w‖ ^ 2 * ‖e x‖ := by ring

private lemma finset_orthog_proj {ι : Type*} (F : Finset ι) (e : ι → H →L[ℂ] H)
    (he : ∀ i ∈ F, IsProj (e i))
    (horth : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → e i * e j = 0) :
    IsProj (∑ i ∈ F, e i) := by
  refine ⟨?_, ?_⟩
  · rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun i hi => (he i hi).1.star_eq
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact (he i hi).2
    · intro j hj hji; exact horth i hi j hj (Ne.symm hji)
    · intro h; exact absurd hi h

private lemma sot_sum_orthog_projs
    (R : StarSubalgebra ℂ (H →L[ℂ] H))
    (hR : IsClosed (ContinuousLinearMapWOT.ofCLM '' (R : Set (H →L[ℂ] H))))
    (q : H →L[ℂ] H)
    (ℱ : Set (H →L[ℂ] H))
    (hℱ : ∀ e ∈ ℱ, e ∈ R ∧ IsProj e ∧ e * q = e)
    (horth : ∀ e₁ ∈ ℱ, ∀ e₂ ∈ ℱ, e₁ ≠ e₂ → e₁ * e₂ = 0) :
    ∃ s ∈ R, IsProj s ∧ s * q = s ∧
      (∀ x : H, HasSum (fun e : ℱ => e.1 x) (s x)) ∧
      (∀ e ∈ ℱ, e * s = e) := by
  classical
  have hP_proj : ∀ F : Finset ℱ, IsProj (∑ e ∈ F, e.1) := fun F =>
    finset_orthog_proj F (fun e => e.1) (fun e _ => (hℱ e.1 e.2).2.1)
      (fun e₁ _ e₂ _ hne => horth e₁.1 e₁.2 e₂.1 e₂.2 (Subtype.coe_ne_coe.mpr hne))
  have hP_mem : ∀ F : Finset ℱ, (∑ e ∈ F, e.1) ∈ R := fun F =>
    sum_mem fun e _ => (hℱ e.1 e.2).1
  have hP_norm_sq : ∀ (F : Finset ℱ) (x : H),
      ‖(∑ e ∈ F, e.1) x‖ ^ 2 = ∑ e ∈ F, ‖e.1 x‖ ^ 2 := by
    intro F x
    rw [clm_sum]
    refine orthog_sum_norm_sq F (fun e => e.1 x) fun e₁ _ e₂ _ hne => ?_
    calc ⟪e₁.1 x, e₂.1 x⟫_ℂ = ⟪(star e₂.1 * e₁.1) x, x⟫_ℂ := by
          rw [clm_mul, star_inner_left]
      _ = ⟪(e₂.1 * e₁.1) x, x⟫_ℂ := by rw [(hℱ e₂.1 e₂.2).2.1.1.star_eq]
      _ = 0 := by
          rw [horth e₂.1 e₂.2 e₁.1 e₁.2 (Subtype.coe_ne_coe.mpr (Ne.symm hne))]
          simp
  have hsummable_sq : ∀ x : H, Summable (fun e : ℱ => ‖e.1 x‖ ^ 2) := by
    intro x
    refine summable_of_sum_le (c := ‖x‖ ^ 2) (fun _ => sq_nonneg _) fun F => ?_
    rw [← hP_norm_sq F x]
    have hle := proj_norm_le (hP_proj F) x
    nlinarith [norm_nonneg ((∑ e ∈ F, e.1) x), norm_nonneg x]
  have hhasSum : ∀ x : H, ∃ y : H, HasSum (fun e : ℱ => e.1 x) y := by
    intro x
    obtain ⟨Lsq, hLsq⟩ := hsummable_sq x
    have hcauchy : CauchySeq (fun F : Finset ℱ => ∑ e ∈ F, e.1 x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hsqC : CauchySeq (fun F : Finset ℱ => ∑ e ∈ F, ‖e.1 x‖ ^ 2) := hLsq.cauchySeq
      rw [Metric.cauchySeq_iff] at hsqC
      obtain ⟨N, hN⟩ := hsqC (ε ^ 2 / 2) (by positivity)
      refine ⟨N, fun F₁ hF₁ F₂ hF₂ => ?_⟩
      have hdiff_sub : ∀ A B : Finset ℱ, N ≤ A → N ≤ B →
          ‖(∑ e ∈ A, e.1 x) - (∑ e ∈ B, e.1 x)‖ ^ 2 ≤
            (∑ e ∈ (A ∪ B), ‖e.1 x‖ ^ 2) - (∑ e ∈ N, ‖e.1 x‖ ^ 2) := by
        intro A B hA hB
        have hdisj : Disjoint (A \ B) (B \ A) :=
          Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
        have hA_split : ∑ e ∈ A, e.1 x = (∑ e ∈ A \ B, e.1 x) + ∑ e ∈ A ∩ B, e.1 x := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
        have hB_split : ∑ e ∈ B, e.1 x = (∑ e ∈ B \ A, e.1 x) + ∑ e ∈ B ∩ A, e.1 x := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
        have hdiff : (∑ e ∈ A, e.1 x) - (∑ e ∈ B, e.1 x) =
            (∑ e ∈ A \ B, e.1 x) - (∑ e ∈ B \ A, e.1 x) := by
          rw [hA_split, hB_split, Finset.inter_comm B A]; abel
        have hperp : ⟪∑ e ∈ A \ B, e.1 x, ∑ e ∈ B \ A, e.1 x⟫_ℂ = 0 := by
          rw [sum_inner]
          refine Finset.sum_eq_zero fun e₁ he₁ => ?_
          rw [inner_sum]
          refine Finset.sum_eq_zero fun e₂ he₂ => ?_
          have hne : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hdisj he₁ (h ▸ he₂)
          calc ⟪e₁.1 x, e₂.1 x⟫_ℂ = ⟪(star e₂.1 * e₁.1) x, x⟫_ℂ := by
                rw [clm_mul,
                  star_inner_left]
            _ = ⟪(e₂.1 * e₁.1) x, x⟫_ℂ := by rw [(hℱ e₂.1 e₂.2).2.1.1.star_eq]
            _ = 0 := by
                rw [horth e₂.1 e₂.2 e₁.1 e₁.2 (Subtype.coe_ne_coe.mpr (Ne.symm hne))]
                simp
        have hpyth : ‖(∑ e ∈ A \ B, e.1 x) - (∑ e ∈ B \ A, e.1 x)‖ ^ 2 =
            ‖∑ e ∈ A \ B, e.1 x‖ ^ 2 + ‖∑ e ∈ B \ A, e.1 x‖ ^ 2 := by
          rw [norm_sub_sq (𝕜 := ℂ), hperp, map_zero]; ring
        have hsum_eq : ∀ G : Finset ℱ, ‖∑ e ∈ G, e.1 x‖ ^ 2 = ∑ e ∈ G, ‖e.1 x‖ ^ 2 := fun G => by
          rw [← hP_norm_sq G x, clm_sum]
        rw [hdiff, hpyth, hsum_eq, hsum_eq, ← Finset.sum_union hdisj]
        have hsub : (A \ B) ∪ (B \ A) ⊆ (A ∪ B) \ N := by
          intro e he
          simp only [Finset.mem_union, Finset.mem_sdiff] at he ⊢
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨Or.inl h1, fun hNmem => h2 (hB hNmem)⟩
          · exact ⟨Or.inr h1, fun hNmem => h2 (hA hNmem)⟩
        have hNsub : N ⊆ A ∪ B := Finset.Subset.trans hA Finset.subset_union_left
        calc ∑ e ∈ (A \ B) ∪ (B \ A), ‖e.1 x‖ ^ 2
            ≤ ∑ e ∈ (A ∪ B) \ N, ‖e.1 x‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
          _ = (∑ e ∈ A ∪ B, ‖e.1 x‖ ^ 2) - (∑ e ∈ N, ‖e.1 x‖ ^ 2) := by
              rw [Finset.sum_sdiff_eq_sub hNsub]
      have hbd1 := hdiff_sub F₁ F₂ hF₁ hF₂
      have hdist := hN (F₁ ∪ F₂) (le_trans hF₁ Finset.subset_union_left) N le_rfl
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr <| Finset.sum_le_sum_of_subset_of_nonneg
        (le_trans hF₁ Finset.subset_union_left) fun _ _ _ => sq_nonneg _)] at hdist
      rw [dist_eq_norm]
      have hlt : ‖(∑ e ∈ F₁, e.1 x) - (∑ e ∈ F₂, e.1 x)‖ ^ 2 < ε ^ 2 := by linarith [sq_pos_of_pos hε]
      nlinarith [norm_nonneg ((∑ e ∈ F₁, e.1 x) - (∑ e ∈ F₂, e.1 x))]
    exact cauchySeq_tendsto_of_complete hcauchy
  choose sFun hsFun using hhasSum
  have hs_add : ∀ x y, sFun (x + y) = sFun x + sFun y := fun x y =>
    (hsFun (x + y)).unique <| by
      simpa only [map_add] using (hsFun x).add (hsFun y)
  have hs_smul : ∀ (c : ℂ) (x : H), sFun (c • x) = c • sFun x := fun c x =>
    (hsFun (c • x)).unique <| by
      simpa only [map_smul] using (hsFun x).const_smul c
  have hs_norm : ∀ x : H, ‖sFun x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul]
    exact le_of_tendsto (hsFun x).norm (Eventually.of_forall fun F => by
      have := proj_norm_le (hP_proj F) x
      rwa [clm_sum] at this)
  let s : H →L[ℂ] H :=
    LinearMap.mkContinuous ⟨⟨sFun, hs_add⟩, hs_smul⟩ 1 hs_norm
  have hs_sum : ∀ x : H, HasSum (fun e : ℱ => e.1 x) (s x) := hsFun
  have hs_wot : Tendsto (fun F : Finset ℱ => ContinuousLinearMapWOT.ofCLM (∑ e ∈ F, e.1))
      atTop (𝓝 (ContinuousLinearMapWOT.ofCLM s)) := by
    rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    intro x y
    have hcomp : Tendsto (fun F : Finset ℱ => ⟪y, ∑ e ∈ F, e.1 x⟫_ℂ) atTop (𝓝 ⟪y, s x⟫_ℂ) :=
      ((innerSL ℂ y).continuous.tendsto (s x)).comp (hs_sum x)
    exact hcomp.congr fun F => by rw [← clm_sum]; rfl
  have hs_mem : s ∈ R := by
    have hmem : ContinuousLinearMapWOT.ofCLM s ∈
        ContinuousLinearMapWOT.ofCLM '' (R : Set (H →L[ℂ] H)) :=
      hR.mem_of_tendsto hs_wot (Eventually.of_forall fun F => ⟨∑ e ∈ F, e.1, hP_mem F, rfl⟩)
    rcases hmem with ⟨t, htR, ht⟩
    exact (ContinuousLinearMapWOT.equiv.symm.injective ht) ▸ htR
  have hs_sa : IsSelfAdjoint s := by
    rw [isSelfAdjoint_iff_inner]
    intro x y
    have h1 : Tendsto (fun F : Finset ℱ => ⟪(∑ e ∈ F, e.1) x, y⟫_ℂ) atTop (𝓝 ⟪s x, y⟫_ℂ) := by
      have hcomp : Tendsto (fun F : Finset ℱ => ⟪∑ e ∈ F, e.1 x, y⟫_ℂ) atTop (𝓝 ⟪s x, y⟫_ℂ) :=
        ((Continuous.inner continuous_id continuous_const).tendsto (s x)).comp (hs_sum x)
      exact hcomp.congr fun F => by rw [← clm_sum]
    have h2 : Tendsto (fun F : Finset ℱ => ⟪x, (∑ e ∈ F, e.1) y⟫_ℂ) atTop (𝓝 ⟪x, s y⟫_ℂ) := by
      have hcomp : Tendsto (fun F : Finset ℱ => ⟪x, ∑ e ∈ F, e.1 y⟫_ℂ) atTop (𝓝 ⟪x, s y⟫_ℂ) :=
        ((Continuous.inner continuous_const continuous_id).tendsto (s y)).comp (hs_sum y)
      exact hcomp.congr fun F => by rw [← clm_sum]
    have heq : (fun F : Finset ℱ => ⟪(∑ e ∈ F, e.1) x, y⟫_ℂ) =
        (fun F : Finset ℱ => ⟪x, (∑ e ∈ F, e.1) y⟫_ℂ) := by
      funext F
      exact (isSelfAdjoint_iff_inner _).mp (hP_proj F).1 x y
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hs_e : ∀ e ∈ ℱ, e * s = e := by
    intro e he
    ext x
    have h1 : Tendsto (fun F : Finset ℱ => e ((∑ f ∈ F, f.1) x)) atTop (𝓝 (e (s x))) := by
      have hcomp : Tendsto (fun F : Finset ℱ => e (∑ f ∈ F, f.1 x)) atTop (𝓝 (e (s x))) :=
        (e.continuous.tendsto (s x)).comp (hs_sum x)
      exact hcomp.congr fun F => by rw [← clm_sum]
    have h2 : ∀ᶠ F : Finset ℱ in atTop, e ((∑ f ∈ F, f.1) x) = e x := by
      filter_upwards [eventually_ge_atTop {⟨e, he⟩}] with F hF
      rw [← clm_mul,
        Finset.mul_sum, Finset.sum_eq_single ⟨e, he⟩]
      · exact congr_arg (fun A : H →L[ℂ] H => A x) (hℱ e he).2.1.2
      · intro f _ hf
        have hne : e ≠ f.1 := fun h => hf (Subtype.ext h.symm)
        rw [horth e he f.1 f.2 hne]
      · intro h; exact absurd (hF (Finset.mem_singleton_self _)) h
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun _ h => h.symm))
  have hs_idem : s * s = s := by
    ext x
    have h1 : HasSum (fun e : ℱ => e.1 (s x)) (s (s x)) := hs_sum (s x)
    have h2 : (fun e : ℱ => e.1 (s x)) = (fun e : ℱ => e.1 x) := by
      funext e
      change (e.1 * s) x = e.1 x
      rw [hs_e e.1 e.2]
    rw [h2] at h1
    exact h1.unique (hs_sum x)
  have hs_q : s * q = s := by
    ext x
    have h1 : HasSum (fun e : ℱ => e.1 (q x)) (s (q x)) := hs_sum (q x)
    have h2 : (fun e : ℱ => e.1 (q x)) = (fun e : ℱ => e.1 x) := by
      funext e
      change (e.1 * q) x = e.1 x
      rw [(hℱ e.1 e.2).2.2]
    rw [h2] at h1
    exact h1.unique (hs_sum x)
  exact ⟨s, hs_mem, ⟨hs_sa, hs_idem⟩, hs_q, hs_sum, hs_e⟩

private lemma spectral_proj_of_pos
    (R : StarSubalgebra ℂ (H →L[ℂ] H))
    (hR_wot : IsClosed (ContinuousLinearMapWOT.ofCLM '' (R : Set (H →L[ℂ] H))))
    (p T : H →L[ℂ] H) (hTR : T ∈ R) (hTp : T * p = T)
    (hT_nonneg : 0 ≤ T) (hT_ne : T ≠ 0) :
    ∃ q ∈ R, IsProj q ∧ q * p = q ∧ q ≠ 0 ∧
      ∀ x : H, (‖T‖ / 4) * ‖q x‖ ^ 2 ≤ RCLike.re ⟪T (q x), q x⟫_ℂ := by
  have hR_closed : IsClosed (R : Set (H →L[ℂ] H)) := by
    have hpre : ContinuousLinearMapWOT.ofCLM ⁻¹'
        (ContinuousLinearMapWOT.ofCLM '' (R : Set (H →L[ℂ] H))) = (R : Set (H →L[ℂ] H)) :=
      Set.preimage_image_eq _ ContinuousLinearMapWOT.equiv.symm.injective
    rw [← hpre]
    exact hR_wot.preimage ContinuousLinearMapWOT.continuous_ofCLM
  have hTsa : IsSelfAdjoint T := IsSelfAdjoint.of_nonneg hT_nonneg
  have hTnorm_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT_ne
  set lam : ℝ := ‖T‖ / 2
  have hlam_pos : 0 < lam := by positivity
  let a : ℕ → ℝ := fun n => lam / 2 + lam / (4 * ((n : ℝ) + 1))
  have ha_gt : ∀ n, lam / 2 < a n := fun n => by
    have : 0 < lam / (4 * ((n : ℝ) + 1)) := by positivity
    dsimp only [a]; linarith
  have ha_dec : ∀ n, a (n + 1) < a n := fun n => by
    dsimp only [a]
    have h1 : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
    have h2 : 4 * ((n : ℝ) + 1) < 4 * (((n + 1 : ℕ) : ℝ) + 1) := by push_cast; linarith
    have := div_lt_div_of_pos_left hlam_pos h1 h2
    linarith
  let g : ℕ → ℝ → ℝ := fun n t =>
    max 0 (min 1 ((t - a (n + 1)) / (a n - a (n + 1))))
  have hg_cont : ∀ n, Continuous (g n) := fun n => by fun_prop
  have hg_01 : ∀ n t, 0 ≤ g n t ∧ g n t ≤ 1 := fun n t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg_zero_le : ∀ n t, t ≤ a (n + 1) → g n t = 0 := fun n t ht => by
    have hden : 0 < a n - a (n + 1) := sub_pos.mpr (ha_dec n)
    have hdiv : (t - a (n + 1)) / (a n - a (n + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hden.le
    dsimp only [g]
    rw [min_eq_right (le_trans hdiv zero_le_one), max_eq_left hdiv]
  have hg_one_ge : ∀ n t, a n ≤ t → g n t = 1 := fun n t ht => by
    have hden : 0 < a n - a (n + 1) := sub_pos.mpr (ha_dec n)
    have hdiv : 1 ≤ (t - a (n + 1)) / (a n - a (n + 1)) := by
      rw [le_div_iff₀ hden]; linarith
    dsimp only [g]
    rw [min_eq_left hdiv, max_eq_right zero_le_one]
  have hg_mono : ∀ n t, g n t ≤ g (n + 1) t := fun n t => by
    by_cases ht : t ≤ a (n + 1)
    · rw [hg_zero_le n t ht]; exact (hg_01 (n + 1) t).1
    · push Not at ht
      rw [hg_one_ge (n + 1) t ht.le]; exact (hg_01 n t).2
  have hg_mul : ∀ n t, g n t * g (n + 1) t = g n t := fun n t => by
    by_cases ht : t ≤ a (n + 1)
    · rw [hg_zero_le n t ht, zero_mul]
    · push Not at ht
      rw [hg_one_ge (n + 1) t ht.le, mul_one]
  have hg_low : ∀ n t, (lam / 2) * (g n t * g n t) ≤ g n t * t * g n t := fun n t => by
    by_cases ht : t ≤ a (n + 1)
    · rw [hg_zero_le n t ht]; simp
    · push Not at ht
      have hlt : lam / 2 < t := lt_trans (ha_gt (n + 1)) ht
      have hsq : 0 ≤ g n t * g n t := mul_self_nonneg _
      nlinarith
  have hg_div : ∀ n, ∃ h : ℝ → ℝ, Continuous h ∧ ∀ t, g n t = h t * t := by
    intro n
    refine ⟨fun t => g n t / max t (lam / 2), ?_, fun t => ?_⟩
    · refine (hg_cont n).div (continuous_id.max continuous_const) fun t => ?_
      have : 0 < max t (lam / 2) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
      exact ne_of_gt this
    · dsimp only
      by_cases ht : t ≤ a (n + 1)
      · rw [hg_zero_le n t ht, zero_div, zero_mul]
      · push Not at ht
        have hlt : lam / 2 < t := lt_trans (ha_gt (n + 1)) ht
        rw [max_eq_left hlt.le, div_mul_cancel₀ _ (ne_of_gt (lt_trans (by positivity) hlt))]
  let G : ℕ → H →L[ℂ] H := fun n => cfc (g n) T
  have hGR : ∀ n, G n ∈ R := fun n =>
    have : IsClosed (R : Set (H →L[ℂ] H)) := hR_closed
    cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) (g n) hTR
  have hG_sa : ∀ n, IsSelfAdjoint (G n) := fun n => IsSelfAdjoint.cfc
  have hG_nonneg : ∀ n, 0 ≤ G n := fun n =>
    cfc_nonneg fun t _ => (hg_01 n t).1
  have hG_le_one : ∀ n, G n ≤ 1 := fun n =>
    cfc_le_one (g n) T fun t _ => (hg_01 n t).2
  have hG_norm : ∀ n, ‖G n‖ ≤ 1 := fun n =>
    norm_cfc_le (𝕜 := ℝ) (c := 1) zero_le_one fun t _ => by
      rw [Real.norm_of_nonneg (hg_01 n t).1]; exact (hg_01 n t).2
  have hG_mono : Monotone G := monotone_nat_of_le_succ fun n =>
    cfc_mono (fun t _ => hg_mono n t) (hg_cont n).continuousOn (hg_cont (n + 1)).continuousOn
  have hG_mul : ∀ n, G n * G (n + 1) = G n := fun n => by
    dsimp only [G]
    rw [← cfc_mul (g n) (g (n + 1)) T (hg_cont n).continuousOn (hg_cont (n + 1)).continuousOn]
    exact cfc_congr fun t _ => hg_mul n t
  have hG_p : ∀ n, G n * p = G n := fun n => by
    obtain ⟨h, hh_cont, hh_eq⟩ := hg_div n
    have hfac : G n = cfc h T * T := by
      dsimp only [G]
      calc cfc (g n) T = cfc (fun t => h t * id t) T := cfc_congr fun t _ => hh_eq t
        _ = cfc h T * cfc id T := cfc_mul h id T hh_cont.continuousOn continuousOn_id
        _ = cfc h T * T := by rw [cfc_id ℝ T]
    rw [hfac, mul_assoc, hTp]
  have hG_low : ∀ n x, (lam / 2) * ‖G n x‖ ^ 2 ≤ RCLike.re ⟪T (G n x), G n x⟫_ℂ := by
    intro n x
    have hle : cfc (fun t => (lam / 2) * (g n t * g n t)) T ≤
        cfc (fun t => g n t * t * g n t) T :=
      cfc_mono (fun t _ => hg_low n t)
        (by fun_prop : Continuous (fun t => (lam / 2) * (g n t * g n t))).continuousOn
        (by fun_prop : Continuous (fun t => g n t * t * g n t)).continuousOn
    have h1 : cfc (fun t => (lam / 2) * (g n t * g n t)) T = (lam / 2 : ℝ) • (G n * G n) := by
      rw [cfc_const_mul (lam / 2) (fun t => g n t * g n t) T
        (by fun_prop : Continuous (fun t => g n t * g n t)).continuousOn,
        cfc_mul (g n) (g n) T (hg_cont n).continuousOn (hg_cont n).continuousOn]
    have h2 : cfc (fun t => g n t * t * g n t) T = G n * T * G n := by
      rw [cfc_mul (fun t => g n t * t) (g n) T
        (by fun_prop : Continuous (fun t => g n t * t)).continuousOn (hg_cont n).continuousOn,
        cfc_mul (g n) (fun t => t) T (hg_cont n).continuousOn continuousOn_id, cfc_id' ℝ T]
    rw [h1, h2] at hle
    have hpos : 0 ≤ G n * T * G n - (lam / 2 : ℝ) • (G n * G n) := sub_nonneg.mpr hle
    have hre := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hpos).re_inner_nonneg_left x
    have hl1 : ⟪(G n * T * G n) x, x⟫_ℂ = ⟪T (G n x), G n x⟫_ℂ := by
      simp only [clm_mul]
      rw [← star_inner_right (G n), (hG_sa n).star_eq]
    have hl2 : ⟪((lam / 2 : ℝ) • (G n * G n)) x, x⟫_ℂ = (((lam / 2) * ‖G n x‖ ^ 2 : ℝ) : ℂ) := by
      rw [clm_smul, ← Complex.coe_smul, inner_smul_left]
      simp only [Complex.conj_ofReal, clm_mul]
      rw [← star_inner_right (G n), (hG_sa n).star_eq, ← ofReal_norm_sq, Complex.ofReal_mul]
    have hre_sub : RCLike.re ⟪(G n * T * G n - (lam / 2 : ℝ) • (G n * G n)) x, x⟫_ℂ =
        RCLike.re ⟪T (G n x), G n x⟫_ℂ - (lam / 2) * ‖G n x‖ ^ 2 := by
      rw [clm_sub, inner_sub_left, map_sub, hl1, hl2]
      exact congr_arg (RCLike.re ⟪T (G n x), G n x⟫_ℂ - ·) (Complex.ofReal_re _)
    linarith
  have hG_sot : ∀ x : H, ∃ y : H, Tendsto (fun n => G n x) atTop (𝓝 y) := by
    intro x
    let f : ℕ → ℝ := fun n => RCLike.re ⟪G n x, x⟫_ℂ
    have hf_mono : Monotone f := fun m n hmn => by
      have hpos : 0 ≤ G n - G m := sub_nonneg.mpr (hG_mono hmn)
      have hre := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hpos).re_inner_nonneg_left x
      simp only [clm_sub, inner_sub_left, map_sub] at hre
      dsimp only [f]; linarith
    have hf_bdd : BddAbove (Set.range f) := ⟨‖x‖ ^ 2, by
      rintro _ ⟨n, rfl⟩
      have hpos : 0 ≤ (1 : H →L[ℂ] H) - G n := sub_nonneg.mpr (hG_le_one n)
      have hre := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hpos).re_inner_nonneg_left x
      simp only [clm_sub, clm_one,
        inner_sub_left, map_sub] at hre
      have hxx : RCLike.re ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        norm_cast
      dsimp only [f]; linarith⟩
    have hf_cauchy : CauchySeq f := (tendsto_atTop_ciSup hf_mono hf_bdd).cauchySeq
    have hGx_cauchy : CauchySeq (fun n => G n x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rw [Metric.cauchySeq_iff] at hf_cauchy
      obtain ⟨N, hN⟩ := hf_cauchy (ε ^ 2) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hle_diff : ∀ a b, N ≤ a → N ≤ b → a ≤ b → ‖G b x - G a x‖ < ε := by
        intro a b ha hb hab
        have h0 : 0 ≤ G b - G a := sub_nonneg.mpr (hG_mono hab)
        have h1 : G b - G a ≤ 1 := by
          calc G b - G a ≤ G b - 0 := sub_le_sub_left (hG_nonneg a) (G b)
            _ = G b := sub_zero _
            _ ≤ 1 := hG_le_one b
        have hsq := nonneg_norm_sq_le_re_inner h0 h1 x
        simp only [clm_sub, inner_sub_left, map_sub] at hsq
        have hdist : |f b - f a| < ε ^ 2 := by
          rw [← Real.dist_eq]; exact hN b hb a ha
        have hfb : f b - f a < ε ^ 2 := lt_of_le_of_lt (le_abs_self _) hdist
        dsimp only [f] at hfb
        exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)
      rw [dist_eq_norm]
      rcases le_total m n with hmn | hnm
      · rw [norm_sub_rev]; exact hle_diff m n hm hn hmn
      · exact hle_diff n m hn hm hnm
    exact cauchySeq_tendsto_of_complete hGx_cauchy
  choose qFun hqFun using hG_sot
  have hq_add : ∀ x y, qFun (x + y) = qFun x + qFun y := fun x y =>
    tendsto_nhds_unique (hqFun (x + y)) (by simpa only [map_add] using (hqFun x).add (hqFun y))
  have hq_smul : ∀ (c : ℂ) (x : H), qFun (c • x) = c • qFun x := fun c x =>
    tendsto_nhds_unique (hqFun (c • x)) (by
      simpa only [map_smul] using (hqFun x).const_smul c)
  have hq_norm : ∀ x : H, ‖qFun x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul]
    exact le_of_tendsto (hqFun x).norm (Eventually.of_forall fun n =>
      le_trans ((G n).le_opNorm x) (by nlinarith [hG_norm n, norm_nonneg x]))
  let q : H →L[ℂ] H := LinearMap.mkContinuous ⟨⟨qFun, hq_add⟩, hq_smul⟩ 1 hq_norm
  have hq_sot : ∀ x : H, Tendsto (fun n => G n x) atTop (𝓝 (q x)) := hqFun
  have hqR : q ∈ R := by
    have hwot : Tendsto (fun n => ContinuousLinearMapWOT.ofCLM (G n)) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM q)) := by
      rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
      intro x y
      exact ((innerSL ℂ y).continuous.tendsto (q x)).comp (hq_sot x)
    have hmem := hR_wot.mem_of_tendsto hwot (Eventually.of_forall fun n => ⟨G n, hGR n, rfl⟩)
    rcases hmem with ⟨t, htR, ht⟩
    exact (ContinuousLinearMapWOT.equiv.symm.injective ht) ▸ htR
  have hq_sa : IsSelfAdjoint q := by
    rw [isSelfAdjoint_iff_inner]
    intro x y
    have h1 : Tendsto (fun n => ⟪G n x, y⟫_ℂ) atTop (𝓝 ⟪q x, y⟫_ℂ) :=
      (Continuous.inner continuous_id continuous_const).tendsto (q x) |>.comp (hq_sot x)
    have h2 : Tendsto (fun n => ⟪x, G n y⟫_ℂ) atTop (𝓝 ⟪x, q y⟫_ℂ) :=
      (Continuous.inner continuous_const continuous_id).tendsto (q y) |>.comp (hq_sot y)
    have heq : (fun n => ⟪G n x, y⟫_ℂ) = (fun n => ⟪x, G n y⟫_ℂ) := by
      funext n; exact (isSelfAdjoint_iff_inner _).mp (hG_sa n) x y
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hq_idem : q * q = q := by
    ext x
    have h1 : Tendsto (fun n => G n (G (n + 1) x)) atTop (𝓝 (q x)) := by
      have heq : (fun n => G n (G (n + 1) x)) = (fun n => G n x) := by
        funext n
        rw [← clm_mul, hG_mul n]
      rw [heq]; exact hq_sot x
    have h2 : Tendsto (fun n => G n (G (n + 1) x)) atTop (𝓝 (q (q x))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ht1 := Metric.tendsto_atTop.mp (hq_sot x) (ε / 2) (by positivity)
      have ht2 := Metric.tendsto_atTop.mp (hq_sot (q x)) (ε / 2) (by positivity)
      rcases ht1 with ⟨N₁, hN₁⟩; rcases ht2 with ⟨N₂, hN₂⟩
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have htri : G n (G (n + 1) x) - q (q x) =
          G n (G (n + 1) x - q x) + (G n (q x) - q (q x)) := by rw [map_sub]; abel
      rw [htri]
      have hb1 : ‖G n (G (n + 1) x - q x)‖ ≤ ‖G (n + 1) x - q x‖ :=
        le_trans ((G n).le_opNorm _) (by nlinarith [hG_norm n, norm_nonneg (G (n + 1) x - q x)])
      have hb2 : ‖G (n + 1) x - q x‖ < ε / 2 := by
        rw [← dist_eq_norm]; exact hN₁ (n + 1) (by omega)
      have hb3 : ‖G n (q x) - q (q x)‖ < ε / 2 := by
        rw [← dist_eq_norm]; exact hN₂ n (le_trans (le_max_right _ _) hn)
      calc ‖G n (G (n + 1) x - q x) + (G n (q x) - q (q x))‖
          ≤ ‖G n (G (n + 1) x - q x)‖ + ‖G n (q x) - q (q x)‖ := norm_add_le _ _
        _ < ε := by linarith
    exact tendsto_nhds_unique h2 h1
  have hq_p : q * p = q := by
    ext x
    have h1 := hq_sot (p x)
    have heq : (fun n => G n (p x)) = (fun n => G n x) := by
      funext n
      rw [← clm_mul, hG_p n]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 (hq_sot x)
  have hq_ne : q ≠ 0 := by
    have : Nontrivial (H →L[ℂ] H) := ⟨⟨T, 0, hT_ne⟩⟩
    have hnorm_mem : ‖T‖ ∈ spectrum ℝ T := by
      have hgr := IsGreatest.norm_cfc (𝕜 := ℝ) (id : ℝ → ℝ) T continuousOn_id hTsa
      rw [cfc_id ℝ T] at hgr
      rcases hgr.1 with ⟨t, ht, htnorm⟩
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hT_nonneg ht
      dsimp only [id] at htnorm
      rw [Real.norm_of_nonneg ht0] at htnorm
      exact htnorm ▸ ht
    have hG0_ge : 1 ≤ ‖G 0‖ := by
      have h := norm_apply_le_norm_cfc (𝕜 := ℝ) (g 0) T hnorm_mem (hg_cont 0).continuousOn hTsa
      have ha0 : a 0 ≤ ‖T‖ := by dsimp only [a, lam]; norm_num; linarith
      rw [hg_one_ge 0 ‖T‖ ha0, norm_one] at h
      exact h
    have hG0_ne : G 0 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hG0_ge; linarith
    have hne_x : ∃ x : H, G 0 x ≠ 0 := by
      by_contra hall; push Not at hall; exact hG0_ne (by ext x; exact hall x)
    rcases hne_x with ⟨x, hx⟩
    have hpos0 : 0 < RCLike.re ⟪G 0 x, x⟫_ℂ := by
      have hsq := nonneg_norm_sq_le_re_inner (hG_nonneg 0) (hG_le_one 0) x
      have hpos : 0 < ‖G 0 x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      linarith
    have hle_q : RCLike.re ⟪G 0 x, x⟫_ℂ ≤ RCLike.re ⟪q x, x⟫_ℂ := by
      have hlim : Tendsto (fun n => RCLike.re ⟪G n x, x⟫_ℂ) atTop (𝓝 (RCLike.re ⟪q x, x⟫_ℂ)) :=
        Complex.reCLM.continuous.tendsto _ |>.comp
          ((Continuous.inner continuous_id continuous_const).tendsto (q x) |>.comp (hq_sot x))
      exact ge_of_tendsto hlim (Eventually.of_forall fun n => by
        have hpos : 0 ≤ G n - G 0 := sub_nonneg.mpr (hG_mono (Nat.zero_le n))
        have hre := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hpos).re_inner_nonneg_left x
        simp only [clm_sub, inner_sub_left, map_sub] at hre
        linarith)
    intro hq0
    rw [hq0, clm_zero, inner_zero_left, map_zero] at hle_q
    linarith
  have hq_low : ∀ x : H, (‖T‖ / 4) * ‖q x‖ ^ 2 ≤ RCLike.re ⟪T (q x), q x⟫_ℂ := by
    intro x
    have hlam4 : ‖T‖ / 4 = lam / 2 := by dsimp only [lam]; ring
    rw [hlam4]
    have h1 : Tendsto (fun n => (lam / 2) * ‖G n x‖ ^ 2) atTop (𝓝 ((lam / 2) * ‖q x‖ ^ 2)) :=
      tendsto_const_nhds.mul ((hq_sot x).norm.pow 2)
    have h2 : Tendsto (fun n => RCLike.re ⟪T (G n x), G n x⟫_ℂ) atTop
        (𝓝 (RCLike.re ⟪T (q x), q x⟫_ℂ)) :=
      Complex.reCLM.continuous.tendsto _ |>.comp
        ((Continuous.inner (T.continuous.comp continuous_id) continuous_id).tendsto (q x) |>.comp
          (hq_sot x))
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => hG_low n x)
  exact ⟨q, hqR, ⟨hq_sa, hq_idem⟩, hq_p, hq_ne, hq_low⟩

private lemma rankOne_zero_of_diffuse
    (R : StarSubalgebra ℂ (H →L[ℂ] H))
    (L : (H →L[ℂ] H) → (H →L[ℂ] H))
    (S : ℕ → (H →L[ℂ] H))
    (hR_wot : IsClosed (ContinuousLinearMapWOT.ofCLM '' (R : Set (H →L[ℂ] H))))
    (hL_kraus : ∀ (A : H →L[ℂ] H) (x y : H),
      HasSum (fun i => ⟪(S i * A * star (S i)) x, y⟫_ℂ) ⟪L A x, y⟫_ℂ)
    (hL_contr : ∀ A : H →L[ℂ] H, ‖L A‖ ≤ ‖A‖)
    (hL_range : Set.range L = (R : Set (H →L[ℂ] H)))
    (hL_add : ∀ A B, L (A + B) = L A + L B)
    (hL_zero : L 0 = 0)
    (hL_bimod : ∀ a ∈ R, ∀ b ∈ R, ∀ A : H →L[ℂ] H, L (a * A * b) = a * L A * b)
    (p : H →L[ℂ] H) (hpR : p ∈ R) (hp_proj : IsProj p)
    (hno_min' : ∀ r ∈ R, IsProj r → r * p = r → r ≠ 0 →
      ∃ e ∈ R, IsProj e ∧ e * r = e ∧ e ≠ 0 ∧ e ≠ r)
    (w : H) : p * L (rankOne w) * p = 0 := by
  classical
  have hL_sum : ∀ {ι : Type _} (F : Finset ι) (f : ι → H →L[ℂ] H),
      L (∑ i ∈ F, f i) = ∑ i ∈ F, L (f i) := by
    intro ι F f
    induction F using Finset.induction_on with
    | empty => simpa using hL_zero
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hL_add, ih]
  by_contra hT_ne
  set T : H →L[ℂ] H := p * L (rankOne w) * p
  have hTR : T ∈ R := by
    have hLmem : L (rankOne w) ∈ R := by
      change L (rankOne w) ∈ (R : Set (H →L[ℂ] H))
      rw [← hL_range]; exact Set.mem_range_self _
    exact R.mul_mem (R.mul_mem hpR hLmem) hpR
  have hTp : T * p = T := by simp only [T, mul_assoc, hp_proj.2]
  have hT_nonneg : 0 ≤ T := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    have hTsa : IsSelfAdjoint T := by
      rw [isSelfAdjoint_iff_inner]
      intro x y
      have h1 := hL_kraus (rankOne w) (p x) (p y)
      have h2 := hL_kraus (rankOne w) (p y) (p x)
      have h2c : HasSum (fun i => star (⟪(S i * rankOne w * star (S i)) (p y), p x⟫_ℂ))
          (star ⟪L (rankOne w) (p y), p x⟫_ℂ) := Complex.conjCLE.toContinuousLinearMap.hasSum h2
      have heq : (fun i => ⟪(S i * rankOne w * star (S i)) (p x), p y⟫_ℂ) =
          (fun i => star (⟪(S i * rankOne w * star (S i)) (p y), p x⟫_ℂ)) := by
        funext i
        simp only [clm_mul]
        rw [← star_inner_right (S i), ← star_inner_right (S i), rankOne_inner, rankOne_inner]
        simp [mul_comm]
      rw [heq] at h1
      have hinner : ⟪L (rankOne w) (p x), p y⟫_ℂ = ⟪p x, L (rankOne w) (p y)⟫_ℂ := by
        rw [h1.unique h2c, Complex.star_def, inner_conj_symm]
      calc ⟪T x, y⟫_ℂ = ⟪L (rankOne w) (p x), p y⟫_ℂ := by
            simp only [T, clm_mul]
            rw [← star_inner_right p, hp_proj.1.star_eq]
        _ = ⟪p x, L (rankOne w) (p y)⟫_ℂ := hinner
        _ = ⟪x, T y⟫_ℂ := by
            simp only [T, clm_mul]
            rw [← star_inner_left p, hp_proj.1.star_eq]
    refine ⟨hTsa, fun x => ?_⟩
    change 0 ≤ RCLike.re ⟪T x, x⟫_ℂ
    have h1 := hL_kraus (rankOne w) (p x) (p x)
    have hterm : (fun i => ⟪(S i * rankOne w * star (S i)) (p x), p x⟫_ℂ) =
        (fun i => ((‖⟪w, star (S i) (p x)⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) := by
      funext i
      simp only [clm_mul]
      rw [← star_inner_right (S i), rankOne_inner_self]
    rw [hterm] at h1
    have hre : HasSum (fun i => ‖⟪w, star (S i) (p x)⟫_ℂ‖ ^ 2)
        (RCLike.re ⟪L (rankOne w) (p x), p x⟫_ℂ) := by
      simpa [re_ofReal_sq] using Complex.reCLM.hasSum h1
    have hTeq : ⟪T x, x⟫_ℂ = ⟪L (rankOne w) (p x), p x⟫_ℂ := by
      simp only [T, clm_mul]
      rw [← star_inner_right p, hp_proj.1.star_eq]
    rw [hTeq]
    exact ge_of_tendsto hre (Eventually.of_forall fun F => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨q, hqR, hq_proj, hq_p, hq_ne, hq_low⟩ :=
    spectral_proj_of_pos R hR_wot p T hTR hTp hT_nonneg hT_ne
  set lam : ℝ := ‖T‖ / 2
  have hlam_pos : 0 < lam := by have := norm_pos_iff.mpr hT_ne; positivity
  let 𝒮 : Set (Set (H →L[ℂ] H)) :=
    {ℱ | (∀ e ∈ ℱ, e ∈ R ∧ IsProj e ∧ e ≠ 0 ∧ e * q = e ∧ ‖e w‖ ^ 2 < lam / 4) ∧
         (∀ e₁ ∈ ℱ, ∀ e₂ ∈ ℱ, e₁ ≠ e₂ → e₁ * e₂ = 0)}
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒮, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rcases Set.mem_sUnion.mp he with ⟨s, hs, hes⟩
      exact (hc hs).1 e hes
    · rcases Set.mem_sUnion.mp he₁ with ⟨s₁, hs₁, he₁s⟩
      rcases Set.mem_sUnion.mp he₂ with ⟨s₂, hs₂, he₂s⟩
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hc hs₂).2 e₁ (h12 he₁s) e₂ he₂s hne
      · exact (hc hs₁).2 e₁ he₁s e₂ (h21 he₂s) hne
  obtain ⟨ℱ, hℱ_mem, hℱ_max⟩ := zorn_subset 𝒮 hchain
  obtain ⟨s, hsR, hs_proj, hs_q, hs_sum, hs_e⟩ :=
    sot_sum_orthog_projs R hR_wot q ℱ
      (fun e he => ⟨(hℱ_mem.1 e he).1, (hℱ_mem.1 e he).2.1, (hℱ_mem.1 e he).2.2.2.1⟩)
      hℱ_mem.2
  have hs_eq_q : s = q := by
    by_contra hne
    set r : H →L[ℂ] H := q - s
    have hrR : r ∈ R := R.sub_mem hqR hsR
    obtain ⟨hr_proj, hrq, hrs, hsr⟩ := proj_sub hq_proj hs_proj hs_q
    have hr_ne : r ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0).symm
    have hrp : r * p = r := by dsimp only [r]; rw [← hrq, mul_assoc, hq_p]
    have hhalve : ∀ k : ℕ, ∃ u ∈ R, IsProj u ∧ u ≠ 0 ∧ u * r = u ∧
        ‖u w‖ ^ 2 ≤ ‖r w‖ ^ 2 / (2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => exact ⟨r, hrR, hr_proj, hr_ne, hr_proj.2, by simp⟩
      | succ k ih =>
        rcases ih with ⟨u, huR, hu_proj, hu_ne, hur, hubd⟩
        have hup : u * p = u := by rw [← hur, mul_assoc, hrp]
        obtain ⟨e₁, he₁R, he₁_proj, he₁u, he₁_ne, he₁_ne_u⟩ := hno_min' u huR hu_proj hup hu_ne
        set e₂ : H →L[ℂ] H := u - e₁
        have he₂R : e₂ ∈ R := R.sub_mem huR he₁R
        obtain ⟨he₂_proj, he₂u, he₂e₁, he₁e₂⟩ := proj_sub hu_proj he₁_proj he₁u
        have he₂_ne : e₂ ≠ 0 := fun h0 => he₁_ne_u (sub_eq_zero.mp h0).symm
        have hpyth : ‖e₁ w‖ ^ 2 + ‖e₂ w‖ ^ 2 = ‖u w‖ ^ 2 := by
          have hadd : e₁ w + e₂ w = u w := by simp [e₂]
          have horth : ⟪e₁ w, e₂ w⟫_ℂ = 0 := by
            calc ⟪e₁ w, e₂ w⟫_ℂ = ⟪(star e₂ * e₁) w, w⟫_ℂ := by
                  rw [clm_mul,
                    star_inner_left]
              _ = 0 := by rw [he₂_proj.1.star_eq, he₂e₁]; simp
          rw [← hadd, norm_add_sq (𝕜 := ℂ), horth, map_zero]; ring
        have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ 2 k
        by_cases hle : ‖e₁ w‖ ^ 2 ≤ ‖e₂ w‖ ^ 2
        · refine ⟨e₁, he₁R, he₁_proj, he₁_ne, ?_, ?_⟩
          · rw [← he₁u, mul_assoc, hur]
          · rw [hpow, ← div_div]; linarith
        · refine ⟨e₂, he₂R, he₂_proj, he₂_ne, ?_, ?_⟩
          · dsimp only [e₂]; rw [← he₂u, mul_assoc, hur]
          · rw [hpow, ← div_div]; linarith
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖r w‖ ^ 2 / (2 : ℝ) ^ k < lam / 4 := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
        (show (0 : ℝ) < (lam / 4) / (‖r w‖ ^ 2 + 1) by positivity)
        (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨k, ?_⟩
      rw [one_div, inv_pow] at hk
      have hpos1 : (0 : ℝ) < ‖r w‖ ^ 2 + 1 := by positivity
      rw [lt_div_iff₀ hpos1] at hk
      rw [div_eq_mul_inv]
      nlinarith [sq_nonneg ‖r w‖, inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)]
    obtain ⟨u, huR, hu_proj, hu_ne, hur, hubd⟩ := hhalve k
    have huq : u * q = u := by rw [← hur, mul_assoc, hrq]
    have hus : u * s = 0 := by rw [← hur, mul_assoc, hrs, mul_zero]
    have hu_orth : ∀ e ∈ ℱ, u * e = 0 ∧ e * u = 0 := by
      intro e he
      have h1 : u * e = 0 := by
        calc u * e = u * (s * e) := by rw [proj_comm_of_le (hℱ_mem.1 e he).2.1 hs_proj (hs_e e he)]
          _ = (u * s) * e := (mul_assoc _ _ _).symm
          _ = 0 := by rw [hus, zero_mul]
      have h2 : e * u = 0 := by
        have := congr_arg star h1
        simpa [star_mul, hu_proj.1.star_eq, (hℱ_mem.1 e he).2.1.1.star_eq] using this
      exact ⟨h1, h2⟩
    have hu_not_mem : u ∉ ℱ := fun hum => hu_ne (by rw [← hu_proj.2, (hu_orth u hum).1])
    have hins : insert u ℱ ∈ 𝒮 := by
      refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩
      · rcases Set.mem_insert_iff.mp he with rfl | he'
        · exact ⟨huR, hu_proj, hu_ne, huq, lt_of_le_of_lt hubd hk⟩
        · exact hℱ_mem.1 e he'
      · rcases Set.mem_insert_iff.mp he₁ with rfl | h1 <;>
          rcases Set.mem_insert_iff.mp he₂ with rfl | h2
        · exact absurd rfl hne
        · exact (hu_orth e₂ h2).1
        · exact (hu_orth e₁ h1).2
        · exact hℱ_mem.2 e₁ h1 e₂ h2 hne
    exact hu_not_mem (hℱ_max hins (Set.subset_insert u ℱ) (Set.mem_insert u ℱ))
  have hsum_w : HasSum (fun e : ℱ => e.1 w) (q w) := hs_eq_q ▸ hs_sum w
  have hε : (0 : ℝ) < Real.sqrt (lam / 4) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hsum_w) (Real.sqrt (lam / 4)) hε
  have hFdist := hF F le_rfl
  rw [dist_eq_norm, norm_sub_rev] at hFdist
  set sF : H →L[ℂ] H := ∑ e ∈ F, e.1
  have hsF_R : sF ∈ R := sum_mem fun e _ => (hℱ_mem.1 e.1 e.2).1
  have hsF_proj : IsProj sF :=
    finset_orthog_proj F (fun e => e.1) (fun e _ => (hℱ_mem.1 e.1 e.2).2.1)
      (fun e₁ _ e₂ _ hne => hℱ_mem.2 e₁.1 e₁.2 e₂.1 e₂.2 (Subtype.coe_ne_coe.mpr hne))
  have hsF_q : sF * q = sF := by
    dsimp only [sF]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => (hℱ_mem.1 e.1 e.2).2.2.2.1
  set rF : H →L[ℂ] H := q - sF
  have hrF_R : rF ∈ R := R.sub_mem hqR hsF_R
  obtain ⟨hrF_proj, hrF_q, hrF_sF, hsF_rF⟩ := proj_sub hq_proj hsF_proj hsF_q
  have hrF_w : ‖rF w‖ ^ 2 < lam / 4 := by
    have hrw : rF w = q w - ∑ e ∈ F, e.1 w := by
      simp [rF, sF]
    rw [hrw]
    calc ‖q w - ∑ e ∈ F, e.1 w‖ ^ 2 < (Real.sqrt (lam / 4)) ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg (q w - ∑ e ∈ F, e.1 w)]) hFdist
      _ = lam / 4 := Real.sq_sqrt (by positivity)
  have hrF_orth : ∀ e ∈ F, rF * e.1 = 0 ∧ e.1 * rF = 0 := by
    intro e he
    have he_sF : e.1 * sF = e.1 := by
      dsimp only [sF]; rw [Finset.mul_sum, Finset.sum_eq_single e]
      · exact (hℱ_mem.1 e.1 e.2).2.1.2
      · intro f _ hfe; exact hℱ_mem.2 e.1 e.2 f.1 f.2 (Subtype.coe_ne_coe.mpr (Ne.symm hfe))
      · intro h; exact absurd he h
    have h1 : e.1 * rF = 0 := by
      calc e.1 * rF = (e.1 * sF) * rF := by rw [he_sF]
        _ = e.1 * (sF * rF) := mul_assoc _ _ _
        _ = 0 := by rw [hsF_rF, mul_zero]
    have h2 : rF * e.1 = 0 := by
      have hrF_star : star rF = rF := hrF_proj.1.star_eq
      have := congr_arg star h1
      simpa [star_mul, hrF_star, (hℱ_mem.1 e.1 e.2).2.1.1.star_eq] using this
    exact ⟨h2, h1⟩
  have hqx_sq : ∀ x : H, ‖rF x‖ ^ 2 + ∑ e ∈ F, ‖e.1 x‖ ^ 2 = ‖q x‖ ^ 2 := by
    intro x
    have hqadd : rF x + sF x = q x := by simp [rF]
    have horth_rs : ⟪rF x, sF x⟫_ℂ = 0 := by
      calc ⟪rF x, sF x⟫_ℂ = ⟪(star sF * rF) x, x⟫_ℂ := by
            rw [clm_mul,
              star_inner_left]
        _ = 0 := by rw [hsF_proj.1.star_eq, hsF_rF]; simp
    have hsF_sq : ‖sF x‖ ^ 2 = ∑ e ∈ F, ‖e.1 x‖ ^ 2 := by
      rw [show sF x = ∑ e ∈ F, e.1 x by simp [sF]]
      refine orthog_sum_norm_sq F _ fun e₁ _ e₂ _ hne => ?_
      calc ⟪e₁.1 x, e₂.1 x⟫_ℂ = ⟪(star e₂.1 * e₁.1) x, x⟫_ℂ := by
            rw [clm_mul,
              star_inner_left]
        _ = ⟪(e₂.1 * e₁.1) x, x⟫_ℂ := by rw [(hℱ_mem.1 e₂.1 e₂.2).2.1.1.star_eq]
        _ = 0 := by
            rw [hℱ_mem.2 e₂.1 e₂.2 e₁.1 e₁.2 (Subtype.coe_ne_coe.mpr (Ne.symm hne))]; simp
    rw [← hqadd, norm_add_sq (𝕜 := ℂ), horth_rs, map_zero, hsF_sq]; ring
  let A : H →L[ℂ] H := rF * rankOne w * rF + ∑ e ∈ F, e.1 * rankOne w * e.1
  have hA_norm : ‖A‖ ≤ lam / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound A (by positivity) fun x => ?_
    have horth_Ax : ⟪(rF * rankOne w * rF) x, (∑ e ∈ F, e.1 * rankOne w * e.1) x⟫_ℂ = 0 := by
      rw [clm_sum, inner_sum]
      refine Finset.sum_eq_zero fun e he => ?_
      calc ⟪(rF * rankOne w * rF) x, (e.1 * rankOne w * e.1) x⟫_ℂ
          = ⟪(star e.1 * rF) ((rankOne w * rF) x), (rankOne w * e.1) x⟫_ℂ := by
            simp only [clm_mul,
              star_inner_left]
        _ = 0 := by rw [(hℱ_mem.1 e.1 e.2).2.1.1.star_eq, (hrF_orth e he).2]; simp
    have hsum_Ax : ‖(∑ e ∈ F, e.1 * rankOne w * e.1) x‖ ^ 2 =
        ∑ e ∈ F, ‖(e.1 * rankOne w * e.1) x‖ ^ 2 := by
      rw [clm_sum]
      refine orthog_sum_norm_sq F _ fun e₁ _ e₂ _ hne => ?_
      calc ⟪(e₁.1 * rankOne w * e₁.1) x, (e₂.1 * rankOne w * e₂.1) x⟫_ℂ
          = ⟪(star e₂.1 * e₁.1) ((rankOne w * e₁.1) x), (rankOne w * e₂.1) x⟫_ℂ := by
            simp only [clm_mul,
              star_inner_left]
        _ = 0 := by
            rw [(hℱ_mem.1 e₂.1 e₂.2).2.1.1.star_eq,
              hℱ_mem.2 e₂.1 e₂.2 e₁.1 e₁.2 (Subtype.coe_ne_coe.mpr (Ne.symm hne))]
            simp
    have hAx_sq : ‖A x‖ ^ 2 = ‖(rF * rankOne w * rF) x‖ ^ 2 +
        ∑ e ∈ F, ‖(e.1 * rankOne w * e.1) x‖ ^ 2 := by
      change ‖(rF * rankOne w * rF) x + (∑ e ∈ F, e.1 * rankOne w * e.1) x‖ ^ 2 = _
      rw [norm_add_sq (𝕜 := ℂ), horth_Ax, map_zero, hsum_Ax]; ring
    have hpiece : ∀ (e : H →L[ℂ] H), IsProj e → ‖e w‖ ^ 2 ≤ lam / 4 →
        ‖(e * rankOne w * e) x‖ ^ 2 ≤ (lam / 4) ^ 2 * ‖e x‖ ^ 2 := fun e he hbd => by
      have h1 := proj_rankOne_norm e he w x
      have h2 : ‖e w‖ ^ 2 * ‖e x‖ ≤ (lam / 4) * ‖e x‖ :=
        mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
      have h3 : ‖(e * rankOne w * e) x‖ ≤ (lam / 4) * ‖e x‖ := le_trans h1 h2
      calc ‖(e * rankOne w * e) x‖ ^ 2 ≤ ((lam / 4) * ‖e x‖) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg ((e * rankOne w * e) x), norm_nonneg (e x)]) h3
        _ = (lam / 4) ^ 2 * ‖e x‖ ^ 2 := by ring
    have hsq_bd : ‖A x‖ ^ 2 ≤ ((lam / 4) * ‖x‖) ^ 2 := by
      calc ‖A x‖ ^ 2
          = ‖(rF * rankOne w * rF) x‖ ^ 2 + ∑ e ∈ F, ‖(e.1 * rankOne w * e.1) x‖ ^ 2 := hAx_sq
        _ ≤ (lam / 4) ^ 2 * ‖rF x‖ ^ 2 + ∑ e ∈ F, (lam / 4) ^ 2 * ‖e.1 x‖ ^ 2 := by
            refine add_le_add (hpiece rF hrF_proj hrF_w.le) (Finset.sum_le_sum fun e _ => ?_)
            exact hpiece e.1 (hℱ_mem.1 e.1 e.2).2.1 (hℱ_mem.1 e.1 e.2).2.2.2.2.le
        _ = (lam / 4) ^ 2 * (‖rF x‖ ^ 2 + ∑ e ∈ F, ‖e.1 x‖ ^ 2) := by
            rw [← Finset.mul_sum, ← mul_add]
        _ = (lam / 4) ^ 2 * ‖q x‖ ^ 2 := by rw [hqx_sq]
        _ ≤ (lam / 4) ^ 2 * ‖x‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hqle := proj_norm_le hq_proj x
            nlinarith [norm_nonneg (q x), norm_nonneg x]
        _ = ((lam / 4) * ‖x‖) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq_bd
  have hLA : L A = rF * T * rF + ∑ e ∈ F, e.1 * T * e.1 := by
    have hpinch : ∀ e ∈ R, IsProj e → e * q = e → e * L (rankOne w) * e = e * T * e := by
      intro e _ he_proj heq
      have hep : e * p = e := by rw [← heq, mul_assoc, hq_p]
      have hpe : p * e = e := proj_comm_of_le he_proj hp_proj hep
      simp only [T]
      calc e * L (rankOne w) * e
          = (e * p) * L (rankOne w) * (p * e) := by rw [hep, hpe]
        _ = e * (p * L (rankOne w) * p) * e := by simp only [mul_assoc]
    dsimp only [A]
    rw [hL_add, hL_sum, hL_bimod rF hrF_R rF hrF_R, hpinch rF hrF_R hrF_proj hrF_q]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hL_bimod e.1 (hℱ_mem.1 e.1 e.2).1 e.1 (hℱ_mem.1 e.1 e.2).1,
      hpinch e.1 (hℱ_mem.1 e.1 e.2).1 (hℱ_mem.1 e.1 e.2).2.1 (hℱ_mem.1 e.1 e.2).2.2.2.1]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : H, q x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hq_ne (by ext x; exact hall x)
  let y : H := q x₀
  have hy_ne : y ≠ 0 := hx₀
  have hy_q : q y = y := by
    dsimp only [y]
    rw [← clm_mul, hq_proj.2]
  have hlow_LA : (lam / 2) * ‖y‖ ^ 2 ≤ RCLike.re ⟪L A y, y⟫_ℂ := by
    have hlam4 : lam / 2 = ‖T‖ / 4 := by dsimp only [lam]; ring
    have hterm_re : ∀ (e : H →L[ℂ] H), IsProj e → e * q = e →
        (lam / 2) * ‖e y‖ ^ 2 ≤ RCLike.re ⟪(e * T * e) y, y⟫_ℂ := by
      intro e he_proj heq
      have hqe : q * e = e := proj_comm_of_le he_proj hq_proj heq
      have hqey : q (e y) = e y := by
        rw [← clm_mul, hqe]
      have hinner : ⟪(e * T * e) y, y⟫_ℂ = ⟪T (e y), e y⟫_ℂ := by
        simp only [clm_mul]
        rw [← star_inner_right e, he_proj.1.star_eq]
      rw [hinner, hlam4, ← hqey]
      exact hq_low (e y)
    have hqy : ‖rF y‖ ^ 2 + ∑ e ∈ F, ‖e.1 y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [hqx_sq y, hy_q]
    rw [hLA, clm_add, clm_sum,
      inner_add_left, sum_inner, map_add, map_sum]
    calc (lam / 2) * ‖y‖ ^ 2
        = (lam / 2) * ‖rF y‖ ^ 2 + ∑ e ∈ F, (lam / 2) * ‖e.1 y‖ ^ 2 := by
          rw [← Finset.mul_sum, ← mul_add, hqy]
      _ ≤ RCLike.re ⟪(rF * T * rF) y, y⟫_ℂ + ∑ e ∈ F, RCLike.re ⟪(e.1 * T * e.1) y, y⟫_ℂ :=
          add_le_add (hterm_re rF hrF_proj hrF_q)
            (Finset.sum_le_sum fun e _ =>
              hterm_re e.1 (hℱ_mem.1 e.1 e.2).2.1 (hℱ_mem.1 e.1 e.2).2.2.2.1)
  have hup_LA : RCLike.re ⟪L A y, y⟫_ℂ ≤ (lam / 4) * ‖y‖ ^ 2 := by
    calc RCLike.re ⟪L A y, y⟫_ℂ
        ≤ ‖⟪L A y, y⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖L A y‖ * ‖y‖ := norm_inner_le_norm _ _
      _ ≤ (‖L A‖ * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right ((L A).le_opNorm y) (norm_nonneg _)
      _ ≤ (‖A‖ * ‖y‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hL_contr A) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ ((lam / 4) * ‖y‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA_norm (norm_nonneg _))
            (norm_nonneg _)
      _ = (lam / 4) * ‖y‖ ^ 2 := by ring
  have hy_sq : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy_ne)
  nlinarith

end Helpers

/-! ### Main Proof -/

theorem main_proof : type_of% @OMA.S_mo_299503.main := by
  intro H _ _ _ R L S hR_wot hL_kraus hL_contr hL_idem hL_range p hpR hp_proj hp_ne
  -- Step 1: `L` fixes `R`, commutes with `S_i`, and is an `R`-bimodule map
  have hL_fix : ∀ a ∈ R, L a = a := by
    intro a ha
    have hmem : a ∈ Set.range L := by rw [hL_range]; exact ha
    rcases hmem with ⟨B, rfl⟩
    exact hL_idem B
  have hL_one : L 1 = 1 := hL_fix 1 R.one_mem
  have hL_zero : L 0 = 0 := hL_fix 0 R.zero_mem
  have hL_add : ∀ A B, L (A + B) = L A + L B := by
    intro A B
    refine clm_ext_inner fun x y => ?_
    have h1 := (hL_kraus A x y).add (hL_kraus B x y)
    have h2 := hL_kraus (A + B) x y
    have heq : (fun i => ⟪(S i * (A + B) * star (S i)) x, y⟫_ℂ) =
        (fun i => ⟪(S i * A * star (S i)) x, y⟫_ℂ + ⟪(S i * B * star (S i)) x, y⟫_ℂ) := by
      funext i
      rw [mul_add, add_mul, clm_add, inner_add_left]
    rw [heq] at h2
    simpa [clm_add, inner_add_left] using h2.unique h1
  have hS_comm : ∀ a ∈ R, ∀ i : ℕ, S i * a = a * S i := by
    intro a ha
    have hstar : star a ∈ R := star_mem ha
    have hprod : a * star a ∈ R := R.mul_mem ha hstar
    have hcomm_x : ∀ (x : H) (i : ℕ), star (S i * a - a * S i) x = 0 := by
      intro x
      let D : ℕ → H →L[ℂ] H := fun i => S i * a - a * S i
      have hterm : (fun i => ⟪(S i * (a * star a) * star (S i)) x, x⟫_ℂ -
          ⟪(S i * star a * star (S i)) x, star a x⟫_ℂ -
          ⟪(S i * a * star (S i)) (star a x), x⟫_ℂ +
          ⟪(S i * 1 * star (S i)) (star a x), star a x⟫_ℂ) =
          (fun i => ((‖star (D i) x‖ ^ 2 : ℝ) : ℂ)) := by
        funext i
        symm
        rw [ofReal_norm_sq]
        have h1 : ⟪(star (D i)) x, (star (D i)) x⟫_ℂ = ⟪(D i * star (D i)) x, x⟫_ℂ := by
          rw [clm_mul, star_inner_right]
        rw [h1]
        have hexp : D i * star (D i) =
            S i * (a * star a) * star (S i) - a * (S i * star a * star (S i)) -
            (S i * a * star (S i)) * star a + a * (S i * 1 * star (S i)) * star a := by
          simp only [D, star_sub, star_mul, sub_mul, mul_sub, mul_one, mul_assoc]
          abel
        rw [hexp]
        simp only [clm_add, clm_sub, clm_mul, inner_add_left, inner_sub_left]
        rw [← star_inner_right a ((S i) ((star a) ((star (S i)) x))) x,
          ← star_inner_right a ((S i) ((1 : H →L[ℂ] H) ((star (S i)) ((star a) x)))) x]
      have hsum0 : HasSum (fun i => ((‖star (D i) x‖ ^ 2 : ℝ) : ℂ)) 0 := by
        have hs1 := hL_kraus (a * star a) x x
        have hs2 := hL_kraus (star a) x (star a x)
        have hs3 := hL_kraus a (star a x) x
        have hs4 := hL_kraus 1 (star a x) (star a x)
        have hcomb := ((hs1.sub hs2).sub hs3).add hs4
        have hval : ⟪L (a * star a) x, x⟫_ℂ - ⟪L (star a) x, star a x⟫_ℂ -
            ⟪L a (star a x), x⟫_ℂ + ⟪L 1 (star a x), star a x⟫_ℂ = 0 := by
          rw [hL_fix _ hprod, hL_fix _ hstar, hL_fix _ ha, hL_one]
          simp only [clm_mul, clm_one]
          rw [star_inner_right a (star a x) x]
          ring
        rw [hval, hterm] at hcomb
        exact hcomb
      have hsumR : HasSum (fun i => ‖star (D i) x‖ ^ 2) 0 := by
        simpa [re_ofReal_sq] using Complex.reCLM.hasSum hsum0
      intro i
      have hle : ‖star (D i) x‖ ^ 2 ≤ 0 :=
        le_hasSum hsumR i fun j _ => sq_nonneg _
      have h0 : ‖star (D i) x‖ = 0 := by nlinarith [norm_nonneg (star (D i) x)]
      exact norm_eq_zero.mp h0
    intro i
    have hsd : star (S i * a - a * S i) = 0 := by ext x; exact hcomm_x x i
    have hd : S i * a - a * S i = 0 := by
      have := congr_arg star hsd
      simpa using this
    exact sub_eq_zero.mp hd
  have hL_bimod : ∀ a ∈ R, ∀ b ∈ R, ∀ A : H →L[ℂ] H, L (a * A * b) = a * L A * b := by
    intro a ha b hb A
    refine clm_ext_inner fun x y => ?_
    have h1 := hL_kraus (a * A * b) x y
    have h2 := hL_kraus A (b x) (star a y)
    have heq : (fun i => ⟪(S i * (a * A * b) * star (S i)) x, y⟫_ℂ) =
        (fun i => ⟪(S i * A * star (S i)) (b x), star a y⟫_ℂ) := by
      funext i
      have hSb : b * star (S i) = star (S i) * b := by
        have h := congr_arg star (hS_comm (star b) (star_mem hb) i)
        simpa [star_mul] using h
      calc ⟪(S i * (a * A * b) * star (S i)) x, y⟫_ℂ
          = ⟪(a * (S i * A * star (S i)) * b) x, y⟫_ℂ := by
            congr 2
            calc S i * (a * A * b) * star (S i)
                = (S i * a) * A * (b * star (S i)) := by simp only [mul_assoc]
              _ = (a * S i) * A * (star (S i) * b) := by rw [hS_comm a ha i, hSb]
              _ = a * (S i * A * star (S i)) * b := by simp only [mul_assoc]
        _ = ⟪(S i * A * star (S i)) (b x), star a y⟫_ℂ := by
            simp only [clm_mul,
              star_inner_right]
    rw [heq] at h1
    rw [h1.unique h2]
    simp only [clm_mul,
      star_inner_right]
  -- Step 2: Assume `p` dominates no minimal nonzero projection in `R`; derive `p * L (rankOne w) * p = 0`
  by_contra hno_min
  push Not at hno_min
  have hno_min' : ∀ r ∈ R, IsProj r → r * p = r → r ≠ 0 →
      ∃ e ∈ R, IsProj e ∧ e * r = e ∧ e ≠ 0 ∧ e ≠ r := by
    intro r hrR hr_proj hrp hr_ne
    by_contra hall
    push Not at hall
    exact hno_min r ⟨hrR, hr_proj, hr_ne, fun q hqR hq_proj hqr => by
      by_cases hq0 : q = 0
      · exact Or.inl hq0
      · exact Or.inr (hall q hqR hq_proj hqr hq0)⟩ hrp
  have hrankOne_zero : ∀ w : H, p * L (rankOne w) * p = 0 :=
    rankOne_zero_of_diffuse R L S hR_wot hL_kraus hL_contr hL_range hL_add hL_zero hL_bimod
      p hpR hp_proj hno_min'
  -- Step 3: Plug `w = (S i)^* x` for `x ∈ ran p, x ≠ 0` to contradict `L 1 = 1`
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : H, p x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hp_ne (by ext x; exact hall x)
  let x : H := p x₀
  have hx_ne : x ≠ 0 := hx₀
  have hx_p : p x = x := by
    dsimp only [x]
    rw [← clm_mul, hp_proj.2]
  have hS_zero : ∀ i : ℕ, star (S i) x = 0 := by
    intro i
    let w : H := star (S i) x
    have h0 : ⟪L (rankOne w) x, x⟫_ℂ = 0 := by
      have h := congr_arg (fun B : H →L[ℂ] H => ⟪B x, x⟫_ℂ) (hrankOne_zero w)
      simp only [clm_mul,
        clm_zero, inner_zero_left] at h
      rw [← star_inner_right p, hp_proj.1.star_eq, hx_p] at h
      exact h
    have hsum := hL_kraus (rankOne w) x x
    rw [h0] at hsum
    have hterm : (fun j => ⟪(S j * rankOne w * star (S j)) x, x⟫_ℂ) =
        (fun j => ((‖⟪w, star (S j) x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) := by
      funext j
      simp only [clm_mul]
      rw [← star_inner_right (S j), rankOne_inner_self]
    rw [hterm] at hsum
    have hsumR : HasSum (fun j => ‖⟪w, star (S j) x⟫_ℂ‖ ^ 2) 0 := by
      simpa [re_ofReal_sq] using Complex.reCLM.hasSum hsum
    have hle : ‖⟪w, star (S i) x⟫_ℂ‖ ^ 2 ≤ 0 :=
      le_hasSum hsumR i fun j _ => sq_nonneg _
    have hnorm0 : ‖⟪w, w⟫_ℂ‖ = 0 := by
      have : ‖⟪w, w⟫_ℂ‖ ^ 2 ≤ 0 := hle
      nlinarith [norm_nonneg (⟪w, w⟫_ℂ)]
    exact inner_self_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hL1_sum := hL_kraus 1 x x
  rw [hL_one, clm_one] at hL1_sum
  have hterms0 : (fun i => ⟪(S i * 1 * star (S i)) x, x⟫_ℂ) = fun _ => (0 : ℂ) := by
    funext i
    simp only [mul_one, clm_mul,
      hS_zero i, map_zero, inner_zero_left]
  rw [hterms0] at hL1_sum
  have hxx : ⟪x, x⟫_ℂ = 0 := (hasSum_zero.unique hL1_sum).symm
  exact hx_ne (inner_self_eq_zero.mp hxx)

end OMA.P_mo_299503

theorem OMA.solution : type_of% @OMA.S_mo_299503.main :=
  OMA.P_mo_299503.main_proof
