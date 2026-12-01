import OMAStatements.S_mo_198333

namespace OMA.Mo198333

open MvPolynomial
open scoped Pointwise

abbrev Poly2 := OMA.S_mo_198333.Poly 2

noncomputable def w0 : Fin 2 → ℕ := ![2, 3]

noncomputable def f0 : Fin 2 → Poly2 :=
  ![X 0 ^ 2 * X 1 ^ 2, X 0 ^ 6 + X 1 ^ 4]

noncomputable def d0 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2

lemma f0_0_eq : f0 0 = X 0 ^ 2 * X 1 ^ 2 := rfl

lemma f0_1_eq : f0 1 = X 0 ^ 6 + X 1 ^ 4 := rfl

lemma f0_0_eq_monomial : f0 0 = monomial d0 (1 : ℂ) := by
  simp [f0, d0, X_pow_eq_monomial, monomial_mul]

private lemma weight_w0_eq (d : Fin 2 →₀ ℕ) : Finsupp.weight w0 d = 2 * d 0 + 3 * d 1 := by
  have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hd]
  rw [map_add, Finsupp.weight_apply, Finsupp.sum_single_index (by simp),
    Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp [w0]; ring

lemma d0_weight : Finsupp.weight w0 d0 = 10 := by
  rw [weight_w0_eq]
  simp [d0]

lemma f0_0_hom : IsWeightedHomogeneous w0 (f0 0) 10 := by
  rw [f0_0_eq_monomial]
  exact isWeightedHomogeneous_monomial w0 d0 1 d0_weight

lemma f0_1_hom : IsWeightedHomogeneous w0 (f0 1) 12 := by
  rw [f0_1_eq]
  refine IsWeightedHomogeneous.add ?_ ?_
  · simpa [w0] using (isWeightedHomogeneous_X (R := ℂ) w0 0).pow 6
  · simpa [w0] using (isWeightedHomogeneous_X (R := ℂ) w0 1).pow 4

private lemma coeff_X_pow_mul_zero_of_zero {p : Poly2} {j : Fin 2} {k : ℕ} (hk : 0 < k)
    {d : Fin 2 →₀ ℕ} (hd : d j = 0) : coeff d (X j ^ k * p) = 0 := by
  by_contra hnz
  obtain ⟨a, ha, b, -, hab⟩ :=
    Finset.mem_add.mp (support_mul (X j ^ k) p (mem_support_iff.mpr hnz))
  rw [X_pow_eq_monomial] at ha
  have h1 := support_monomial_subset ha
  rw [Finset.mem_singleton] at h1
  have hle : a j ≤ d j := by rw [← hab]; exact Nat.le_add_right _ _
  rw [h1, Finsupp.single_eq_same, hd] at hle
  omega

private lemma coeff_add_single_mul_X_pow {p : Poly2} {j : Fin 2} {k : ℕ}
    {m : Fin 2 →₀ ℕ} : coeff (m + Finsupp.single j k) (X j ^ k * p) = coeff m p := by
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  have hle : Finsupp.single j k ≤ m + Finsupp.single j k := le_add_self
  rw [if_pos hle, add_tsub_cancel_right, one_mul]

private lemma dvd_X_of_coeff_zero {h : Poly2} {j : Fin 2}
    (hz : ∀ m : Fin 2 →₀ ℕ, m j = 0 → coeff m h = 0) : X j ∣ h := by
  refine ⟨∑ m ∈ h.support, monomial (m - Finsupp.single j 1) (coeff m h), ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [h.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hne0 : m j ≠ 0 := fun h0 => mem_support_iff.mp hm (hz m h0)
  have hm1 : Finsupp.single j 1 ≤ m := by
    intro i
    by_cases hi : i = j
    · subst hi; simp; omega
    · simp [Finsupp.single_eq_of_ne hi]
  rw [← pow_one (X j), X_pow_eq_monomial, monomial_mul, one_mul, add_tsub_cancel_of_le hm1]

private lemma X0_dvd_of_mul_dvd {h q : Poly2}
    (heq : (X 0 ^ 6 + X 1 ^ 4) * h = X 0 * q) : X 0 ∣ h := by
  refine dvd_X_of_coeff_zero fun m hm => ?_
  have h1 : coeff (m + Finsupp.single 1 4) (X 0 * q) = 0 := by
    rw [← pow_one (X 0 : Poly2)]
    refine coeff_X_pow_mul_zero_of_zero (by decide) ?_
    simp [hm]
  have h2 : coeff (m + Finsupp.single 1 4) ((X 0 ^ 6 + X 1 ^ 4) * h) = coeff m h := by
    rw [add_mul, coeff_add, coeff_X_pow_mul_zero_of_zero (by decide) (by simp [hm]), zero_add,
      coeff_add_single_mul_X_pow]
  rw [← h2, heq, h1]

private lemma X1_dvd_of_mul_dvd {h q : Poly2}
    (heq : (X 0 ^ 6 + X 1 ^ 4) * h = X 1 * q) : X 1 ∣ h := by
  refine dvd_X_of_coeff_zero fun m hm => ?_
  have h1 : coeff (m + Finsupp.single 0 6) (X 1 * q) = 0 := by
    rw [← pow_one (X 1 : Poly2)]
    refine coeff_X_pow_mul_zero_of_zero (by decide) ?_
    simp [hm]
  have h2 : coeff (m + Finsupp.single 0 6) ((X 0 ^ 6 + X 1 ^ 4) * h) = coeff m h := by
    rw [add_mul, coeff_add, coeff_add_single_mul_X_pow,
      coeff_X_pow_mul_zero_of_zero (by decide) (by simp [hm]), add_zero]
  rw [← h2, heq, h1]

private lemma f0_dvd_of_mul_dvd {h q : Poly2}
    (heq : f0 1 * h = f0 0 * q) : f0 0 ∣ h := by
  rw [f0_1_eq] at heq
  rw [f0_0_eq] at heq ⊢
  have hx0_ne : (X 0 : Poly2) ≠ 0 := X_ne_zero 0
  have hx1_ne : (X 1 : Poly2) ≠ 0 := X_ne_zero 1
  obtain ⟨h1, rfl⟩ := X0_dvd_of_mul_dvd (q := X 0 * X 1 ^ 2 * q) (by
    rw [heq]; ring)
  have heq1 : (X 0 ^ 6 + X 1 ^ 4) * h1 = X 0 * (X 1 ^ 2 * q) := by
    apply mul_left_cancel₀ hx0_ne
    calc X 0 * ((X 0 ^ 6 + X 1 ^ 4) * h1)
        = (X 0 ^ 6 + X 1 ^ 4) * (X 0 * h1) := by ring
      _ = X 0 ^ 2 * X 1 ^ 2 * q := heq
      _ = X 0 * (X 0 * (X 1 ^ 2 * q)) := by ring
  obtain ⟨h2, rfl⟩ := X0_dvd_of_mul_dvd heq1
  have heq2 : (X 0 ^ 6 + X 1 ^ 4) * h2 = X 1 * (X 1 * q) := by
    apply mul_left_cancel₀ hx0_ne
    calc X 0 * ((X 0 ^ 6 + X 1 ^ 4) * h2)
        = (X 0 ^ 6 + X 1 ^ 4) * (X 0 * h2) := by ring
      _ = X 0 * (X 1 ^ 2 * q) := heq1
      _ = X 0 * (X 1 * (X 1 * q)) := by ring
  obtain ⟨h3, rfl⟩ := X1_dvd_of_mul_dvd heq2
  have heq3 : (X 0 ^ 6 + X 1 ^ 4) * h3 = X 1 * q := by
    apply mul_left_cancel₀ hx1_ne
    calc X 1 * ((X 0 ^ 6 + X 1 ^ 4) * h3)
        = (X 0 ^ 6 + X 1 ^ 4) * (X 1 * h3) := by ring
      _ = X 1 * (X 1 * q) := heq2
  obtain ⟨h4, rfl⟩ := X1_dvd_of_mul_dvd heq3
  refine ⟨h4, by ring⟩

lemma f0_0_ne_zero : f0 0 ≠ 0 := by
  intro h0
  have hc := congrArg (coeff d0) h0
  rw [f0_0_eq_monomial, coeff_monomial, if_pos rfl, coeff_zero] at hc
  exact one_ne_zero hc

lemma f0_isRegular : RingTheory.Sequence.IsRegular Poly2 (List.ofFn f0) := by
  have hlist : List.ofFn f0 = [f0 0, f0 1] := by
    simp [List.ofFn_succ, Fin.succ]
  rw [hlist]
  refine RingTheory.Sequence.IsRegular.cons (fun a b hab => mul_left_cancel₀ f0_0_ne_zero hab) ?_
  refine RingTheory.Sequence.IsRegular.cons ?_ ?_
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hmem : (f0 1 * (a - b) : Poly2) ∈ (f0 0 • (⊤ : Submodule Poly2 Poly2)) := by
      have h0 : Submodule.Quotient.mk (M := Poly2) (p := f0 0 • (⊤ : Submodule Poly2 Poly2))
          (f0 1 * (a - b)) = 0 := by
        rw [mul_sub, Submodule.Quotient.mk_sub]
        exact sub_eq_zero.mpr hxy
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    obtain ⟨q, -, hq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
    obtain ⟨q', hq'⟩ := f0_dvd_of_mul_dvd hq.symm
    have hmem' : a - b ∈ (f0 0 • (⊤ : Submodule Poly2 Poly2)) :=
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨q', trivial, hq'.symm⟩
    exact sub_eq_zero.mp (by
      rw [← Submodule.Quotient.mk_sub]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hmem')
  · have : Nontrivial (QuotSMulTop (f0 1) (QuotSMulTop (f0 0) Poly2)) := by
      refine ⟨⟨Submodule.Quotient.mk (Submodule.Quotient.mk 1), 0, fun h0 => ?_⟩⟩
      have hmem1 : Submodule.Quotient.mk (M := Poly2) (p := f0 0 • (⊤ : Submodule Poly2 Poly2)) 1 ∈
          (f0 1 • (⊤ : Submodule Poly2 (QuotSMulTop (f0 0) Poly2))) :=
        (Submodule.Quotient.mk_eq_zero _).mp h0
      obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem1
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hmem0 : f0 1 * u - 1 ∈ (f0 0 • (⊤ : Submodule Poly2 Poly2)) := by
        refine (Submodule.Quotient.mk_eq_zero _).mp ?_
        rw [Submodule.Quotient.mk_sub]
        exact sub_eq_zero.mpr hy
      obtain ⟨v, -, hv⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem0
      rw [smul_eq_mul] at hv
      have h1 : (1 : Poly2) = f0 1 * u - f0 0 * v := by rw [hv]; ring
      have hc : coeff 0 (1 : Poly2) = coeff 0 (f0 1 * u - f0 0 * v) := congrArg (coeff 0) h1
      rw [coeff_one, if_pos rfl, coeff_sub] at hc
      have hc1 : coeff 0 (f0 1 * u) = 0 := by
        rw [f0_1_eq, add_mul, coeff_add, coeff_X_pow_mul_zero_of_zero (by decide) rfl,
          coeff_X_pow_mul_zero_of_zero (by decide) rfl, add_zero]
      have hc0 : coeff 0 (f0 0 * v) = 0 := by
        rw [f0_0_eq, mul_assoc]
        exact coeff_X_pow_mul_zero_of_zero (by decide) rfl
      rw [hc1, hc0, sub_zero] at hc
      exact one_ne_zero hc
    exact RingTheory.Sequence.IsRegular.nil Poly2 _

lemma mem_I_X0_pow_8 : (X 0 : Poly2) ^ 8 ∈ Ideal.span (Set.range f0) := by
  have h : (X 0 : Poly2) ^ 8 = X 0 ^ 2 * f0 1 - X 1 ^ 2 * f0 0 := by
    rw [f0_0_eq, f0_1_eq]; ring
  rw [h]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))

lemma mem_I_X1_pow_6 : (X 1 : Poly2) ^ 6 ∈ Ideal.span (Set.range f0) := by
  have h : (X 1 : Poly2) ^ 6 = X 1 ^ 2 * f0 1 - X 0 ^ 4 * f0 0 := by
    rw [f0_0_eq, f0_1_eq]; ring
  rw [h]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))

lemma f0_isArtinian : IsArtinianRing (Poly2 ⧸ Ideal.span (Set.range f0)) := by
  classical
  let I := Ideal.span (Set.range f0)
  let B : Finset (Poly2 ⧸ I) :=
    (Finset.range 8 ×ˢ Finset.range 6).image fun p => Ideal.Quotient.mk I (X 0 ^ p.1 * X 1 ^ p.2)
  have hfin : Module.Finite ℂ (Poly2 ⧸ I) := by
    rw [Module.finite_def]
    refine ⟨B, eq_top_iff.mpr fun x _ => ?_⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hp_eq : (Ideal.Quotient.mk I p : Poly2 ⧸ I) =
        ∑ m ∈ p.support, Ideal.Quotient.mk I (monomial m (coeff m p)) := by
      rw [← map_sum, ← p.as_sum]
    rw [hp_eq]
    refine Submodule.sum_mem _ fun m _ => ?_
    have hmon : monomial m (coeff m p) = coeff m p • (X 0 ^ m 0 * X 1 ^ m 1 : Poly2) := by
      have hsum : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) = m := by
        ext i; fin_cases i <;> simp
      rw [smul_eq_C_mul, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, C_mul_monomial,
        one_mul, mul_one, hsum]
    have hmk_smul : Ideal.Quotient.mk I (coeff m p • (X 0 ^ m 0 * X 1 ^ m 1 : Poly2)) =
        coeff m p • Ideal.Quotient.mk I (X 0 ^ m 0 * X 1 ^ m 1 : Poly2) :=
      map_smul (Ideal.Quotient.mkₐ ℂ I) (coeff m p) (X 0 ^ m 0 * X 1 ^ m 1 : Poly2)
    rw [hmon, hmk_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases ha : m 0 < 8
    · by_cases hb : m 1 < 6
      · refine Submodule.subset_span ?_
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(m 0, m 1),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩, rfl⟩)
      · have hb' : 6 ≤ m 1 := le_of_not_gt hb
        have hzero : Ideal.Quotient.mk I (X 0 ^ m 0 * X 1 ^ m 1 : Poly2) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem]
          rw [show m 1 = (m 1 - 6) + 6 by omega, pow_add]
          exact Ideal.mul_mem_left I _ (Ideal.mul_mem_left I _ mem_I_X1_pow_6)
        rw [hzero]
        exact Submodule.zero_mem _
    · have ha' : 8 ≤ m 0 := le_of_not_gt ha
      have hzero : Ideal.Quotient.mk I (X 0 ^ m 0 * X 1 ^ m 1 : Poly2) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        rw [show m 0 = (m 0 - 8) + 8 by omega, pow_add, mul_assoc]
        exact Ideal.mul_mem_left I _ (Ideal.mul_mem_right _ I mem_I_X0_pow_8)
      rw [hzero]
      exact Submodule.zero_mem _
  exact IsArtinianRing.of_finite ℂ (Poly2 ⧸ I)

private lemma weight_w0_eq_dup (d : Fin 2 →₀ ℕ) : Finsupp.weight w0 d = 2 * d 0 + 3 * d 1 :=
  weight_w0_eq d

private lemma mem_I_coeff_weight {q : Poly2} (hq : q ∈ Ideal.span (Set.range f0))
    {d : Fin 2 →₀ ℕ} (hd : coeff d q ≠ 0) :
    10 ≤ Finsupp.weight w0 d ∧ (Finsupp.weight w0 d = 10 → d = d0) := by
  have hrange : Set.range f0 = {f0 0, f0 1} := by
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  rw [hrange, Ideal.mem_span_pair] at hq
  obtain ⟨u, v, rfl⟩ := hq
  rw [coeff_add] at hd
  have hu_or_hv : coeff d (u * f0 0) ≠ 0 ∨ coeff d (v * f0 1) ≠ 0 := by
    by_contra! h
    exact hd (by simp [h.1, h.2])
  have hv_bd : ∀ {e}, coeff e (v * f0 1) ≠ 0 → 12 ≤ Finsupp.weight w0 e := by
    intro e he
    obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul v (f0 1) (mem_support_iff.mpr he))
    have hwb : Finsupp.weight w0 b = 12 := f0_1_hom (mem_support_iff.mp hb)
    rw [map_add, hwb]
    omega
  have hu_bd : ∀ {e}, coeff e (u * f0 0) ≠ 0 →
      10 ≤ Finsupp.weight w0 e ∧ (Finsupp.weight w0 e = 10 → e = d0) := by
    intro e he
    rw [f0_0_eq_monomial, mul_comm, coeff_monomial_mul'] at he
    split_ifs at he with hle
    · have hwe : Finsupp.weight w0 e = 10 + Finsupp.weight w0 (e - d0) := by
        have hadd : d0 + (e - d0) = e := add_tsub_cancel_of_le hle
        conv_lhs => rw [← hadd]
        rw [map_add, d0_weight]
      refine ⟨by omega, fun hw10 => ?_⟩
      have hw0 : Finsupp.weight w0 (e - d0) = 0 := by omega
      rw [weight_w0_eq] at hw0
      simp only [Finsupp.coe_tsub, Pi.sub_apply] at hw0
      have hzero : e - d0 = 0 := by
        ext i; fin_cases i <;> simp <;> omega
      have hadd : d0 + (e - d0) = e := add_tsub_cancel_of_le hle
      rw [← hadd, hzero, add_zero]
    · exact absurd rfl he
  rcases hu_or_hv with hu | hv
  · exact hu_bd hu
  · have h12 := hv_bd hv
    exact ⟨by omega, fun h10 => by omega⟩

private lemma weight_eq_two_imp {d : Fin 2 →₀ ℕ} (h : Finsupp.weight w0 d = 2) :
    d = Finsupp.single 0 1 := by
  rw [weight_w0_eq] at h
  ext i
  fin_cases i <;> simp <;> omega

private lemma weight_eq_three_imp {d : Fin 2 →₀ ℕ} (h : Finsupp.weight w0 d = 3) :
    d = Finsupp.single 1 1 := by
  rw [weight_w0_eq] at h
  ext i
  fin_cases i <;> simp <;> omega

lemma not_presentation : ¬ OMA.S_mo_198333.Presentation w0 (Ideal.span (Set.range f0)) := by
  rintro ⟨φ, g, hsurj, hhom, hker, hg⟩
  let I := Ideal.span (Set.range f0)
  obtain ⟨p0, hp0_hom, hp0_eq⟩ := hhom 0
  obtain ⟨p1, hp1_hom, hp1_eq⟩ := hhom 1
  have hp0_w : w0 0 = 2 := rfl
  have hp1_w : w0 1 = 3 := rfl
  rw [hp0_w] at hp0_hom
  rw [hp1_w] at hp1_hom
  have hp0_mon : p0 = C (coeff (Finsupp.single 0 1) p0) * X 0 := by
    have hm := hp0_hom.eq_monomial_of_unique_weight (fun d hd => weight_eq_two_imp hd)
    conv_lhs => rw [hm]
    rw [← pow_one (X 0), X_pow_eq_monomial, C_mul_monomial, mul_one]
  have hp1_mon : p1 = C (coeff (Finsupp.single 1 1) p1) * X 1 := by
    have hm := hp1_hom.eq_monomial_of_unique_weight (fun d hd => weight_eq_three_imp hd)
    conv_lhs => rw [hm]
    rw [← pow_one (X 1), X_pow_eq_monomial, C_mul_monomial, mul_one]
  let a : ℂ := coeff (Finsupp.single 0 1) p0
  let b : ℂ := coeff (Finsupp.single 1 1) p1
  let ψ : Poly2 →ₐ[ℂ] Poly2 := aeval ![C a * X 0, C b * X 1]
  have hphi_eq : ∀ h : Poly2, φ h = Ideal.Quotient.mk I (ψ h) := by
    intro h
    induction h using MvPolynomial.induction_on with
    | C c =>
      rw [← algebraMap_eq, AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ Poly2 (Poly2 ⧸ I),
        Ideal.Quotient.algebraMap_eq, algebraMap_eq]
      simp [ψ]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
      match j with
      | ⟨0, _⟩ =>
        change φ (p * X 0) = Ideal.Quotient.mk I (ψ (p * X 0))
        simp only [map_mul, hp, ψ, aeval_X, Matrix.cons_val_zero]
        rw [hp0_eq, hp0_mon]
        rfl
      | ⟨1, _⟩ =>
        change φ (p * X 1) = Ideal.Quotient.mk I (ψ (p * X 1))
        simp only [map_mul, hp, ψ, aeval_X, Matrix.cons_val_one]
        rw [hp1_eq, hp1_mon]
        rfl
  have ha_ne : a ≠ 0 := by
    intro ha0
    obtain ⟨h, hh⟩ := hsurj (Ideal.Quotient.mk I (X 0))
    rw [hphi_eq h, Ideal.Quotient.eq] at hh
    have hdiff : ψ h - X 0 ∈ I := hh
    have hcoeff_psi : coeff (Finsupp.single (0 : Fin 2) 1) (ψ h) = 0 := by
      have h0 : ∀ q : Poly2,
          coeff (Finsupp.single (0 : Fin 2) 1) (aeval (R := ℂ) ![0, C b * X 1] q) = 0 := by
        intro q
        induction q using MvPolynomial.induction_on' with
        | monomial d c =>
          rw [aeval_monomial, algebraMap_eq]
          simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          by_cases hd0 : d 0 = 0
          · rw [hd0, pow_zero, one_mul, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
              X_pow_eq_monomial, C_mul_monomial, coeff_monomial]
            split_ifs with heq
            · exfalso
              have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
              simp at h0
            · rfl
          · rw [zero_pow hd0, zero_mul, mul_zero, coeff_zero]
        | add p q hp hq => rw [map_add, coeff_add, hp, hq, add_zero]
      have hpsi_eq : ψ h = aeval (R := ℂ) ![0, C b * X 1] h := by
        simp [ψ, ha0]
      rw [hpsi_eq]
      exact h0 h
    have hne0 : coeff (Finsupp.single (0 : Fin 2) 1) (ψ h - X 0) ≠ 0 := by
      rw [coeff_sub, hcoeff_psi, coeff_X, if_pos rfl, zero_sub]
      exact neg_ne_zero.mpr one_ne_zero
    have hw := (mem_I_coeff_weight hdiff hne0).1
    have hw2 : Finsupp.weight w0 (Finsupp.single (0 : Fin 2) 1) = 2 := by
      simp [w0, Finsupp.weight_apply]
    omega
  have hb_ne : b ≠ 0 := by
    intro hb0
    obtain ⟨h, hh⟩ := hsurj (Ideal.Quotient.mk I (X 1))
    rw [hphi_eq h, Ideal.Quotient.eq] at hh
    have hdiff : ψ h - X 1 ∈ I := hh
    have hcoeff_psi : coeff (Finsupp.single (1 : Fin 2) 1) (ψ h) = 0 := by
      have h0 : ∀ q : Poly2,
          coeff (Finsupp.single (1 : Fin 2) 1) (aeval (R := ℂ) ![C a * X 0, 0] q) = 0 := by
        intro q
        induction q using MvPolynomial.induction_on' with
        | monomial d c =>
          rw [aeval_monomial, algebraMap_eq]
          simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          by_cases hd1 : d 1 = 0
          · rw [hd1, pow_zero, mul_one, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
              X_pow_eq_monomial, C_mul_monomial, coeff_monomial]
            split_ifs with heq
            · exfalso
              have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
              simp at h1
            · rfl
          · rw [zero_pow hd1, mul_zero, mul_zero, coeff_zero]
        | add p q hp hq => rw [map_add, coeff_add, hp, hq, add_zero]
      have hpsi_eq : ψ h = aeval (R := ℂ) ![C a * X 0, 0] h := by
        simp [ψ, hb0]
      rw [hpsi_eq]
      exact h0 h
    have hne0 : coeff (Finsupp.single (1 : Fin 2) 1) (ψ h - X 1) ≠ 0 := by
      rw [coeff_sub, hcoeff_psi, coeff_X, if_pos rfl, zero_sub]
      exact neg_ne_zero.mpr one_ne_zero
    have hw := (mem_I_coeff_weight hdiff hne0).1
    have hw3 : Finsupp.weight w0 (Finsupp.single (1 : Fin 2) 1) = 3 := by
      simp [w0, Finsupp.weight_apply]
    omega
  have hcoeff_psi : ∀ (h : Poly2) (d : Fin 2 →₀ ℕ),
      coeff d (ψ h) = a ^ d 0 * b ^ d 1 * coeff d h := by
    intro h d
    induction h using MvPolynomial.induction_on' with
    | monomial e c =>
      rw [aeval_monomial, algebraMap_eq]
      simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, ← C_pow]
      have hmon : C c * (C (a ^ e 0) * X 0 ^ e 0 * (C (b ^ e 1) * X 1 ^ e 1)) =
          monomial e (a ^ e 0 * b ^ e 1 * c) := by
        have hsum : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single (1 : Fin 2) (e 1) = e := by
          ext i; fin_cases i <;> simp
        rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, mul_one, C_mul_monomial, mul_one,
          monomial_mul, C_mul_monomial, hsum]
        congr 1
        ring
      rw [hmon, coeff_monomial, coeff_monomial]
      split_ifs with heq
      · subst heq; ring
      · ring
    | add p q hp hq =>
      simp only [map_add, coeff_add, hp, hq]
      ring
  have hg_wt : ∀ i : Fin 2, ∀ m : Fin 2 →₀ ℕ, coeff m (g i) ≠ 0 → 11 ≤ Finsupp.weight w0 m := by
    intro i
    obtain ⟨⟨d, hgi_hom⟩, j, k, r, hgi_eq, hr⟩ := hg i
    have hgi_ker : g i ∈ RingHom.ker φ.toRingHom := by
      rw [hker]
      exact Ideal.subset_span ⟨i, rfl⟩
    have hpsi_mem : ψ (g i) ∈ I := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hphi_eq,
        Ideal.Quotient.eq_zero_iff_mem] at hgi_ker
      exact hgi_ker
    have hcoeff_jk : coeff (Finsupp.single j k) (g i) = 1 := by
      rw [hgi_eq, coeff_add, X_pow_eq_monomial, coeff_monomial, if_pos rfl]
      have hnr : coeff (Finsupp.single j k) r = 0 := by
        by_contra hne
        have hlt := hr _ (mem_support_iff.mpr hne)
        simp at hlt
      rw [hnr, add_zero]
    have hpsi_ne : coeff (Finsupp.single j k) (ψ (g i)) ≠ 0 := by
      rw [hcoeff_psi, hcoeff_jk, mul_one]
      exact mul_ne_zero (pow_ne_zero _ ha_ne) (pow_ne_zero _ hb_ne)
    obtain ⟨hge10, hne10⟩ := mem_I_coeff_weight hpsi_mem hpsi_ne
    have hne_d0 : Finsupp.single j k ≠ d0 := by
      intro heq
      fin_cases j
      · have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp [d0] at h1
      · have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        simp [d0] at h0
    have hge11 : 11 ≤ Finsupp.weight w0 (Finsupp.single j k) := by
      by_contra! hlt
      exact hne_d0 (hne10 (by omega))
    have hd_eq : Finsupp.weight w0 (Finsupp.single j k) = d :=
      hgi_hom (by rw [hcoeff_jk]; exact one_ne_zero)
    intro m hm
    rw [hgi_hom hm, ← hd_eq]
    exact hge11
  have hker_wt : ∀ q ∈ Ideal.span (Set.range g), ∀ m : Fin 2 →₀ ℕ,
      coeff m q ≠ 0 → 11 ≤ Finsupp.weight w0 m := by
    intro q hq
    have hrange : Set.range g = {g 0, g 1} := by
      ext x; simp [Fin.exists_fin_two, eq_comm]
    rw [hrange, Ideal.mem_span_pair] at hq
    obtain ⟨u, v, rfl⟩ := hq
    intro m hm
    rw [coeff_add] at hm
    have h_or : coeff m (u * g 0) ≠ 0 ∨ coeff m (v * g 1) ≠ 0 := by
      by_contra! h; exact hm (by simp [h.1, h.2])
    rcases h_or with hu | hv
    · obtain ⟨a', -, b', hb', rfl⟩ := Finset.mem_add.mp (support_mul u (g 0) (mem_support_iff.mpr hu))
      have hb' := hg_wt 0 b' (mem_support_iff.mp hb')
      rw [map_add]
      omega
    · obtain ⟨a', -, b', hb', rfl⟩ := Finset.mem_add.mp (support_mul v (g 1) (mem_support_iff.mpr hv))
      have hb' := hg_wt 1 b' (mem_support_iff.mp hb')
      rw [map_add]
      omega
  have hf0_ker : f0 0 ∈ RingHom.ker φ.toRingHom := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hphi_eq,
      Ideal.Quotient.eq_zero_iff_mem]
    have hpsi_f0 : ψ (f0 0) = C (a ^ 2 * b ^ 2) * f0 0 := by
      rw [f0_0_eq]
      simp only [ψ, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hpsi_f0]
    exact Ideal.mul_mem_left I _ (Ideal.subset_span ⟨0, rfl⟩)
  rw [hker] at hf0_ker
  have hd0_ne : coeff d0 (f0 0) ≠ 0 := by
    rw [f0_0_eq_monomial, coeff_monomial, if_pos rfl]
    exact one_ne_zero
  have h11 := hker_wt (f0 0) hf0_ker d0 hd0_ne
  rw [d0_weight] at h11
  omega

end OMA.Mo198333

theorem OMA.solution : type_of% @OMA.S_mo_198333.main := by
  intro h
  have := h 2 OMA.Mo198333.w0 OMA.Mo198333.f0
    (fun j => by fin_cases j <;> decide)
    (fun i => by fin_cases i; exact ⟨10, OMA.Mo198333.f0_0_hom⟩; exact ⟨12, OMA.Mo198333.f0_1_hom⟩)
    OMA.Mo198333.f0_isRegular
    OMA.Mo198333.f0_isArtinian
  exact OMA.Mo198333.not_presentation this
