import OMAStatements.S_mo_43826
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Polynomial.Basic

private lemma coeff_poly_coe {R : Type*} [Semiring R] (p : Polynomial R) (n : ℕ) :
    PowerSeries.coeff n (p : PowerSeries R) = p.coeff n :=
  Polynomial.coeff_coe p n

private lemma powerSeries_inv_congr {k : Type*} [Field k] (N : ℕ) (φ ψ : PowerSeries k)
    (_h0 : PowerSeries.constantCoeff φ ≠ 0)
    (h : ∀ j ≤ N, PowerSeries.coeff j φ = PowerSeries.coeff j ψ) :
    ∀ j ≤ N, PowerSeries.coeff j φ⁻¹ = PowerSeries.coeff j ψ⁻¹ := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rw [PowerSeries.coeff_inv, PowerSeries.coeff_inv]
    have hc : PowerSeries.constantCoeff φ = PowerSeries.constantCoeff ψ := by
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h 0 (Nat.zero_le N)
    by_cases hj0 : j = 0
    · simp [hj0, hc]
    · simp only [hj0, ↓reduceIte, hc]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      split_ifs with hx2
      · have hsum : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
        rw [h x.1 (by omega), ih x.2 hx2 (by omega)]
      · rfl

private lemma trunc_series_coeff_eq (a f : Polynomial (ZMod 2))
    (hf0 : f.reverse.coeff 0 ≠ 0) :
    ∀ i ≤ a.natDegree,
      PowerSeries.coeff i
          (PowerSeries.C (f.natDegree : ZMod 2) -
            PowerSeries.X * (f.reverse.derivative : PowerSeries (ZMod 2)) *
              (f.reverse : PowerSeries (ZMod 2))⁻¹) =
        PowerSeries.coeff i
          (PowerSeries.C (f.natDegree : ZMod 2) -
            PowerSeries.X *
                ((PowerSeries.trunc (a.natDegree + 1)
                    (f.reverse : PowerSeries (ZMod 2))).derivative : PowerSeries (ZMod 2)) *
              ((PowerSeries.trunc (a.natDegree + 1)
                  (f.reverse : PowerSeries (ZMod 2)) : Polynomial (ZMod 2)) :
                PowerSeries (ZMod 2))⁻¹) := by
  let r0 : Polynomial (ZMod 2) := f.reverse
  let r1 : Polynomial (ZMod 2) := PowerSeries.trunc (a.natDegree + 1) (r0 : PowerSeries (ZMod 2))
  have hr_eq : ∀ j ≤ a.natDegree,
      PowerSeries.coeff j (r0 : PowerSeries (ZMod 2)) =
        PowerSeries.coeff j (r1 : PowerSeries (ZMod 2)) := by
    intro j hj
    rw [coeff_poly_coe, coeff_poly_coe]
    dsimp [r1]
    rw [PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_of_le hj), coeff_poly_coe]
  have hr0_const : PowerSeries.constantCoeff (r0 : PowerSeries (ZMod 2)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_poly_coe]
    exact hf0
  have hinv_eq : ∀ j ≤ a.natDegree,
      PowerSeries.coeff j (r0 : PowerSeries (ZMod 2))⁻¹ =
        PowerSeries.coeff j (r1 : PowerSeries (ZMod 2))⁻¹ :=
    powerSeries_inv_congr a.natDegree _ _ hr0_const hr_eq
  have hderiv_eq : ∀ j ≤ a.natDegree,
      PowerSeries.coeff j (PowerSeries.X * (r0.derivative : PowerSeries (ZMod 2))) =
        PowerSeries.coeff j (PowerSeries.X * (r1.derivative : PowerSeries (ZMod 2))) := by
    intro j hj
    cases j with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_poly_coe, coeff_poly_coe,
        Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      have h1 := hr_eq (m + 1) hj
      rw [coeff_poly_coe, coeff_poly_coe] at h1
      rw [h1]
  intro i hi
  simp only [map_sub]
  congr 1
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum : x.1 + x.2 = i := Finset.mem_antidiagonal.mp hx
  rw [hderiv_eq x.1 (by omega), hinv_eq x.2 (by omega)]

private lemma coeff_inv_one_sub_C_mul_X {E : Type*} [Field E] (α : E) (i : ℕ) :
    PowerSeries.coeff i (1 - PowerSeries.C α * PowerSeries.X)⁻¹ = α ^ i := by
  let geom : PowerSeries E := PowerSeries.mk fun n => α ^ n
  have hmul : (1 - PowerSeries.C α * PowerSeries.X) * geom = 1 := by
    ext n
    cases n with
    | zero =>
      simp [geom]
    | succ m =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m),
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp [geom, pow_succ']
  have h0_cancel : (1 - PowerSeries.C α * PowerSeries.X)⁻¹ * (1 - PowerSeries.C α * PowerSeries.X) = 1 := by
    have hc : PowerSeries.constantCoeff (1 - PowerSeries.C α * PowerSeries.X) ≠ 0 := by
      simp
    rw [mul_comm]
    exact PowerSeries.mul_inv_cancel _ hc
  calc PowerSeries.coeff i (1 - PowerSeries.C α * PowerSeries.X)⁻¹
      = PowerSeries.coeff i ((1 - PowerSeries.C α * PowerSeries.X)⁻¹ *
          ((1 - PowerSeries.C α * PowerSeries.X) * geom)) := by rw [hmul, mul_one]
    _ = PowerSeries.coeff i (((1 - PowerSeries.C α * PowerSeries.X)⁻¹ *
          (1 - PowerSeries.C α * PowerSeries.X)) * geom) := by rw [mul_assoc]
    _ = PowerSeries.coeff i geom := by rw [h0_cancel, one_mul]
    _ = α ^ i := by simp [geom]

private lemma logDeriv_prod_linear {E : Type*} [Field E] (R : Multiset E) :
    PowerSeries.C (R.card : E) -
        PowerSeries.X *
            (((Multiset.map (fun α => 1 - Polynomial.C α * Polynomial.X) R).prod.derivative :
                Polynomial E) :
              PowerSeries E) *
          (((Multiset.map (fun α => 1 - Polynomial.C α * Polynomial.X) R).prod : Polynomial E) :
            PowerSeries E)⁻¹ =
      (Multiset.map (fun α => (1 - PowerSeries.C α * PowerSeries.X)⁻¹) R).sum := by
  induction R using Multiset.induction_on with
  | empty =>
    simp
  | cons α R ih =>
    let L : Polynomial E := 1 - Polynomial.C α * Polynomial.X
    let Q : Polynomial E := (Multiset.map (fun β => 1 - Polynomial.C β * Polynomial.X) R).prod
    have hL0 : PowerSeries.constantCoeff (L : PowerSeries E) = 1 := by
      simp [L, ← PowerSeries.coeff_zero_eq_constantCoeff]
    have hQ0 : PowerSeries.constantCoeff (Q : PowerSeries E) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_poly_coe]
      dsimp [Q]
      clear ih
      induction R using Multiset.induction_on with
      | empty => simp
      | cons β R' ih' =>
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_coeff_zero]
        simp [ih']
    have hL_inv : (L : PowerSeries E) * (L : PowerSeries E)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by rw [hL0]; exact one_ne_zero)
    have hQ_inv : (Q : PowerSeries E) * (Q : PowerSeries E)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by rw [hQ0]; exact one_ne_zero)
    have hLQ0 : PowerSeries.constantCoeff ((L : PowerSeries E) * (Q : PowerSeries E)) = 1 := by
      rw [map_mul, hL0, hQ0, mul_one]
    have hLQ_cancel : ((L : PowerSeries E) * (Q : PowerSeries E))⁻¹ *
        ((L : PowerSeries E) * (Q : PowerSeries E)) = 1 := by
      rw [mul_comm]
      exact PowerSeries.mul_inv_cancel _ (by rw [hLQ0]; exact one_ne_zero)
    have hLQ_inv : ((L : PowerSeries E) * (Q : PowerSeries E))⁻¹ =
        (L : PowerSeries E)⁻¹ * (Q : PowerSeries E)⁻¹ := by
      have hmul : ((L : PowerSeries E) * (Q : PowerSeries E)) *
          ((L : PowerSeries E)⁻¹ * (Q : PowerSeries E)⁻¹) = 1 := by
        calc ((L : PowerSeries E) * (Q : PowerSeries E)) *
              ((L : PowerSeries E)⁻¹ * (Q : PowerSeries E)⁻¹)
            = ((L : PowerSeries E) * (L : PowerSeries E)⁻¹) *
                ((Q : PowerSeries E) * (Q : PowerSeries E)⁻¹) := by ring
          _ = 1 * 1 := by rw [hL_inv, hQ_inv]
          _ = 1 := one_mul 1
      calc ((L : PowerSeries E) * (Q : PowerSeries E))⁻¹
          = ((L : PowerSeries E) * (Q : PowerSeries E))⁻¹ *
              (((L : PowerSeries E) * (Q : PowerSeries E)) *
                ((L : PowerSeries E)⁻¹ * (Q : PowerSeries E)⁻¹)) := by rw [hmul, mul_one]
        _ = (((L : PowerSeries E) * (Q : PowerSeries E))⁻¹ *
              ((L : PowerSeries E) * (Q : PowerSeries E))) *
              ((L : PowerSeries E)⁻¹ * (Q : PowerSeries E)⁻¹) := by ring
        _ = (L : PowerSeries E)⁻¹ * (Q : PowerSeries E)⁻¹ := by rw [hLQ_cancel, one_mul]
    have hprod_eq : (Multiset.map (fun β => 1 - Polynomial.C β * Polynomial.X) (α ::ₘ R)).prod =
        L * Q := by
      rw [Multiset.map_cons, Multiset.prod_cons]
    have hL_term : 1 - PowerSeries.X * (L.derivative : PowerSeries E) * (L : PowerSeries E)⁻¹ =
        (1 - PowerSeries.C α * PowerSeries.X)⁻¹ := by
      have hLd : (L.derivative : PowerSeries E) = -PowerSeries.C α := by
        dsimp [L]
        simp [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X]
      have hL_coe : (L : PowerSeries E) = 1 - PowerSeries.C α * PowerSeries.X := by
        dsimp [L]
        simp
      rw [hLd, hL_coe]
      have h1 : (1 - PowerSeries.C α * PowerSeries.X) *
          (1 - PowerSeries.C α * PowerSeries.X)⁻¹ = 1 := by
        rw [← hL_coe]; exact hL_inv
      calc 1 - PowerSeries.X * (-PowerSeries.C α) * (1 - PowerSeries.C α * PowerSeries.X)⁻¹
          = ((1 - PowerSeries.C α * PowerSeries.X) + PowerSeries.C α * PowerSeries.X) *
              (1 - PowerSeries.C α * PowerSeries.X)⁻¹ := by
            rw [add_mul, h1]; ring
        _ = 1 * (1 - PowerSeries.C α * PowerSeries.X)⁻¹ := by ring_nf
        _ = (1 - PowerSeries.C α * PowerSeries.X)⁻¹ := one_mul _
    conv_rhs => rw [Multiset.map_cons, Multiset.sum_cons]
    rw [← ih, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, map_add, map_one, hprod_eq, Polynomial.derivative_mul]
    push_cast
    rw [hLQ_inv]
    calc PowerSeries.C (R.card : E) + 1 -
          PowerSeries.X * ((L.derivative : PowerSeries E) * (Q : PowerSeries E) +
            (L : PowerSeries E) * (Q.derivative : PowerSeries E)) *
          ((L : PowerSeries E)⁻¹ * (Q : PowerSeries E)⁻¹)
        = (1 - PowerSeries.X * (L.derivative : PowerSeries E) * (L : PowerSeries E)⁻¹ *
            ((Q : PowerSeries E) * (Q : PowerSeries E)⁻¹)) +
          (PowerSeries.C (R.card : E) - PowerSeries.X * (Q.derivative : PowerSeries E) *
            (Q : PowerSeries E)⁻¹ * ((L : PowerSeries E) * (L : PowerSeries E)⁻¹)) := by ring
      _ = (1 - PowerSeries.X * (L.derivative : PowerSeries E) * (L : PowerSeries E)⁻¹) +
          (PowerSeries.C (R.card : E) - PowerSeries.X * (Q.derivative : PowerSeries E) *
            (Q : PowerSeries E)⁻¹) := by rw [hQ_inv, hL_inv, mul_one, mul_one]
      _ = (1 - PowerSeries.C α * PowerSeries.X)⁻¹ +
          (PowerSeries.C (R.card : E) - PowerSeries.X * (Q.derivative : PowerSeries E) *
            (Q : PowerSeries E)⁻¹) := by rw [hL_term]

private lemma reverse_prod_X_sub_C {E : Type*} [Field E] (R : Multiset E) :
    (Multiset.map (fun α => Polynomial.X - Polynomial.C α) R).prod.reverse =
      (Multiset.map (fun α => 1 - Polynomial.C α * Polynomial.X) R).prod := by
  induction R using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    ext i
    rcases i with _ | i <;> simp [Polynomial.coeff_reverse, Polynomial.revAt, Polynomial.coeff_one]
  | cons α R ih =>
    have hmon1 : (Polynomial.X - Polynomial.C α).Monic := Polynomial.monic_X_sub_C α
    have hmon2 : (Multiset.map (fun β => Polynomial.X - Polynomial.C β) R).prod.Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ fun β _ => Polynomial.monic_X_sub_C β
    have hne : (Polynomial.X - Polynomial.C α).leadingCoeff *
        (Multiset.map (fun β => Polynomial.X - Polynomial.C β) R).prod.leadingCoeff ≠ 0 := by
      rw [hmon1.leadingCoeff, hmon2.leadingCoeff, mul_one]
      exact one_ne_zero
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul hne, ih,
      Multiset.map_cons, Multiset.prod_cons]
    congr 1
    ext i
    rcases i with _ | _ | i <;>
      simp [Polynomial.coeff_reverse, Polynomial.revAt, Polynomial.coeff_one, Polynomial.coeff_X]

private lemma trace_pow_eq (E : Type*) [Field E] [IsAlgClosed E] [Algebra (ZMod 2) E]
    (f : Polynomial (ZMod 2)) (hf_irred : Irreducible f) (hf_monic : f.Monic)
    (hf_rev0 : f.reverse.coeff 0 ≠ 0) [Fact (Irreducible f)]
    [FiniteDimensional (ZMod 2) (AdjoinRoot f)] [Algebra.IsSeparable (ZMod 2) (AdjoinRoot f)]
    (i : ℕ) :
    Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.mk f (Polynomial.X ^ i)) =
      PowerSeries.coeff i
        (PowerSeries.C (f.natDegree : ZMod 2) -
          PowerSeries.X * (f.reverse.derivative : PowerSeries (ZMod 2)) *
            (f.reverse : PowerSeries (ZMod 2))⁻¹) := by
  let ι : ZMod 2 →+* E := algebraMap (ZMod 2) E
  let pb : PowerBasis (ZMod 2) (AdjoinRoot f) := AdjoinRoot.powerBasis hf_irred.ne_zero
  have hmin : minpoly (ZMod 2) pb.gen = f :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic hf_monic hf_irred.ne_zero
  apply FaithfulSMul.algebraMap_injective (ZMod 2) E
  have hmk : AdjoinRoot.mk f (Polynomial.X ^ i) = pb.gen ^ i := by
    simp [pb, map_pow, AdjoinRoot.powerBasis_gen]
  rw [hmk, trace_eq_sum_embeddings E]
  have hsum_emb : (∑ σ : AdjoinRoot f →ₐ[ZMod 2] E, σ (pb.gen ^ i)) =
      ((f.map ι).roots.map (· ^ i)).sum := by
    let := Classical.decEq E
    have heq := Fintype.sum_equiv pb.liftEquiv' (fun σ => σ (pb.gen ^ i))
      (fun y : {y // y ∈ (minpoly (ZMod 2) pb.gen).aroots E} => (y : E) ^ i)
      (fun σ => by simp [map_pow, PowerBasis.liftEquiv'_apply_coe])
    have hnodup : (f.map ι).roots.Nodup :=
      Polynomial.nodup_roots
        ((Polynomial.separable_map ι).mpr (PerfectField.separable_of_irreducible hf_irred))
    have heq' : (∑ σ : AdjoinRoot f →ₐ[ZMod 2] E, σ (pb.gen ^ i)) =
        ∑ y : {y // y ∈ (f.map ι).roots}, (y : E) ^ i := by
      rw [hmin, Polynomial.aroots_def] at heq
      convert heq using 1
    rw [heq']
    have hsub : (∑ y : {y // y ∈ (f.map ι).roots}, (y : E) ^ i) =
        ∑ y ∈ (f.map ι).roots.toFinset, y ^ i :=
      (Finset.sum_subtype (f.map ι).roots.toFinset (fun _ => Multiset.mem_toFinset)
        (fun x => x ^ i)).symm
    rw [hsub, Finset.sum_eq_multiset_sum, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hnodup]
  rw [hsum_emb]
  have hsplits : (f.map ι).Splits := IsAlgClosed.splits _
  have hfE_monic : (f.map ι).Monic := hf_monic.map ι
  have hfE_eq := hsplits.eq_prod_roots_of_monic hfE_monic
  have hdeg_roots : (f.map ι).roots.card = f.natDegree := by
    have := congr_arg Polynomial.natDegree hfE_eq
    rw [hf_monic.natDegree_map, Polynomial.natDegree_multiset_prod_of_monic _
      (fun p hp => by
        rcases Multiset.mem_map.mp hp with ⟨β, _, rfl⟩
        exact Polynomial.monic_X_sub_C β)] at this
    simpa using this.symm
  have hrev_map : (f.map ι).reverse = f.reverse.map ι := by
    ext j
    rw [Polynomial.coeff_reverse, Polynomial.coeff_map, Polynomial.coeff_map,
      Polynomial.coeff_reverse, hf_monic.natDegree_map]
  have hrev_prod : f.reverse.map ι =
      (Multiset.map (fun α => 1 - Polynomial.C α * Polynomial.X) (f.map ι).roots).prod := by
    rw [← hrev_map]
    conv_lhs => rw [hfE_eq]
    exact reverse_prod_X_sub_C _
  let mapPS : PowerSeries (ZMod 2) →+* PowerSeries E := PowerSeries.map ι
  have hcoe_map : ∀ p : Polynomial (ZMod 2),
      mapPS (p : PowerSeries (ZMod 2)) = (p.map ι : PowerSeries E) := by
    intro p
    ext n
    simp [mapPS, PowerSeries.coeff_map]
  have hmap_series :
      ι (PowerSeries.coeff i
          (PowerSeries.C (f.natDegree : ZMod 2) -
            PowerSeries.X * (f.reverse.derivative : PowerSeries (ZMod 2)) *
              (f.reverse : PowerSeries (ZMod 2))⁻¹)) =
        PowerSeries.coeff i
          (PowerSeries.C ((f.map ι).roots.card : E) -
            PowerSeries.X *
                (((Multiset.map (fun α => 1 - Polynomial.C α * Polynomial.X)
                    (f.map ι).roots).prod.derivative : Polynomial E) : PowerSeries E) *
              (((Multiset.map (fun α => 1 - Polynomial.C α * Polynomial.X)
                  (f.map ι).roots).prod : Polynomial E) : PowerSeries E)⁻¹) := by
    rw [← PowerSeries.coeff_map (f := ι), map_sub, map_mul, map_mul]
    change PowerSeries.coeff i
        (mapPS (PowerSeries.C (f.natDegree : ZMod 2)) -
          mapPS PowerSeries.X * mapPS (f.reverse.derivative : PowerSeries (ZMod 2)) *
            mapPS (f.reverse : PowerSeries (ZMod 2))⁻¹) = _
    rw [hcoe_map, ← Polynomial.derivative_map, ← hrev_prod]
    have hC : mapPS (PowerSeries.C (f.natDegree : ZMod 2)) =
        PowerSeries.C ((f.map ι).roots.card : E) := by
      ext n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_C, PowerSeries.coeff_C]
      split_ifs <;> simp [hdeg_roots]
    have hX : mapPS PowerSeries.X = PowerSeries.X := by
      ext n; cases n <;> simp [mapPS]
    have hinv : mapPS (f.reverse : PowerSeries (ZMod 2))⁻¹ =
        ((f.reverse.map ι : Polynomial E) : PowerSeries E)⁻¹ := by
      have hconst0 : PowerSeries.constantCoeff (f.reverse : PowerSeries (ZMod 2)) ≠ 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_poly_coe]
        exact hf_rev0
      have hmul1 : (f.reverse : PowerSeries (ZMod 2)) *
          (f.reverse : PowerSeries (ZMod 2))⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ hconst0
      have hmul2 : mapPS (f.reverse : PowerSeries (ZMod 2)) *
          mapPS (f.reverse : PowerSeries (ZMod 2))⁻¹ = 1 := by
        rw [← map_mul, hmul1, map_one]
      have hconst1 : PowerSeries.constantCoeff ((f.reverse.map ι : Polynomial E) : PowerSeries E) ≠ 0 := by
        rw [← hcoe_map, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact (map_ne_zero_iff ι ι.injective).mpr hconst0
      have hcancel : ((f.reverse.map ι : Polynomial E) : PowerSeries E)⁻¹ *
          ((f.reverse.map ι : Polynomial E) : PowerSeries E) = 1 := by
        rw [mul_comm]
        exact PowerSeries.mul_inv_cancel _ hconst1
      calc mapPS (f.reverse : PowerSeries (ZMod 2))⁻¹
          = (((f.reverse.map ι : Polynomial E) : PowerSeries E)⁻¹ *
              ((f.reverse.map ι : Polynomial E) : PowerSeries E)) *
              mapPS (f.reverse : PowerSeries (ZMod 2))⁻¹ := by rw [hcancel, one_mul]
        _ = ((f.reverse.map ι : Polynomial E) : PowerSeries E)⁻¹ *
              (mapPS (f.reverse : PowerSeries (ZMod 2)) *
                mapPS (f.reverse : PowerSeries (ZMod 2))⁻¹) := by
              rw [hcoe_map, mul_assoc]
        _ = ((f.reverse.map ι : Polynomial E) : PowerSeries E)⁻¹ := by rw [hmul2, mul_one]
    rw [hC, hX, hinv]
  rw [hmap_series, logDeriv_prod_linear, map_multiset_sum]
  simp only [Multiset.map_map, Function.comp_def, coeff_inv_one_sub_C_mul_X]

theorem OMA.solution : type_of% @OMA.S_mo_43826.main := by
  intro a f hf_irred
  have : Fact (Irreducible f) := ⟨hf_irred⟩
  have hf_ne : f ≠ 0 := hf_irred.ne_zero
  have hf_monic : f.Monic := by
    rw [Polynomial.Monic]
    have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 f.leadingCoeff with h | h
    · exact absurd h hlc
    · exact h
  have hf_rev0 : f.reverse.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_reverse, Polynomial.revAt_zero, Polynomial.coeff_natDegree,
      hf_monic.leadingCoeff]
    exact one_ne_zero
  have : FiniteDimensional (ZMod 2) (AdjoinRoot f) := hf_monic.finite_adjoinRoot
  have : Algebra.IsSeparable (ZMod 2) (AdjoinRoot f) := by
    have : Algebra.IsIntegral (ZMod 2) (AdjoinRoot f) :=
      Algebra.IsIntegral.of_finite (ZMod 2) (AdjoinRoot f)
    rw [Algebra.isSeparable_iff]
    intro x
    have hx : IsIntegral (ZMod 2) x := Algebra.IsIntegral.isIntegral x
    exact ⟨hx, PerfectField.separable_of_irreducible (minpoly.irreducible hx)⟩
  have ha_eq : a = ∑ i ∈ Finset.range (a.natDegree + 1), Polynomial.C (a.coeff i) * Polynomial.X ^ i := by
    calc a = ∑ i ∈ Finset.range (a.natDegree + 1), Polynomial.monomial i (a.coeff i) :=
          Polynomial.as_sum_range' a (a.natDegree + 1) (Nat.lt_succ_self _)
      _ = ∑ i ∈ Finset.range (a.natDegree + 1), Polynomial.C (a.coeff i) * Polynomial.X ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Polynomial.C_mul_X_pow_eq_monomial]
  conv_lhs => rw [ha_eq, map_sum, map_sum]
  unfold OMA.S_mo_43826.traceFromReciprocal
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul,
    trace_pow_eq (AlgebraicClosure (ZMod 2)) f hf_irred hf_monic hf_rev0 i]
  exact congr_arg (a.coeff i * ·)
    (trunc_series_coeff_eq a f hf_rev0 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
