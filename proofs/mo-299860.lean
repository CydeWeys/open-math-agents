import OMAStatements.S_mo_299860

open OMA.S_mo_299860
open scoped TensorProduct

namespace OMA.P_mo_299860

lemma card_lower_idx (d : ℕ) :
    Fintype.card ((i : Fin d) → Fin (i.val + 1)) = Nat.factorial d := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc, Nat.factorial_succ, mul_comm]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1

lemma esymm_mem_symInv (k : Type*) [Field k] (n d r : ℕ) (j : Fin n) :
    ((Finset.univ : Finset (Fin d)).val.map fun i => MvPolynomial.X (i, j) : Multiset _).esymm r ∈
      symInv k n d := by
  intro σ
  rw [Finset.esymm_map_val, map_sum]
  refine Finset.sum_bij (fun t _ => t.map σ.toEmbedding)
    (fun t ht => by
      rw [Finset.mem_powersetCard] at ht ⊢
      exact ⟨Finset.subset_univ _, by simp [ht.2]⟩)
    (fun t₁ _ t₂ _ h => Finset.map_injective σ.toEmbedding h)
    (fun t ht => by
      rw [Finset.mem_powersetCard] at ht
      refine ⟨t.map σ⁻¹.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [ht.2]⟩, ?_⟩
      ext i
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
        change σ (σ.symm b) ∈ t
        simpa using hb
      · intro hi
        exact ⟨σ.symm i, ⟨i, hi, rfl⟩, σ.apply_symm_apply i⟩)
    (fun t _ => by
      rw [Finset.prod_map, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp)

lemma single_coord_span (k : Type*) [Field k] (n d : ℕ) (j : Fin n) :
    Submodule.span (symInv k n d)
      (Set.range fun a : (i : Fin d) → Fin (i.val + 1) =>
        ∏ i : Fin d, (MvPolynomial.X (i, j) : MvPolynomial (Fin d × Fin n) k) ^ (a i).val) =
      (Algebra.adjoin (symInv k n d)
        (Set.range fun i : Fin d => (MvPolynomial.X (i, j) : MvPolynomial (Fin d × Fin n) k))).toSubmodule := by
  let S := MvPolynomial (Fin d × Fin n) k
  let R := symInv k n d
  let x : Fin d → S := fun i => MvPolynomial.X (i, j)
  let Q (m : ℕ) : Polynomial S :=
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < m), (Polynomial.X - Polynomial.C (x i))
  let A (m : ℕ) : Subalgebra R S :=
    Algebra.adjoin R { s : S | ∃ i : Fin d, m ≤ i.val ∧ x i = s }
  have hQ_monic : ∀ m : ℕ, (Q m).Monic := fun m =>
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hQ_deg : ∀ m ≤ d, (Q m).natDegree = m := by
    intro m hm
    dsimp [Q]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    have hdeg1 : ∀ i ∈ Finset.univ.filter (fun i : Fin d => i.val < m),
        (Polynomial.X - Polynomial.C (x i)).natDegree = 1 :=
      fun i _ => Polynomial.natDegree_X_sub_C (x i)
    rw [Finset.sum_congr rfl hdeg1, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun i : Fin d => i.val < m)).card = m := by
      have hbij : (Finset.univ.filter (fun i : Fin d => i.val < m)).card = (Finset.univ : Finset (Fin m)).card :=
        Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun a _ => ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, Fin.ext rfl⟩)
      rw [hbij, Finset.card_fin]
    exact hcard
  have hQ_d : ∀ t : ℕ, (Q d).coeff t ∈ A d := by
    intro t
    have hQd : Q d = ∏ i : Fin d, (Polynomial.X - Polynomial.C (x i)) := by
      dsimp [Q]; congr 1; ext i; simp
    rw [hQd]
    have hv := Multiset.prod_X_sub_X_eq_sum_esymm ((Finset.univ : Finset (Fin d)).val.map x)
    have hmap : ((Finset.univ : Finset (Fin d)).val.map x).map (fun r => Polynomial.X - Polynomial.C r) =
        (Finset.univ : Finset (Fin d)).val.map (fun i => Polynomial.X - Polynomial.C (x i)) := by
      simp [Function.comp_def]
    have hprod : (Multiset.map (fun r => Polynomial.X - Polynomial.C r)
        ((Finset.univ : Finset (Fin d)).val.map x)).prod =
        ∏ i : Fin d, (Polynomial.X - Polynomial.C (x i)) := by
      rw [hmap]; rfl
    rw [← hprod, hv, Polynomial.finsetSum_coeff]
    refine Subalgebra.sum_mem _ fun r _ => ?_
    have hneg : ((-1 : Polynomial S) ^ r) = Polynomial.C ((-1 : S) ^ r) := by simp
    rw [hneg, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · refine Subalgebra.mul_mem _ ?_ (Subalgebra.algebraMap_mem _ (⟨_, esymm_mem_symInv k n d r j⟩ : R))
      exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
    · exact Subalgebra.zero_mem _
  have hQ_coeff : ∀ s ≤ d, ∀ t : ℕ, (Q (d - s)).coeff t ∈ A (d - s) := by
    intro s
    induction s with
    | zero => intro _ t; simpa using hQ_d t
    | succ s ih =>
      intro hs t
      have hs' : s ≤ d := by omega
      let m := d - (s + 1)
      have hm_lt : m < d := by omega
      have hms : d - s = m + 1 := by omega
      let i0 : Fin d := ⟨m, hm_lt⟩
      have hQ_step : Q (m + 1) = Q m * (Polynomial.X - Polynomial.C (x i0)) := by
        dsimp [Q]
        have hf : Finset.univ.filter (fun i : Fin d => i.val < m + 1) =
            insert i0 (Finset.univ.filter (fun i : Fin d => i.val < m)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i0]
          omega
        have hnot : i0 ∉ Finset.univ.filter (fun i : Fin d => i.val < m) := by simp [i0]
        rw [hf, Finset.prod_insert hnot, mul_comm]
      have hA_mono : A (m + 1) ≤ A m := Algebra.adjoin_mono fun z ⟨i, hi, hz⟩ => ⟨i, by omega, hz⟩
      have hxm : x i0 ∈ A m := Algebra.subset_adjoin ⟨i0, le_rfl, rfl⟩
      have hdown : ∀ u : ℕ, ∀ t' : ℕ, (Q m).natDegree + 1 ≤ t' + u → (Q m).coeff t' ∈ A m := by
        intro u
        induction u with
        | zero =>
          intro t' ht'
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          exact Subalgebra.zero_mem _
        | succ u ihu =>
          intro t' ht'
          have hnext : (Q m).coeff (t' + 1) ∈ A m := ihu (t' + 1) (by omega)
          have hQp : (Q (m + 1)).coeff (t' + 1) ∈ A m := by
            have := ih hs' (t' + 1)
            rw [hms] at this
            exact hA_mono this
          have hrel : (Q (m + 1)).coeff (t' + 1) = (Q m).coeff t' - x i0 * (Q m).coeff (t' + 1) := by
            rw [hQ_step, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
              mul_comm]
          have hrec : (Q m).coeff t' = (Q (m + 1)).coeff (t' + 1) + x i0 * (Q m).coeff (t' + 1) := by
            linear_combination -hrel
          rw [hrec]
          exact Subalgebra.add_mem _ hQp (Subalgebra.mul_mem _ hxm hnext)
      exact hdown ((Q m).natDegree + 1) t (by omega)
  have hpow_rel : ∀ i : Fin d, (x i) ^ (i.val + 1) =
      -∑ t ∈ Finset.range (i.val + 1), (Q (i.val + 1)).coeff t * (x i) ^ t := by
    intro i
    have heval : (Q (i.val + 1)).eval (x i) = 0 := by
      dsimp [Q]; rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.lt_succ_self _⟩) ?_
      simp
    have hsplit := (Q (i.val + 1)).as_sum_range_C_mul_X_pow
    have hlc : (Q (i.val + 1)).coeff (i.val + 1) = 1 := by
      simpa [Polynomial.leadingCoeff, hQ_deg (i.val + 1) i.isLt] using
        (hQ_monic (i.val + 1)).leadingCoeff
    rw [hQ_deg (i.val + 1) i.isLt, Finset.sum_range_succ, hlc, Polynomial.C_1, one_mul] at hsplit
    have hev := congr_arg (Polynomial.eval (x i)) hsplit
    rw [heval, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum] at hev
    have hterms : ∀ t ∈ Finset.range (i.val + 1),
        (Polynomial.C ((Q (i.val + 1)).coeff t) * Polynomial.X ^ t).eval (x i) =
          (Q (i.val + 1)).coeff t * (x i) ^ t := fun t _ => by simp
    rw [Finset.sum_congr rfl hterms] at hev
    exact eq_neg_of_add_eq_zero_right hev.symm
  let T (m : ℕ) : Submodule R S :=
    Submodule.span R (Set.range fun a : (i : Fin d) → Fin (if m ≤ i.val then i.val + 1 else 1) =>
      ∏ i : Fin d, x i ^ (a i).val)
  have hT_props : ∀ s ≤ d, (1 : S) ∈ T (d - s) ∧
      (∀ i : Fin d, d - s ≤ i.val → ∀ z ∈ T (d - s), x i * z ∈ T (d - s)) ∧
      (∀ z ∈ A (d - s), z ∈ T (d - s)) := by
    intro s
    induction s with
    | zero =>
      intro _
      have h1 : (1 : S) ∈ T (d - 0) := by
        let a0 : (i : Fin d) → Fin (if d - 0 ≤ i.val then i.val + 1 else 1) := fun i => ⟨0, by split_ifs <;> omega⟩
        have ha : (∏ i : Fin d, x i ^ (a0 i).val) = 1 := by simp [a0]
        exact ha ▸ Submodule.subset_span ⟨a0, rfl⟩
      have hmul : ∀ i : Fin d, d - 0 ≤ i.val → ∀ z ∈ T (d - 0), x i * z ∈ T (d - 0) :=
        fun i hi => absurd hi (by omega)
      have hsub : ∀ z ∈ A (d - 0), z ∈ T (d - 0) := by
        intro z hz
        have hAd : A (d - 0) = ⊥ := by
          dsimp [A]
          have : { s : S | ∃ i : Fin d, d ≤ i.val ∧ x i = s } = ∅ := by
            ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
            intro i hi; omega
          rw [this, Algebra.adjoin_empty]
        rw [hAd, Algebra.mem_bot] at hz
        obtain ⟨r, rfl⟩ := hz
        simpa [Algebra.smul_def] using (T (d - 0)).smul_mem r h1
      exact ⟨h1, hmul, hsub⟩
    | succ s ih =>
      intro hs
      have hs' : s ≤ d := by omega
      obtain ⟨h1_prev, hmul_prev, hsub_prev⟩ := ih hs'
      let m := d - (s + 1)
      have hm_lt : m < d := by omega
      have hms : d - s = m + 1 := by omega
      rw [hms] at h1_prev hmul_prev hsub_prev
      let i0 : Fin d := ⟨m, hm_lt⟩
      have h1m : (1 : S) ∈ T m := by
        let a0 : (i : Fin d) → Fin (if m ≤ i.val then i.val + 1 else 1) := fun i => ⟨0, by split_ifs <;> omega⟩
        exact (show (∏ i : Fin d, x i ^ (a0 i).val) = 1 by simp [a0]) ▸ Submodule.subset_span ⟨a0, rfl⟩
      have hT_prev_le : ∀ z ∈ T (m + 1), z ∈ T m := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨a, rfl⟩ := hu
          let a' : (i : Fin d) → Fin (if m ≤ i.val then i.val + 1 else 1) :=
            fun i => ⟨(a i).val, Nat.lt_of_lt_of_le (a i).isLt (by split_ifs <;> omega)⟩
          have heq : (∏ i : Fin d, x i ^ (a' i).val) = ∏ i : Fin d, x i ^ (a i).val := rfl
          change (∏ i : Fin d, x i ^ (a i).val) ∈ T m
          rw [← heq]
          exact Submodule.subset_span ⟨a', rfl⟩
        | zero => exact (T m).zero_mem
        | add u v _ _ hu hv => exact (T m).add_mem hu hv
        | smul r u _ hu => exact (T m).smul_mem r hu
      have hA_mul_Tprev : ∀ c ∈ A (m + 1), ∀ z ∈ T (m + 1), c * z ∈ T (m + 1) := by
        intro c hc
        let M : Subalgebra R S :=
          { carrier := { u : S | ∀ z ∈ T (m + 1), u * z ∈ T (m + 1) }
            mul_mem' := fun ha hb z hz => by rw [mul_assoc]; exact ha _ (hb z hz)
            one_mem' := fun z hz => by simpa using hz
            add_mem' := fun ha hb z hz => by rw [add_mul]; exact (T (m + 1)).add_mem (ha z hz) (hb z hz)
            zero_mem' := fun z _ => by simp
            algebraMap_mem' := fun r z hz => by simpa [Algebra.smul_def] using (T (m + 1)).smul_mem r hz }
        have hle : A (m + 1) ≤ M := Algebra.adjoin_le fun z ⟨i, hi, hz⟩ => hz ▸ hmul_prev i hi
        exact hle hc
      have hT_pow_i0 : ∀ (r : ℕ) (z : S), r ≤ m → z ∈ T (m + 1) → x i0 ^ r * z ∈ T m := by
        intro r z hr hz
        induction hz using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨a, rfl⟩ := hu
          let a' : (i : Fin d) → Fin (if m ≤ i.val then i.val + 1 else 1) := fun i =>
            if hi : i = i0 then ⟨r, by subst hi; simp [i0]; omega⟩
            else ⟨(a i).val, Nat.lt_of_lt_of_le (a i).isLt (by split_ifs <;> omega)⟩
          have heq : x i0 ^ r * ∏ i : Fin d, x i ^ (a i).val = ∏ i : Fin d, x i ^ (a' i).val := by
            have ha0 : (a i0).val = 0 := by
              have := (a i0).isLt
              have hnot : ¬ m + 1 ≤ i0.val := by simp [i0]
              simp only [hnot, ↓reduceIte] at this
              omega
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
              ← Finset.mul_prod_erase Finset.univ (fun i => x i ^ (a' i).val) (Finset.mem_univ i0)]
            simp only [a', dif_pos rfl, ha0, pow_zero, one_mul]
            congr 1; refine Finset.prod_congr rfl fun i hi => ?_
            rw [dif_neg (Finset.mem_erase.mp hi).1]
          exact heq ▸ Submodule.subset_span ⟨a', rfl⟩
        | zero => simp
        | add u v _ _ hu hv => rw [mul_add]; exact (T m).add_mem hu hv
        | smul c u _ hu => rw [mul_smul_comm]; exact (T m).smul_mem c hu
      have hmul_m : ∀ i : Fin d, m ≤ i.val → ∀ z ∈ T m, x i * z ∈ T m := by
        intro i hi z hz
        induction hz using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨a, rfl⟩ := hu
          let r0 := (a i0).val
          have hr0 : r0 ≤ m := by have := (a i0).isLt; simp [i0] at this; omega
          let a_rest : (k : Fin d) → Fin (if m + 1 ≤ k.val then k.val + 1 else 1) := fun k =>
            if hk : k = i0 then ⟨0, by split_ifs <;> omega⟩
            else ⟨(a k).val, by
              have := (a k).isLt
              have hne : k.val ≠ m := fun h => hk (Fin.ext h)
              by_cases hmk : m + 1 ≤ k.val
              · have hmk' : m ≤ k.val := by omega
                simp [hmk, hmk'] at this ⊢; exact this
              · have hn : ¬ m ≤ k.val := by omega
                simp [hmk, hn] at this ⊢; exact this⟩
          let z_rest : S := ∏ k : Fin d, x k ^ (a_rest k).val
          have hz_rest : z_rest ∈ T (m + 1) := Submodule.subset_span ⟨a_rest, rfl⟩
          have hfact : (∏ k : Fin d, x k ^ (a k).val) = x i0 ^ r0 * z_rest := by
            dsimp only [z_rest]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
              ← Finset.mul_prod_erase Finset.univ (fun k => x k ^ (a_rest k).val) (Finset.mem_univ i0)]
            simp only [a_rest, dif_pos rfl, pow_zero, one_mul, r0]
            congr 1; refine Finset.prod_congr rfl fun k hk => ?_
            rw [dif_neg (Finset.mem_erase.mp hk).1]
          dsimp only; rw [hfact]
          by_cases him : m + 1 ≤ i.val
          · rw [mul_left_comm]
            exact hT_pow_i0 r0 (x i * z_rest) hr0 (hmul_prev i him z_rest hz_rest)
          · have hii0 : i = i0 := Fin.ext (by change i.val = m; omega)
            subst hii0
            rw [← mul_assoc, ← pow_succ']
            by_cases hr_lt : r0 + 1 ≤ m
            · exact hT_pow_i0 (r0 + 1) z_rest hr_lt hz_rest
            · have hr_eq : r0 + 1 = m + 1 := by omega
              rw [hr_eq, show m + 1 = i0.val + 1 from rfl, hpow_rel i0, neg_mul, Finset.sum_mul]
              refine (T m).neg_mem ((T m).sum_mem fun t ht => ?_)
              have ht_le : t ≤ m := by rw [Finset.mem_range] at ht; omega
              have hc : (Q (i0.val + 1)).coeff t ∈ A (m + 1) := by
                have := hQ_coeff s hs' t
                rwa [hms] at this
              rw [mul_comm _ ((x i0) ^ t), mul_assoc]
              exact hT_pow_i0 t _ ht_le (hA_mul_Tprev _ hc z_rest hz_rest)
        | zero => simp
        | add u v _ _ hu hv => rw [mul_add]; exact (T m).add_mem hu hv
        | smul c u _ hu => rw [mul_smul_comm]; exact (T m).smul_mem c hu
      have hsub_m : ∀ z ∈ A m, z ∈ T m := by
        let M : Subalgebra R S :=
          { carrier := { u : S | ∀ z ∈ T m, u * z ∈ T m }
            mul_mem' := fun ha hb z hz => by rw [mul_assoc]; exact ha _ (hb z hz)
            one_mem' := fun z hz => by simpa using hz
            add_mem' := fun ha hb z hz => by rw [add_mul]; exact (T m).add_mem (ha z hz) (hb z hz)
            zero_mem' := fun z _ => by simp
            algebraMap_mem' := fun r z hz => by simpa [Algebra.smul_def] using (T m).smul_mem r hz }
        have hle : A m ≤ M := Algebra.adjoin_le fun z ⟨i, hi, hz⟩ => hz ▸ hmul_m i hi
        exact fun z hz => by simpa using hle hz 1 h1m
      exact ⟨h1m, hmul_m, hsub_m⟩
  have hT0 := (hT_props d le_rfl).2.2
  rw [Nat.sub_self] at hT0
  apply le_antisymm
  · refine Submodule.span_le.mpr fun z hz => ?_
    obtain ⟨a, rfl⟩ := hz
    exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _
  · intro z hz
    have hA0 : Algebra.adjoin R (Set.range x) ≤ A 0 :=
      Algebra.adjoin_mono fun s ⟨i, hs⟩ => ⟨i, Nat.zero_le _, hs⟩
    have hzT := hT0 z (hA0 hz)
    refine Submodule.span_mono (fun s hs => ?_) hzT
    obtain ⟨a, rfl⟩ := hs
    exact ⟨fun i => ⟨(a i).val, by have := (a i).isLt; simpa using this⟩, rfl⟩

lemma all_coords_span (k : Type*) [Field k] (n d : ℕ) :
    Submodule.span (symInv k n d)
      (Set.range fun f : Fin n → (i : Fin d) → Fin (i.val + 1) =>
        ∏ j : Fin n, ∏ i : Fin d, (MvPolynomial.X (i, j) : MvPolynomial (Fin d × Fin n) k) ^ (f j i).val) = ⊤ := by
  let S := MvPolynomial (Fin d × Fin n) k
  let R := symInv k n d
  let g : (Fin n → (i : Fin d) → Fin (i.val + 1)) → S :=
    fun f => ∏ j : Fin n, ∏ i : Fin d, (MvPolynomial.X (i, j) : S) ^ (f j i).val
  let F := Submodule.span R (Set.range g)
  have h1 : (1 : S) ∈ F := by
    let f0 : Fin n → (i : Fin d) → Fin (i.val + 1) := fun _ _ => 0
    have hf0 : g f0 = 1 := by simp [g, f0]
    exact hf0 ▸ Submodule.subset_span ⟨f0, rfl⟩
  have hmul_var : ∀ (i0 : Fin d) (j0 : Fin n) (z : S), z ∈ F → MvPolynomial.X (i0, j0) * z ∈ F := by
    intro i0 j0 z hz
    induction hz using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨f, rfl⟩ := hu
      let p0 : S := ∏ i : Fin d, (MvPolynomial.X (i, j0) : S) ^ (f j0 i).val
      let rest : S := ∏ j ∈ Finset.univ.erase j0, ∏ i : Fin d, (MvPolynomial.X (i, j) : S) ^ (f j i).val
      have hg_eq : g f = p0 * rest := by
        dsimp [g, p0, rest]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
      have hmem_adj : MvPolynomial.X (i0, j0) * p0 ∈
          Submodule.span R (Set.range fun a : (i : Fin d) → Fin (i.val + 1) =>
            ∏ i : Fin d, (MvPolynomial.X (i, j0) : S) ^ (a i).val) := by
        rw [single_coord_span k n d j0]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i0))
          (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _)
      rw [hg_eq, ← mul_assoc]
      clear hg_eq
      generalize MvPolynomial.X (i0, j0) * p0 = v at hmem_adj
      induction hmem_adj using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨a, rfl⟩ := hv
        let f' : Fin n → (i : Fin d) → Fin (i.val + 1) := fun j => if j = j0 then a else f j
        have heq : (∏ i : Fin d, (MvPolynomial.X (i, j0) : S) ^ (a i).val) * rest = g f' := by
          dsimp [g, rest]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
          simp only [f', if_pos rfl]
          congr 1; refine Finset.prod_congr rfl fun j hj => ?_
          simp [(Finset.mem_erase.mp hj).1]
        exact heq ▸ Submodule.subset_span ⟨f', rfl⟩
      | zero => simp
      | add u v _ _ hu hv => rw [add_mul]; exact F.add_mem hu hv
      | smul r u _ hu => rw [smul_mul_assoc]; exact F.smul_mem r hu
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add]; exact F.add_mem hu hv
    | smul r u _ hu => rw [mul_smul_comm]; exact F.smul_mem r hu
  let M : Subalgebra k S :=
    { carrier := { u : S | ∀ z ∈ F, u * z ∈ F }
      mul_mem' := fun ha hb z hz => by rw [mul_assoc]; exact ha _ (hb z hz)
      one_mem' := fun z hz => by simpa using hz
      add_mem' := fun ha hb z hz => by rw [add_mul]; exact F.add_mem (ha z hz) (hb z hz)
      zero_mem' := fun z _ => by simp
      algebraMap_mem' := fun c z hz => by
        rw [IsScalarTower.algebraMap_apply k R S c, ← Algebra.smul_def]
        exact F.smul_mem (algebraMap k R c) hz }
  have hM : M = ⊤ := by
    rw [eq_top_iff, ← MvPolynomial.adjoin_range_X]
    exact Algebra.adjoin_le fun s hs => by
      obtain ⟨⟨i, j⟩, rfl⟩ := hs
      exact hmul_var i j
  rw [eq_top_iff]; intro s _
  have hsM : s ∈ M := hM ▸ trivial
  simpa using hsM 1 h1

end OMA.P_mo_299860

open OMA.P_mo_299860 in
theorem OMA.solution : type_of% @OMA.S_mo_299860.main := by
  classical
  refine ⟨fun n d _ => (Nat.factorial d) ^ n, ?_⟩
  intro k _ n d P _ K F
  let S := MvPolynomial (Fin d × Fin n) k
  let AllIdx := Fin n → (i : Fin d) → Fin (i.val + 1)
  let g : AllIdx → S :=
    fun f => ∏ j : Fin n, ∏ i : Fin d, (MvPolynomial.X (i, j) : S) ^ (f j i).val
  have hspan_F : Submodule.span K (Set.range fun f : AllIdx => (1 : K) ⊗ₜ[symInv k n d] g f) = ⊤ := by
    have hall : ∀ x : F, x ∈ Submodule.span K (Set.range fun f : AllIdx => (1 : K) ⊗ₜ[symInv k n d] g f) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => exact Submodule.zero_mem _
      | tmul c s =>
        have hs : s ∈ Submodule.span (symInv k n d) (Set.range g) := (all_coords_span k n d).symm ▸ trivial
        revert c
        induction hs using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨f, rfl⟩ := hu
          intro c
          have h1 : c ⊗ₜ[symInv k n d] g f = c • ((1 : K) ⊗ₜ[symInv k n d] g f) := by
            simp [TensorProduct.smul_tmul']
          rw [h1]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨f, rfl⟩)
        | zero => intro c; simp
        | add u v _ _ hu hv =>
          intro c; rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ (hu c) (hv c)
        | smul r u _ hu =>
          intro c
          rw [← TensorProduct.smul_tmul]
          exact hu (r • c)
      | add x y hx hy => exact Submodule.add_mem _ hx hy
    exact eq_top_iff.mpr fun x _ => hall x
  have hfin_F : Module.Finite K F :=
    ⟨⟨Finset.univ.image (fun f : AllIdx => (1 : K) ⊗ₜ[symInv k n d] g f), by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hspan_F⟩⟩
  have hrank : Module.finrank K F ≤ (Nat.factorial d) ^ n := by
    calc Module.finrank K F = Module.finrank K (⊤ : Submodule K F) := (finrank_top K F).symm
      _ = Module.finrank K (Submodule.span K (Set.range fun f : AllIdx => (1 : K) ⊗ₜ[symInv k n d] g f)) := by rw [hspan_F]
      _ ≤ Fintype.card AllIdx := finrank_range_le_card (R := K) (fun f : AllIdx => (1 : K) ⊗ₜ[symInv k n d] g f)
      _ = (Nat.factorial d) ^ n := by
        simp only [AllIdx, Fintype.card_fun, Fintype.card_fin, card_lower_idx]
  have hlen_le : Module.length F F ≤ Module.length K F := by
    rw [← WithBot.coe_le_coe, Module.coe_length, Module.coe_length]
    exact Order.krullDim_le_of_strictMono (Submodule.restrictScalars K) (fun _ _ h => h)
  calc Module.length F F
      ≤ Module.length K F := hlen_le
    _ = Module.finrank K F := Module.length_eq_finrank K F
    _ ≤ ((Nat.factorial d) ^ n : ℕ∞) := by exact_mod_cast hrank
