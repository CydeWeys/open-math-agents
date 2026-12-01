import OMAStatements.S_mo_370259

open OMA.S_mo_370259

section
private lemma sum_Ico_sub_succ_real (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, (f m - f (m + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

private lemma nonprim_card_le (M : ℕ) (hM : 1 ≤ M) :
    ((Finset.Icc 2 M).biUnion (fun r =>
      ((Finset.Icc 1 (M / r)) ×ˢ (Finset.Icc 1 (M / r))).image
        (fun q => (r * q.1, r * q.2)))).card ≤ (3 / 4 : ℝ) * (M : ℝ) ^ 2 := by
  have h1 : (((Finset.Icc 2 M).biUnion (fun r =>
      ((Finset.Icc 1 (M / r)) ×ˢ (Finset.Icc 1 (M / r))).image
        (fun q => (r * q.1, r * q.2)))).card : ℝ) ≤
      ∑ r ∈ Finset.Icc 2 M, ((M / r : ℕ) : ℝ) ^ 2 := by
    have hnat : ((Finset.Icc 2 M).biUnion (fun r =>
        ((Finset.Icc 1 (M / r)) ×ˢ (Finset.Icc 1 (M / r))).image
          (fun q => (r * q.1, r * q.2)))).card ≤
        ∑ r ∈ Finset.Icc 2 M, (M / r) ^ 2 := by
      refine Finset.card_biUnion_le.trans ?_
      refine Finset.sum_le_sum fun r _ => ?_
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Nat.card_Icc]
      simp [sq]
    exact_mod_cast hnat
  refine h1.trans ?_
  have h2 : ∑ r ∈ Finset.Icc 2 M, ((M / r : ℕ) : ℝ) ^ 2 ≤
      ∑ r ∈ Finset.Icc 2 M, (M : ℝ) ^ 2 / (r : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by have := (Finset.mem_Icc.mp hr).1; omega : 0 < r)
    rw [← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [le_div_iff₀ hr_pos]
    exact_mod_cast Nat.div_mul_le_self M r
  refine h2.trans ?_
  rcases lt_or_ge M 2 with hM2 | hM2
  · have : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    positivity
  · have hsplit : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hIcc : Finset.Icc 3 M = Finset.Ico 3 (M + 1) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have htail : ∑ r ∈ Finset.Icc 3 M, (M : ℝ) ^ 2 / (r : ℝ) ^ 2 ≤
        (M : ℝ) ^ 2 * (1 / 2) := by
      have hterm : ∀ r ∈ Finset.Icc 3 M,
          (M : ℝ) ^ 2 / (r : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ)) := by
        intro r hr
        have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
        have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by have := (Finset.mem_Icc.mp hr).1; omega)]; norm_num
        rw [hr1]
        have hr0 : (r : ℝ) ≠ 0 := by linarith
        have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hsub : (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) = 1 / ((r : ℝ) * ((r : ℝ) - 1)) := by
          field_simp; ring
        have hr_pos : (0 : ℝ) < r := by linarith
        have hr1_pos : (0 : ℝ) < r - 1 := by linarith
        rw [hsub, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum, hIcc]
      rcases lt_or_ge M 3 with hM3 | hM3
      · have : Finset.Ico 3 (M + 1) = ∅ := Finset.Ico_eq_empty (by omega)
        rw [this, Finset.sum_empty, mul_zero]
        positivity
      · have hshift : ∑ r ∈ Finset.Ico 3 (M + 1), (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ)) =
            ∑ m ∈ Finset.Ico 2 M, (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
          · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Ico] at hr₁ hr₂; omega
          · intro m hm; exact ⟨m + 1, by simp only [Finset.mem_Ico] at hm ⊢; omega, by omega⟩
          · intro r hr
            simp only [Finset.mem_Ico] at hr
            rw [show r - 1 + 1 = r by omega]
        rw [hshift, sum_Ico_sub_succ_real (fun m => 1 / (m : ℝ)) (by omega)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
        norm_num at hpos ⊢
    linarith
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370259.main) := by
  rintro ⟨C, hC⟩
  let u : Fin 3 → ℤ := ![1, 0, 0]
  let v : Fin 3 → ℤ := ![0, 1, 0]
  have hli : LinearIndependent ℤ ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congr_fun hg 0
    have h1 := congr_fun hg 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, u, v,
      mul_one, mul_zero, add_zero, zero_add, Pi.zero_apply] at h0 h1
    fin_cases i <;> assumption
  have hdet : latDet u v = 1 := by
    simp [latDet, dot, Fin.sum_univ_three, u, v]
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * max C 1 + 1)
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ 8 * max C 1 + 1 := by linarith [le_max_right C 1]
    have hK' : (1 : ℝ) < K := this.trans_lt hK
    exact_mod_cast hK'.le
  let M : ℕ := K ^ 3
  have hM1 : 1 ≤ M := Nat.one_le_pow 3 K hK1
  let R : Fin 3 → ℝ := ![(M : ℝ), (M : ℝ), 1]
  have hR0 : R 0 = M := rfl
  have hR1 : R 1 = M := rfl
  have hR2 : R 2 = 1 := rfl
  have hR : ∀ i, 1 ≤ R i := fun i => by
    fin_cases i
    · change 1 ≤ R 0; rw [hR0]; exact_mod_cast hM1
    · change 1 ≤ R 1; rw [hR1]; exact_mod_cast hM1
    · change 1 ≤ R 2; rw [hR2]
  have hbound := hC u v hli R hR
  rw [hdet, div_one] at hbound
  have hrpow : (R 0 * R 1 * R 2) ^ ((2 : ℝ) / 3) = (K : ℝ) ^ 4 := by
    rw [hR0, hR1, hR2, mul_one]
    simp only [M]
    rw [← sq, Nat.cast_pow, ← pow_mul, ← Real.rpow_natCast]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  rw [hrpow] at hbound
  let bad := (Finset.Icc 2 M).biUnion (fun r =>
    ((Finset.Icc 1 (M / r)) ×ˢ (Finset.Icc 1 (M / r))).image (fun q => (r * q.1, r * q.2)))
  let all := (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)
  let prim := all \ bad
  have hprim_card : ((1 / 4 : ℝ) * (M : ℝ) ^ 2) ≤ (prim.card : ℝ) := by
    have hsub : (all.card : ℝ) - (bad.card : ℝ) ≤ (prim.card : ℝ) := by
      have : all.card ≤ prim.card + bad.card := by
        simpa [prim] using Finset.card_le_card_sdiff_add_card (s := all) (t := bad)
      have h' : (all.card : ℝ) ≤ (prim.card : ℝ) + (bad.card : ℝ) := by exact_mod_cast this
      linarith
    have hall : (all.card : ℝ) = (M : ℝ) ^ 2 := by
      simp [all, Finset.card_product, Nat.card_Icc, sq]
    linarith [nonprim_card_le M hM1]
  let f : ℕ × ℕ → (Fin 3 → ℤ) := fun q => ![(q.1 : ℤ), (q.2 : ℤ), 0]
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hq
    have h0 := congr_fun hq 0
    have h1 := congr_fun hq 1
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at h0 h1
    exact Prod.ext h0 h1
  let T : Set (Fin 3 → ℤ) :=
    {x : Fin 3 → ℤ | x ∈ Submodule.span ℤ ({u, v} : Set (Fin 3 → ℤ)) ∧
      IsPrimitive x ∧ ∀ i, |(x i : ℝ)| ≤ R i}
  have hT_fin : T.Finite := by
    let box : Set (Fin 3 → ℤ) :=
      Set.pi Set.univ fun i => Set.Icc (-⌈R i⌉) ⌈R i⌉
    have hbox_fin : box.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
    refine hbox_fin.subset fun x hx => ?_
    intro i _
    have hxi := hx.2.2 i
    rw [abs_le] at hxi
    constructor
    · exact_mod_cast (show (-(⌈R i⌉ : ℤ) : ℝ) ≤ x i by
        have := Int.le_ceil (R i)
        linarith)
    · exact_mod_cast (show (x i : ℝ) ≤ (⌈R i⌉ : ℤ) by
        have := Int.le_ceil (R i)
        linarith)
  have hf_mem : ∀ q ∈ prim, f q ∈ T := by
    intro q hq
    have hq_all := (Finset.mem_sdiff.mp hq).1
    have hq_nbad := (Finset.mem_sdiff.mp hq).2
    have hq1 : 1 ≤ q.1 ∧ q.1 ≤ M := Finset.mem_Icc.mp (Finset.mem_product.mp hq_all).1
    have hq2 : 1 ≤ q.2 ∧ q.2 ≤ M := Finset.mem_Icc.mp (Finset.mem_product.mp hq_all).2
    refine ⟨?_, ?_, ?_⟩
    · have hu : u ∈ Submodule.span ℤ ({u, v} : Set (Fin 3 → ℤ)) :=
        Submodule.subset_span (Set.mem_insert u _)
      have hv : v ∈ Submodule.span ℤ ({u, v} : Set (Fin 3 → ℤ)) :=
        Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton v))
      have hfq : f q = (q.1 : ℤ) • u + (q.2 : ℤ) • v := by
        ext i; fin_cases i <;> simp [f, u, v]
      rw [hfq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hv)
    · rintro ⟨r, hr, y, hy⟩
      apply hq_nbad
      have hy0 : (q.1 : ℤ) = (r : ℤ) * y 0 := by simpa [f] using congr_fun hy 0
      have hy1 : (q.2 : ℤ) = (r : ℤ) * y 1 := by simpa [f] using congr_fun hy 1
      have hy0_pos : 0 < y 0 := by nlinarith
      have hy1_pos : 0 < y 1 := by nlinarith
      have hq1_eq : q.1 = r * (y 0).toNat := by
        exact_mod_cast (by rw [Nat.cast_mul, Int.toNat_of_nonneg hy0_pos.le, hy0] :
          (q.1 : ℤ) = ((r * (y 0).toNat : ℕ) : ℤ))
      have hq2_eq : q.2 = r * (y 1).toNat := by
        exact_mod_cast (by rw [Nat.cast_mul, Int.toNat_of_nonneg hy1_pos.le, hy1] :
          (q.2 : ℤ) = ((r * (y 1).toNat : ℕ) : ℤ))
      have hrM : r ≤ M := by
        have : 1 ≤ (y 0).toNat := by omega
        calc r = r * 1 := (mul_one r).symm
          _ ≤ r * (y 0).toNat := Nat.mul_le_mul_left r this
          _ = q.1 := hq1_eq.symm
          _ ≤ M := hq1.2
      have hdiv1 : (y 0).toNat ≤ M / r := by
        rw [Nat.le_div_iff_mul_le (by omega), mul_comm, ← hq1_eq]; exact hq1.2
      have hdiv2 : (y 1).toNat ≤ M / r := by
        rw [Nat.le_div_iff_mul_le (by omega), mul_comm, ← hq2_eq]; exact hq2.2
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr, hrM⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨((y 0).toNat, (y 1).toNat), ?_, Prod.ext hq1_eq.symm hq2_eq.symm⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hdiv1⟩, Finset.mem_Icc.mpr ⟨by omega, hdiv2⟩⟩
    · intro i
      have hfq0 : f q 0 = (q.1 : ℤ) := rfl
      have hfq1 : f q 1 = (q.2 : ℤ) := rfl
      have hfq2 : f q 2 = 0 := rfl
      fin_cases i
      · change |((f q 0 : ℤ) : ℝ)| ≤ R 0
        rw [hfq0, hR0, abs_of_nonneg (by positivity)]
        exact_mod_cast hq1.2
      · change |((f q 1 : ℤ) : ℝ)| ≤ R 1
        rw [hfq1, hR1, abs_of_nonneg (by positivity)]
        exact_mod_cast hq2.2
      · change |((f q 2 : ℤ) : ℝ)| ≤ R 2
        rw [hfq2, hR2]
        norm_num
  have hcount_ge : (prim.card : ℝ) ≤ (count u v R : ℝ) := by
    have hnat : prim.card ≤ count u v R := by
      rw [count, ← Finset.card_image_of_injective prim hf_inj, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ hT_fin
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact hf_mem q hq
    exact_mod_cast hnat
  have hK6 : (1 / 4 : ℝ) * (K : ℝ) ^ 6 ≤ C * ((K : ℝ) ^ 4 + 1) := by
    have hM_eq : (M : ℝ) ^ 2 = (K : ℝ) ^ 6 := by simp [M]; ring
    linarith [hprim_card, hcount_ge, hbound]
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hC_le : C ≤ max C 1 := le_max_left C 1
  have hmax_pos : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hcontra : C * ((K : ℝ) ^ 4 + 1) < (1 / 4 : ℝ) * (K : ℝ) ^ 6 := by
    have h1 : C * ((K : ℝ) ^ 4 + 1) ≤ (max C 1) * ((K : ℝ) ^ 4 + (K : ℝ) ^ 4) := by
      refine mul_le_mul hC_le ?_ (by positivity) hmax_pos.le
      have : (1 : ℝ) ≤ (K : ℝ) ^ 4 := one_le_pow₀ (by linarith)
      linarith
    have h2 : (max C 1) * ((K : ℝ) ^ 4 + (K : ℝ) ^ 4) = (2 * max C 1) * (K : ℝ) ^ 4 := by ring
    have h3 : (2 * max C 1) * (K : ℝ) ^ 4 < ((1 / 4 : ℝ) * (K : ℝ) ^ 2) * (K : ℝ) ^ 4 := by
      refine mul_lt_mul_of_pos_right ?_ (by positivity)
      have hK_gt' : 8 * max C 1 < (K : ℝ) := by linarith
      have hK_sq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      linarith
    have h4 : ((1 / 4 : ℝ) * (K : ℝ) ^ 2) * (K : ℝ) ^ 4 = (1 / 4 : ℝ) * (K : ℝ) ^ 6 := by ring
    linarith
  linarith
