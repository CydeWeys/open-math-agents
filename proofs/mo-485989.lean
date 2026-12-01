import OMAStatements.S_mo_485989

open OMA.S_mo_485989
open MvPolynomial
open scoped Pointwise

private lemma total_coeff_zero {n : ℕ} (p : P n) : (total p).coeff 0 = p := by
  have h : (total p).eval 0 = p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [total, eval₂Hom_C, RingHom.comp_apply, Polynomial.eval_C]
    | add p q hp hq =>
      simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, Polynomial.eval_mul, hp]
      simp only [total, eval₂Hom_X', Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, mul_zero, add_zero]
  simpa [Polynomial.coeff_zero_eq_eval_zero] using h

private lemma total_X {n : ℕ} (i : Fin n) :
    total (X i) = Polynomial.C (X i) + Polynomial.C (X i ^ 2) * Polynomial.X := by
  simp [total]

private lemma linearForm_rep (v : P 3) (hv : v ∈ linearForms 3) :
    ∃ a : Fin 3 → ZMod 2, v = C (a 0) * X 0 + C (a 1) * X 1 + C (a 2) * X 2 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    fin_cases i
    · exact ⟨![1, 0, 0], by simp⟩
    · exact ⟨![0, 1, 0], by simp⟩
    · exact ⟨![0, 0, 1], by simp⟩
  | zero =>
    exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    refine ⟨a + b, ?_⟩
    simp only [Pi.add_apply, map_add]
    ring
  | smul c x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    refine ⟨fun i => c * a i, ?_⟩
    simp only [Algebra.smul_def, algebraMap_eq, map_mul]
    ring

private lemma coeff_linear_mul (a b : Fin 3 → ZMod 2) :
    let u : P 3 := C (a 0) * X 0 + C (a 1) * X 1 + C (a 2) * X 2
    let v : P 3 := C (b 0) * X 0 + C (b 1) * X 1 + C (b 2) * X 2
    MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) (u * v) =
      a 0 * b 1 + a 1 * b 0 ∧
    MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 2 1) (u * v) =
      a 0 * b 2 + a 2 * b 0 ∧
    MvPolynomial.coeff (Finsupp.single 1 1 + Finsupp.single 2 1) (u * v) =
      a 1 * b 2 + a 2 * b 1 := by
  intro u v
  have hx01 : X (0 : Fin 3) * X 1 = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ZMod 2) := by
    simp [X, monomial_mul]
  have hx02 : X (0 : Fin 3) * X 2 = monomial (Finsupp.single 0 1 + Finsupp.single 2 1) (1 : ZMod 2) := by
    simp [X, monomial_mul]
  have hx12 : X (1 : Fin 3) * X 2 = monomial (Finsupp.single 1 1 + Finsupp.single 2 1) (1 : ZMod 2) := by
    simp [X, monomial_mul]
  have hx00 : X (0 : Fin 3) * X 0 = monomial (Finsupp.single 0 2) (1 : ZMod 2) := by
    simp [X, monomial_mul, ← Finsupp.single_add]
  have hx11 : X (1 : Fin 3) * X 1 = monomial (Finsupp.single 1 2) (1 : ZMod 2) := by
    simp [X, monomial_mul, ← Finsupp.single_add]
  have hx22 : X (2 : Fin 3) * X 2 = monomial (Finsupp.single 2 2) (1 : ZMod 2) := by
    simp [X, monomial_mul, ← Finsupp.single_add]
  have huv : u * v =
      monomial (Finsupp.single 0 2) (a 0 * b 0) +
      monomial (Finsupp.single 1 2) (a 1 * b 1) +
      monomial (Finsupp.single 2 2) (a 2 * b 2) +
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (a 0 * b 1 + a 1 * b 0) +
      monomial (Finsupp.single 0 1 + Finsupp.single 2 1) (a 0 * b 2 + a 2 * b 0) +
      monomial (Finsupp.single 1 1 + Finsupp.single 2 1) (a 1 * b 2 + a 2 * b 1) := by
    have hmul : u * v =
        C (a 0 * b 0) * (X 0 * X 0) + C (a 1 * b 1) * (X 1 * X 1) +
          C (a 2 * b 2) * (X 2 * X 2) +
          C (a 0 * b 1 + a 1 * b 0) * (X 0 * X 1) +
          C (a 0 * b 2 + a 2 * b 0) * (X 0 * X 2) +
          C (a 1 * b 2 + a 2 * b 1) * (X 1 * X 2) := by
      dsimp [u, v]; simp only [map_add, map_mul]; ring
    rw [hmul, hx00, hx11, hx22, hx01, hx02, hx12]
    simp only [C_mul_monomial, mul_one]
  rw [huv]
  have d00_01 : Finsupp.single (0 : Fin 3) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro h; have := Finsupp.ext_iff.mp h 1; simp at this
  have d00_02 : Finsupp.single (0 : Fin 3) 2 ≠ Finsupp.single 0 1 + Finsupp.single 2 1 := by
    intro h; have := Finsupp.ext_iff.mp h 2; simp at this
  have d00_12 : Finsupp.single (0 : Fin 3) 2 ≠ Finsupp.single 1 1 + Finsupp.single 2 1 := by
    intro h; have := Finsupp.ext_iff.mp h 0; simp at this
  have d11_01 : Finsupp.single (1 : Fin 3) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro h; have := Finsupp.ext_iff.mp h 0; simp at this
  have d11_02 : Finsupp.single (1 : Fin 3) 2 ≠ Finsupp.single 0 1 + Finsupp.single 2 1 := by
    intro h; have := Finsupp.ext_iff.mp h 0; simp at this
  have d11_12 : Finsupp.single (1 : Fin 3) 2 ≠ Finsupp.single 1 1 + Finsupp.single 2 1 := by
    intro h; have := Finsupp.ext_iff.mp h 2; simp at this
  have d22_01 : Finsupp.single (2 : Fin 3) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro h; have := Finsupp.ext_iff.mp h 0; simp at this
  have d22_02 : Finsupp.single (2 : Fin 3) 2 ≠ Finsupp.single 0 1 + Finsupp.single 2 1 := by
    intro h; have := Finsupp.ext_iff.mp h 0; simp at this
  have d22_12 : Finsupp.single (2 : Fin 3) 2 ≠ Finsupp.single 1 1 + Finsupp.single 2 1 := by
    intro h; have := Finsupp.ext_iff.mp h 1; simp at this
  have d01_02 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 ≠
      Finsupp.single 0 1 + Finsupp.single 2 1 := by
    intro h; have := Finsupp.ext_iff.mp h 1; simp at this
  have d01_12 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 ≠
      Finsupp.single 1 1 + Finsupp.single 2 1 := by
    intro h; have := Finsupp.ext_iff.mp h 0; simp at this
  have d02_12 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 ≠
      Finsupp.single 1 1 + Finsupp.single 2 1 := by
    intro h; have := Finsupp.ext_iff.mp h 0; simp at this
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_add,
      coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial,
      if_neg d00_01, if_neg d11_01, if_neg d22_01, if_pos rfl, if_neg d01_02.symm, if_neg d01_12.symm]
    ring
  · rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_add,
      coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial,
      if_neg d00_02, if_neg d11_02, if_neg d22_02, if_neg d01_02, if_pos rfl, if_neg d02_12.symm]
    ring
  · rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_add,
      coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial,
      if_neg d00_12, if_neg d11_12, if_neg d22_12, if_neg d01_12, if_neg d02_12, if_pos rfl]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_485989.main := by
  intro hall
  let r0 : P 3 := X 0 ^ 2
  let r1 : P 3 := X 1 ^ 2
  let r2 : P 3 := X 0 * X 1 + X 2 ^ 2
  let R : Submodule (ZMod 2) (P 3) := Submodule.span (ZMod 2) {r0, r1, r2}
  have hR_sub : R ≤ Submodule.span (ZMod 2) ((linearForms 3 : Set (P 3)) * (linearForms 3 : Set (P 3))) := by
    rw [Submodule.span_le]
    intro x hx
    have hx0 : X (0 : Fin 3) ∈ (linearForms 3 : Set (P 3)) := Submodule.subset_span ⟨0, rfl⟩
    have hx1 : X (1 : Fin 3) ∈ (linearForms 3 : Set (P 3)) := Submodule.subset_span ⟨1, rfl⟩
    have hx2 : X (2 : Fin 3) ∈ (linearForms 3 : Set (P 3)) := Submodule.subset_span ⟨2, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · dsimp [r0]; rw [sq]
      exact Submodule.subset_span (Set.mul_mem_mul hx0 hx0)
    · dsimp [r1]; rw [sq]
      exact Submodule.subset_span (Set.mul_mem_mul hx1 hx1)
    · dsimp [r2]
      refine Submodule.add_mem _ (Submodule.subset_span (Set.mul_mem_mul hx0 hx1)) ?_
      rw [sq]
      exact Submodule.subset_span (Set.mul_mem_mul hx2 hx2)
  have hclosed1 : closed R 1 := by
    intro p hp
    have hmul_poly (a b : P 3) :
        (Polynomial.C a + Polynomial.C (a ^ 2) * Polynomial.X) *
          (Polynomial.C b + Polynomial.C (b ^ 2) * Polynomial.X) =
        Polynomial.C (a * b) + Polynomial.C (a * b ^ 2 + a ^ 2 * b) * Polynomial.X +
          Polynomial.C (a ^ 2 * b ^ 2) * Polynomial.X ^ 2 := by
      simp only [map_add, map_mul, map_pow]; ring
    have hsq_poly (a : P 3) :
        (Polynomial.C a + Polynomial.C (a ^ 2) * Polynomial.X) ^ 2 =
        Polynomial.C (a * a) + Polynomial.C (a * a ^ 2 + a ^ 2 * a) * Polynomial.X +
          Polynomial.C (a ^ 2 * a ^ 2) * Polynomial.X ^ 2 := by
      rw [sq]; exact hmul_poly a a
    have hr0_tot : (total r0).coeff 1 = 0 := by
      dsimp [r0]
      rw [map_pow, total_X, hsq_poly]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow]
      have : X (0 : Fin 3) * X 0 ^ 2 + X 0 ^ 2 * X 0 = C (2 : ZMod 2) * X 0 ^ 3 := by
        simp only [map_ofNat]; ring
      rw [this, show (2 : ZMod 2) = 0 by decide]; simp
    have hr1_tot : (total r1).coeff 1 = 0 := by
      dsimp [r1]
      rw [map_pow, total_X, hsq_poly]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow]
      have : X (1 : Fin 3) * X 1 ^ 2 + X 1 ^ 2 * X 1 = C (2 : ZMod 2) * X 1 ^ 3 := by
        simp only [map_ofNat]; ring
      rw [this, show (2 : ZMod 2) = 0 by decide]; simp
    have hr2_tot : (total r2).coeff 1 = X 1 * r0 + X 0 * r1 := by
      dsimp [r2, r0, r1]
      rw [map_add, map_mul, map_pow, total_X, total_X, total_X, hmul_poly, hsq_poly]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow]
      have h2x2 : (X (2 : Fin 3) * X 2 ^ 2 + X 2 ^ 2 * X 2 : P 3) = 0 := by
        have : (X (2 : Fin 3) * X 2 ^ 2 + X 2 ^ 2 * X 2 : P 3) = C (2 : ZMod 2) * X 2 ^ 3 := by
          simp only [map_ofNat]; ring
        rw [this, show (2 : ZMod 2) = 0 by decide]; simp
      rw [h2x2]
      norm_num
      ring
    have hR_tot : ∀ r ∈ R, (total r).coeff 1 ∈ Ideal.span (R : Set (P 3)) := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem x hx =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · rw [hr0_tot]; exact Ideal.zero_mem _
        · rw [hr1_tot]; exact Ideal.zero_mem _
        · rw [hr2_tot]
          exact Ideal.add_mem _
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Submodule.subset_span (by simp [r0]))))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Submodule.subset_span (by simp [r1]))))
      | zero =>
        simp
      | add x y _ _ hx hy =>
        rw [map_add, Polynomial.coeff_add]
        exact Ideal.add_mem _ hx hy
      | smul c x _ hx =>
        rw [Algebra.smul_def, algebraMap_eq, map_mul, Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]
        simp only [Finset.sum_singleton, zero_add]
        rw [total_coeff_zero, total_coeff_zero]
        have hc1 : (total (C c : P 3)).coeff 1 = 0 := by
          simp [total]
        rw [hc1, zero_mul, add_zero]
        exact Ideal.mul_mem_left _ _ hx
    induction hp using Submodule.span_induction with
    | mem x hx => exact hR_tot x hx
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, Polynomial.coeff_add]
      exact Ideal.add_mem _ hx hy
    | smul c x hx_mem hx =>
      change (total (c * x)).coeff 1 ∈ Ideal.span (R : Set (P 3))
      rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero]
      simp only [Finset.sum_singleton, zero_add]
      rw [total_coeff_zero, total_coeff_zero]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ hx_mem)
  have hgen : generated R := ((hall 3 R hR_sub).2).mp hclosed1
  let eval001 : P 3 →+* ZMod 2 := MvPolynomial.eval ![0, 0, 1]
  have hR_props : ∀ r ∈ R,
      eval001 r = MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) r ∧
      MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 2 1) r = 0 ∧
      MvPolynomial.coeff (Finsupp.single 1 1 + Finsupp.single 2 1) r = 0 := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · have hev : eval001 r0 = 0 := by dsimp [eval001, r0]; simp
        have hx00 : r0 = monomial (Finsupp.single 0 2) (1 : ZMod 2) := by
          dsimp [r0]; simp only [sq, X, monomial_mul, one_mul, ← Finsupp.single_add]
        rw [hev, hx00]
        have d1 : Finsupp.single (0 : Fin 3) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
          intro h; have := Finsupp.ext_iff.mp h 1; simp at this
        have d2 : Finsupp.single (0 : Fin 3) 2 ≠ Finsupp.single 0 1 + Finsupp.single 2 1 := by
          intro h; have := Finsupp.ext_iff.mp h 2; simp at this
        have d3 : Finsupp.single (0 : Fin 3) 2 ≠ Finsupp.single 1 1 + Finsupp.single 2 1 := by
          intro h; have := Finsupp.ext_iff.mp h 0; simp at this
        simp [coeff_monomial, d1, d2, d3]
      · have hev : eval001 r1 = 0 := by dsimp [eval001, r1]; simp
        have hx11 : r1 = monomial (Finsupp.single 1 2) (1 : ZMod 2) := by
          dsimp [r1]; simp only [sq, X, monomial_mul, one_mul, ← Finsupp.single_add]
        rw [hev, hx11]
        have d1 : Finsupp.single (1 : Fin 3) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
          intro h; have := Finsupp.ext_iff.mp h 0; simp at this
        have d2 : Finsupp.single (1 : Fin 3) 2 ≠ Finsupp.single 0 1 + Finsupp.single 2 1 := by
          intro h; have := Finsupp.ext_iff.mp h 0; simp at this
        have d3 : Finsupp.single (1 : Fin 3) 2 ≠ Finsupp.single 1 1 + Finsupp.single 2 1 := by
          intro h; have := Finsupp.ext_iff.mp h 2; simp at this
        simp [coeff_monomial, d1, d2, d3]
      · have hev : eval001 r2 = 1 := by dsimp [eval001, r2]; simp
        have hr2_eq : r2 = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ZMod 2) +
            monomial (Finsupp.single 2 2) (1 : ZMod 2) := by
          dsimp [r2]
          simp only [sq, X, monomial_mul, one_mul, ← Finsupp.single_add]
        rw [hev, hr2_eq]
        have d22_01 : Finsupp.single (2 : Fin 3) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
          intro h; have := Finsupp.ext_iff.mp h 0; simp at this
        have d01_02 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 ≠
            Finsupp.single 0 1 + Finsupp.single 2 1 := by
          intro h; have := Finsupp.ext_iff.mp h 1; simp at this
        have d22_02 : Finsupp.single (2 : Fin 3) 2 ≠ Finsupp.single 0 1 + Finsupp.single 2 1 := by
          intro h; have := Finsupp.ext_iff.mp h 0; simp at this
        have d01_12 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 ≠
            Finsupp.single 1 1 + Finsupp.single 2 1 := by
          intro h; have := Finsupp.ext_iff.mp h 0; simp at this
        have d22_12 : Finsupp.single (2 : Fin 3) 2 ≠ Finsupp.single 1 1 + Finsupp.single 2 1 := by
          intro h; have := Finsupp.ext_iff.mp h 1; simp at this
        simp only [coeff_add, coeff_monomial, d22_01, d01_02, d22_02, d01_12, d22_12,
          ↓reduceIte, add_zero, and_self]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [map_add, coeff_add]
      rw [hx.1, hy.1, hx.2.1, hy.2.1, hx.2.2, hy.2.2]
      simp
    | smul c x _ hx =>
      simp only [Algebra.smul_def, algebraMap_eq, map_mul, coeff_C_mul]
      have hc : eval001 (C c) = c := by dsimp [eval001]; simp
      rw [hc, hx.1, hx.2.1, hx.2.2]
      simp
  have hvanish : ∀ r ∈ R, eval001 r = 0 := by
    intro r hr
    rw [hgen] at hr
    rcases Submodule.mem_sup.mp hr with ⟨x, hx, y, hy, rfl⟩
    clear hr
    rw [map_add]
    have hx0 : eval001 x = 0 := by
      have hxW : x ∈ Submodule.span (ZMod 2)
          ({w | w ∈ (linearForms 3 : Set (P 3)) ∧ w ^ 2 ∈ R} *
           {w | w ∈ (linearForms 3 : Set (P 3)) ∧ w ^ 2 ∈ R}) := hx.2
      clear hx
      induction hxW using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨w1, ⟨hw1V, hw1R⟩, w2, ⟨hw2V, hw2R⟩, rfl⟩
        rw [map_mul]
        have heval_w : ∀ w ∈ (linearForms 3 : Set (P 3)), w ^ 2 ∈ R → eval001 w = 0 := by
          intro w hwV hwR
          obtain ⟨a, rfl⟩ := linearForm_rep w hwV
          have hc01 := (coeff_linear_mul a a).1
          rw [← sq] at hc01
          have hsq0 : eval001 ((C (a 0) * X 0 + C (a 1) * X 1 + C (a 2) * X 2) ^ 2) = 0 := by
            rw [(hR_props _ hwR).1, hc01]
            have : ∀ u v : ZMod 2, u * v + v * u = 0 := by decide
            exact this (a 0) (a 1)
          rw [map_pow] at hsq0
          exact sq_eq_zero_iff.mp hsq0
        rw [heval_w w1 hw1V hw1R, zero_mul]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul c a _ ha => rw [Algebra.smul_def, algebraMap_eq, map_mul, ha, mul_zero]
    have hy0 : eval001 y = 0 := by
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨hzR, ⟨u, huV, v, hvV, rfl⟩⟩
        obtain ⟨a, rfl⟩ := linearForm_rep u huV
        obtain ⟨b, rfl⟩ := linearForm_rep v hvV
        have hp := hR_props _ hzR
        have hc := coeff_linear_mul a b
        have heu : eval001 (C (a 0) * X 0 + C (a 1) * X 1 + C (a 2) * X 2) = a 2 := by
          dsimp [eval001]; simp
        have hev : eval001 (C (b 0) * X 0 + C (b 1) * X 1 + C (b 2) * X 2) = b 2 := by
          dsimp [eval001]; simp
        rw [map_mul, heu, hev]
        have h1 : a 2 * b 2 = a 0 * b 1 + a 1 * b 0 := by
          have := hp.1
          rw [map_mul, heu, hev, hc.1] at this
          exact this
        have h2 : a 0 * b 2 + a 2 * b 0 = 0 := by
          have := hp.2.1; rw [hc.2.1] at this; exact this
        have h3 : a 1 * b 2 + a 2 * b 1 = 0 := by
          have := hp.2.2; rw [hc.2.2] at this; exact this
        have hfin : ∀ a0 a1 a2 b0 b1 b2 : ZMod 2,
            a2 * b2 = a0 * b1 + a1 * b0 →
            a0 * b2 + a2 * b0 = 0 →
            a1 * b2 + a2 * b1 = 0 →
            a2 * b2 = 0 := by decide
        exact hfin (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) h1 h2 h3
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul c a _ ha => rw [Algebra.smul_def, algebraMap_eq, map_mul, ha, mul_zero]
    rw [hx0, hy0, add_zero]
  have hr2_mem : r2 ∈ R := Submodule.subset_span (by simp [r2])
  have hzero := hvanish r2 hr2_mem
  have hone : eval001 r2 = 1 := by
    dsimp [eval001, r2]
    simp
  rw [hzero] at hone
  exact zero_ne_one hone
