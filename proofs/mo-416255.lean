import OMAStatements.S_mo_416255

open OMA.S_mo_416255

section
private lemma qint_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    0 < qint q m := by
  have h1 : q ^ m < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have h2 : 0 < 1 - q := sub_pos.mpr hq1
  have h3 : 0 < 1 - q ^ m := sub_pos.mpr h1
  exact div_pos h3 h2

private lemma qint_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    qint q m ≠ 0 :=
  (qint_pos hq0 hq1 hm).ne'

private lemma qfact_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    qfact q m ≠ 0 := by
  rw [qfact, Finset.prod_ne_zero_iff]
  intro l hl
  exact qint_ne_zero hq0 hq1 (Finset.mem_Icc.mp hl).1

private lemma phi_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    phi q n ≠ 0 := by
  rw [phi, Finset.prod_ne_zero_iff]
  intro m _
  exact qfact_ne_zero hq0 hq1 m

private lemma prod_k_telescope {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    ∏ k ∈ Finset.Icc 1 t, (1 - q ^ (a + k)) / (1 - q ^ (a + k - 1)) =
      qint q (a + t) / qint q a := by
  induction t with
  | zero =>
    simp [qint_ne_zero hq0 hq1 ha]
  | succ t ih =>
    rw [show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) from by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp), ih]
    have hq_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
    rw [show a + (t + 1) - 1 = a + t by omega, show a + (t + 1) = a + t + 1 by omega]
    have h1 : 1 - q ^ (a + t) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).ne'
    have h2 : 1 - q ^ a ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).ne'
    simp only [qint]
    field_simp

private lemma prod_qint_Icc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a s : ℕ) :
    ∏ j ∈ Finset.Icc 1 s, qint q (a + j) = qfact q (a + s) / qfact q a := by
  induction s with
  | zero =>
    simp [qfact_ne_zero hq0 hq1 a]
  | succ s ih =>
    rw [show Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp), ih]
    have hqfact : qfact q (a + (s + 1)) = qint q (a + s + 1) * qfact q (a + s) := by
      rw [qfact, qfact, show Finset.Icc 1 (a + (s + 1)) = insert (a + s + 1) (Finset.Icc 1 (a + s)) from by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.prod_insert (by simp)]
    have hne : qfact q a ≠ 0 := qfact_ne_zero hq0 hq1 a
    rw [hqfact, show a + (s + 1) = a + s + 1 by omega]
    field_simp

private lemma prod_qfact_Icc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (r a : ℕ) :
    ∏ i ∈ Finset.Icc 1 r, qfact q (i - 1 + a) = phi q (r + a) / phi q a := by
  induction r with
  | zero =>
    simp [phi_ne_zero hq0 hq1 a]
  | succ r ih =>
    rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) from by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp), ih]
    have hphi : phi q (r + 1 + a) = qfact q (r + a) * phi q (r + a) := by
      rw [phi, phi, show r + 1 + a = (r + a) + 1 by omega, Finset.prod_range_succ, mul_comm]
    have hne : phi q a ≠ 0 := phi_ne_zero hq0 hq1 a
    rw [hphi, show r + 1 - 1 + a = r + a by omega]
    field_simp
end

theorem OMA.solution : type_of% @OMA.S_mo_416255.main := by
  intro q hq0 hq1 r s t
  have hbox : box q r s t =
      (∏ i ∈ Finset.Icc 1 r, ∏ j ∈ Finset.Icc 1 s, qint q (i + j - 1 + t)) /
      (∏ i ∈ Finset.Icc 1 r, ∏ j ∈ Finset.Icc 1 s, qint q (i + j - 1)) := by
    rw [box, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hij : 1 ≤ i + j - 1 := by omega
    have hcongr : ∏ k ∈ Finset.Icc 1 t, (1 - q ^ (i + j + k - 1)) / (1 - q ^ (i + j + k - 2)) =
        ∏ k ∈ Finset.Icc 1 t, (1 - q ^ (i + j - 1 + k)) / (1 - q ^ (i + j - 1 + k - 1)) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [show i + j + k - 1 = i + j - 1 + k by omega,
        show i + j + k - 2 = i + j - 1 + k - 1 by omega]
    rw [hcongr, prod_k_telescope hq0 hq1 hij t]
  rw [hbox]
  have hnum : (∏ i ∈ Finset.Icc 1 r, ∏ j ∈ Finset.Icc 1 s, qint q (i + j - 1 + t)) =
      (phi q (r + s + t) / phi q (s + t)) / (phi q (r + t) / phi q t) := by
    have h1 : (∏ i ∈ Finset.Icc 1 r, ∏ j ∈ Finset.Icc 1 s, qint q (i + j - 1 + t)) =
        ∏ i ∈ Finset.Icc 1 r, (qfact q (i - 1 + (s + t)) / qfact q (i - 1 + t)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hcongr : ∏ j ∈ Finset.Icc 1 s, qint q (i + j - 1 + t) =
          ∏ j ∈ Finset.Icc 1 s, qint q ((i - 1 + t) + j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 1; omega
      rw [hcongr, prod_qint_Icc hq0 hq1 (i - 1 + t) s,
        show i - 1 + t + s = i - 1 + (s + t) by omega]
    rw [h1, Finset.prod_div_distrib, prod_qfact_Icc hq0 hq1 r (s + t),
      prod_qfact_Icc hq0 hq1 r t, show r + (s + t) = r + s + t by omega]
  have hden : (∏ i ∈ Finset.Icc 1 r, ∏ j ∈ Finset.Icc 1 s, qint q (i + j - 1)) =
      (phi q (r + s) / phi q s) / (phi q r / phi q 0) := by
    have h1 : (∏ i ∈ Finset.Icc 1 r, ∏ j ∈ Finset.Icc 1 s, qint q (i + j - 1)) =
        ∏ i ∈ Finset.Icc 1 r, (qfact q (i - 1 + s) / qfact q (i - 1 + 0)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hcongr : ∏ j ∈ Finset.Icc 1 s, qint q (i + j - 1) =
          ∏ j ∈ Finset.Icc 1 s, qint q ((i - 1 + 0) + j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 1; omega
      rw [hcongr, prod_qint_Icc hq0 hq1 (i - 1 + 0) s,
        show i - 1 + 0 + s = i - 1 + s by omega]
    rw [h1, Finset.prod_div_distrib, prod_qfact_Icc hq0 hq1 r s,
      prod_qfact_Icc hq0 hq1 r 0, add_zero]
  rw [hnum, hden]
  have hphi0 : phi q 0 = 1 := by simp [phi]
  have hne1 : phi q (r + s) ≠ 0 := phi_ne_zero hq0 hq1 _
  have hne2 : phi q (r + t) ≠ 0 := phi_ne_zero hq0 hq1 _
  have hne3 : phi q (s + t) ≠ 0 := phi_ne_zero hq0 hq1 _
  have hne4 : phi q r ≠ 0 := phi_ne_zero hq0 hq1 _
  have hne5 : phi q s ≠ 0 := phi_ne_zero hq0 hq1 _
  have hne6 : phi q t ≠ 0 := phi_ne_zero hq0 hq1 _
  rw [hphi0]
  field_simp
