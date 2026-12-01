import OMAStatements.S_mo_240078

open OMA.S_mo_240078
open scoped unitInterval

noncomputable section

private def elemSubmonoid (n : ℕ) (R : Type*) [CommRing R] :
    Submonoid (Matrix (Fin n) (Fin n) R) :=
  Submonoid.closure {A | ∃ (i j : Fin n) (c : R), i ≠ j ∧ A = Matrix.transvection i j c}

private lemma transvection_mem_elem {n : ℕ} {R : Type*} [CommRing R]
    {i j : Fin n} (hij : i ≠ j) (c : R) :
    Matrix.transvection i j c ∈ elemSubmonoid n R :=
  Submonoid.subset_closure ⟨i, j, c, hij, rfl⟩

private lemma elem_has_inv {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A ∈ elemSubmonoid n R) :
    ∃ B ∈ elemSubmonoid n R, B * A = 1 ∧ A * B = 1 := by
  induction hA using Submonoid.closure_induction with
  | mem X hX =>
    rcases hX with ⟨i, j, c, hij, rfl⟩
    refine ⟨Matrix.transvection i j (-c), transvection_mem_elem hij (-c), ?_, ?_⟩
    · simp [Matrix.transvection_mul_transvection_same _ _ hij]
    · simp [Matrix.transvection_mul_transvection_same _ _ hij]
  | one =>
    exact ⟨1, (elemSubmonoid n R).one_mem, Matrix.one_mul 1, Matrix.mul_one 1⟩
  | mul X Y _ _ ihX ihY =>
    rcases ihX with ⟨BX, hBX, hBX1, hBX2⟩
    rcases ihY with ⟨BY, hBY, hBY1, hBY2⟩
    refine ⟨BY * BX, (elemSubmonoid n R).mul_mem hBY hBX, ?_, ?_⟩
    · calc
        (BY * BX) * (X * Y) = BY * (BX * X) * Y := by simp [Matrix.mul_assoc]
        _ = 1 := by simp [hBX1, hBY1]
    · calc
        (X * Y) * (BY * BX) = X * (Y * BY) * BX := by simp [Matrix.mul_assoc]
        _ = 1 := by simp [hBY2, hBX2]

private lemma mul_left_elem_iff {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : A ∈ elemSubmonoid n R) :
    A * B ∈ elemSubmonoid n R ↔ B ∈ elemSubmonoid n R := by
  constructor
  · intro hAB
    obtain ⟨A', hA', hA'1, _⟩ := elem_has_inv hA
    have hEq : B = A' * (A * B) := by rw [← Matrix.mul_assoc, hA'1, Matrix.one_mul]
    rw [hEq]
    exact (elemSubmonoid n R).mul_mem hA' hAB
  · intro hB
    exact (elemSubmonoid n R).mul_mem hA hB

private lemma mul_right_elem_iff {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hB : B ∈ elemSubmonoid n R) :
    A * B ∈ elemSubmonoid n R ↔ A ∈ elemSubmonoid n R := by
  constructor
  · intro hAB
    obtain ⟨B', hB', _, hB'2⟩ := elem_has_inv hB
    have hEq : A = (A * B) * B' := by rw [Matrix.mul_assoc, hB'2, Matrix.mul_one]
    rw [hEq]
    exact (elemSubmonoid n R).mul_mem hAB hB'
  · intro hA
    exact (elemSubmonoid n R).mul_mem hA hB

private lemma list_prod_mem_elem {n : ℕ} {R : Type*} [CommRing R]
    {L : List (Matrix (Fin n) (Fin n) R)} (hL : ∀ A ∈ L, A ∈ elemSubmonoid n R) :
    L.prod ∈ elemSubmonoid n R := by
  induction L with
  | nil => exact (elemSubmonoid n R).one_mem
  | cons A L ih =>
    simp only [List.prod_cons]
    exact (elemSubmonoid n R).mul_mem (hL A (by simp)) (ih fun B hB => hL B (by simp [hB]))

private lemma mapMatrix_mem_elem {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {M : Matrix (Fin n) (Fin n) R} (hM : M ∈ elemSubmonoid n R) :
    f.mapMatrix M ∈ elemSubmonoid n S := by
  induction hM using Submonoid.closure_induction with
  | mem X hX =>
    rcases hX with ⟨i, j, c, hij, rfl⟩
    have htr : f.mapMatrix (Matrix.transvection i j c) = Matrix.transvection i j (f c) := by
      ext a b
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transvection, Matrix.one_apply,
        Matrix.single_apply]
      split_ifs <;> simp
    rw [htr]
    exact transvection_mem_elem hij (f c)
  | one =>
    simpa using (elemSubmonoid n S).one_mem
  | mul A B _ _ hA hB =>
    rw [map_mul]
    exact (elemSubmonoid n S).mul_mem hA hB

private def swapMat {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) (c : Rˣ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.transvection i j (c : R) *
    Matrix.transvection j i (-(c⁻¹ : Rˣ) : R) *
    Matrix.transvection i j (c : R)

private lemma swapMat_apply {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j)
    (c : Rˣ) (a b : Fin n) :
    swapMat i j c a b =
      if a = i then (if b = j then (c : R) else 0)
      else if a = j then (if b = i then -(c⁻¹ : Rˣ) else 0)
      else if a = b then 1 else 0 := by
  have h1 : ∀ x y : Fin n,
      (Matrix.transvection j i (-(c⁻¹ : Rˣ) : R) * Matrix.transvection i j (c : R)) x y =
        if x = i then (if y = i then 1 else if y = j then (c : R) else 0)
        else if x = j then (if y = i then -(c⁻¹ : Rˣ) else 0)
        else if x = y then 1 else 0 := by
    intro x y
    by_cases hxj : x = j
    · rw [hxj, Matrix.transvection_mul_apply_same]
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      by_cases hyi : y = i <;> by_cases hyj : y = j
      · exact absurd (hyi.symm.trans hyj) hij
      · simp [hij.symm, hyi]
      · simp [hij, hij.symm, hyj, Units.inv_mul]
      · simp [hij, hij.symm, hyi, Ne.symm hyi, Ne.symm hyj]
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hxj]
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      by_cases hxi : x = i
      · rw [hxi]
        by_cases hyi : y = i <;> by_cases hyj : y = j
        · exact absurd (hyi.symm.trans hyj) hij
        · simp [hij.symm, hyi]
        · simp [hij, hij.symm, hyj]
        · simp [hyi, Ne.symm hyi, hyj, Ne.symm hyj]
      · simp [hxi, hxj, Ne.symm hxi]
  dsimp only [swapMat]
  rw [Matrix.mul_assoc]
  by_cases hai : a = i
  · rw [hai, Matrix.transvection_mul_apply_same, h1 i b, h1 j b]
    by_cases hba : b = i <;> by_cases hbj : b = j
    · exact absurd (hba.symm.trans hbj) hij
    · rw [hba]; simp [hij, hij.symm, hbj, Units.mul_inv]
    · rw [hbj]; simp [hij, hij.symm]
    · simp [hij, hij.symm, hba, hbj]
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hai, h1 a b]
    simp [hai]

private def diagPair {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) (u : Rˣ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun a => if a = i then (u : R) else if a = j then ((u⁻¹ : Rˣ) : R) else 1

private lemma diagPair_eq_swapMat {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j)
    (u : Rˣ) :
    diagPair i j u = swapMat i j u * swapMat i j (-1) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [diagPair, Matrix.diagonal_apply]
  have hr : ∀ x,
      swapMat i j u a x * swapMat i j (-1) x b =
        if a = i then
          if x = j then (u : R) * (if b = i then 1 else 0) else 0
        else if a = j then
          if x = i then ((u⁻¹ : Rˣ) : R) * (if b = j then 1 else 0) else 0
        else
          if x = a then (if b = a then 1 else 0) else 0 := by
    intro x
    rw [swapMat_apply hij u a x, swapMat_apply hij (-1) x b]
    by_cases hai : a = i
    · subst hai
      by_cases hxj : x = j
      · subst hxj
        simp [hij.symm]
      · simp [hxj]
    · by_cases haj : a = j
      · subst haj
        by_cases hxi : x = i
        · subst hxi
          simp [hij, hai]
        · simp [hxi, hai]
      · by_cases hxa : x = a
        · subst hxa
          simp [hai, haj, eq_comm]
        · simp [hai, haj, hxa, Ne.symm hxa]
  simp_rw [hr]
  by_cases hai : a = i
  · subst hai
    simp [Finset.sum_ite_eq', eq_comm]
  · by_cases haj : a = j
    · subst haj
      simp [Finset.sum_ite_eq', hai, eq_comm]
    · simp [Finset.sum_ite_eq', hai, haj, eq_comm]

private lemma diagPair_mem_elem {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j)
    (u : Rˣ) : diagPair i j u ∈ elemSubmonoid n R := by
  rw [diagPair_eq_swapMat hij u]
  have hswap : ∀ c : Rˣ, swapMat i j c ∈ elemSubmonoid n R := fun c =>
    (elemSubmonoid n R).mul_mem
      ((elemSubmonoid n R).mul_mem (transvection_mem_elem hij (c : R))
        (transvection_mem_elem hij.symm _))
      (transvection_mem_elem hij (c : R))
  exact (elemSubmonoid n R).mul_mem (hswap u) (hswap (-1))

private def blockCons1 {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => A i' j') j) i

@[simp]
private lemma blockCons1_one {n : ℕ} {R : Type*} [CommRing R] :
    blockCons1 (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [blockCons1]
    | succ j' => simp [blockCons1, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
  | succ i' =>
    cases j using Fin.cases with
    | zero => simp [blockCons1, Matrix.one_apply, Fin.succ_ne_zero i']
    | succ j' => simp [blockCons1, Matrix.one_apply, Fin.succ_inj]

private lemma blockCons1_mul {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    blockCons1 (A * B) = blockCons1 A * blockCons1 B := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [blockCons1, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma blockCons1_transvection {n : ℕ} {R : Type*} [CommRing R]
    (i j : Fin n) (c : R) :
    blockCons1 (Matrix.transvection i j c) = Matrix.transvection i.succ j.succ c := by
  ext a b
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero =>
      simp [blockCons1, Matrix.transvection, Matrix.one_apply, Matrix.single_apply,
        (Fin.succ_ne_zero i).symm]
    | succ b' =>
      simp [blockCons1, Matrix.transvection, Matrix.one_apply, Matrix.single_apply,
        (Fin.succ_ne_zero b').symm, (Fin.succ_ne_zero i).symm]
  | succ a' =>
    cases b using Fin.cases with
    | zero =>
      simp [blockCons1, Matrix.transvection, Matrix.one_apply, Matrix.single_apply,
        Fin.succ_ne_zero a', (Fin.succ_ne_zero j).symm]
    | succ b' =>
      simp [blockCons1, Matrix.transvection, Matrix.one_apply, Matrix.single_apply, Fin.succ_inj]

private lemma blockCons1_mem_elem {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A ∈ elemSubmonoid n R) :
    blockCons1 A ∈ elemSubmonoid (n + 1) R := by
  induction hA using Submonoid.closure_induction with
  | mem X hX =>
    rcases hX with ⟨i, j, c, hij, rfl⟩
    rw [blockCons1_transvection]
    exact transvection_mem_elem (fun h => hij (Fin.succ_inj.mp h)) c
  | one =>
    rw [blockCons1_one]
    exact (elemSubmonoid (n + 1) R).one_mem
  | mul X Y _ _ hX hY =>
    rw [blockCons1_mul]
    exact (elemSubmonoid (n + 1) R).mul_mem hX hY

private lemma det_blockCons1 {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix.det (blockCons1 A) = Matrix.det A := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h0 : Matrix.submatrix (blockCons1 A) Fin.succ Fin.succ = A := by
    ext i j
    simp [blockCons1]
  have h00 : blockCons1 A 0 0 = 1 := rfl
  have h0s : ∀ x : Fin n, blockCons1 A 0 x.succ = 0 := fun _ => rfl
  simp [Fin.succAbove_zero, h0, h00, h0s]

private lemma diagonal_mem_elem_of_det_one {𝕜 : Type*} [Field 𝕜] :
    ∀ (n : ℕ) (D : Fin n → 𝕜), Matrix.det (Matrix.diagonal D) = 1 →
      Matrix.diagonal D ∈ elemSubmonoid n 𝕜 := by
  intro n
  induction n with
  | zero =>
    intro D _
    have h1 : Matrix.diagonal D = 1 := by ext i; exact Fin.elim0 i
    rw [h1]
    exact (elemSubmonoid 0 𝕜).one_mem
  | succ n ih =>
    cases n with
    | zero =>
      intro D hdet
      rw [Matrix.det_diagonal, Fin.prod_univ_one] at hdet
      have h1 : Matrix.diagonal D = 1 := by
        ext i j
        fin_cases i; fin_cases j
        simp [hdet]
      rw [h1]
      exact (elemSubmonoid 1 𝕜).one_mem
    | succ m =>
      intro D hdet
      rw [Matrix.det_diagonal] at hdet
      have hne0 : ∀ i : Fin (m + 2), D i ≠ 0 := by
        intro i hi
        have hp : ∏ j : Fin (m + 2), D j = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hi
        rw [hdet] at hp
        exact zero_ne_one hp.symm
      let u : 𝕜ˣ := Units.mk0 (D 0) (hne0 0)
      let D' : Fin (m + 1) → 𝕜 := fun i =>
        if i = 0 then D 0 * D 1 else D i.succ
      have hdet' : Matrix.det (Matrix.diagonal D') = 1 := by
        rw [Matrix.det_diagonal, Fin.prod_univ_succ]
        have hp : ∏ j : Fin m, D' j.succ = ∏ j : Fin m, D j.succ.succ := by
          refine Finset.prod_congr rfl fun j _ => ?_
          simp [D']
        rw [hp]
        simp only [D', ↓reduceIte]
        have horig : ∏ j : Fin (m + 2), D j = D 0 * (D 1 * ∏ j : Fin m, D j.succ.succ) := by
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
          rfl
        rw [mul_assoc, ← horig]
        exact hdet
      have hdiag' : Matrix.diagonal D' ∈ elemSubmonoid (m + 1) 𝕜 := ih D' hdet'
      have hmul : diagPair (0 : Fin (m + 2)) (Fin.succ 0) u⁻¹ * Matrix.diagonal D =
          blockCons1 (Matrix.diagonal D') := by
        ext a b
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero =>
            dsimp only [diagPair, blockCons1, u]
            rw [Matrix.diagonal_mul, if_pos rfl, Matrix.diagonal_apply_eq,
              Matrix.of_apply, Fin.cases_zero, Fin.cases_zero]
            exact inv_mul_cancel₀ (hne0 0)
          | succ b' =>
            dsimp only [diagPair, blockCons1]
            rw [Matrix.diagonal_mul, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero b').symm,
              mul_zero, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
        | succ a' =>
          cases b using Fin.cases with
          | zero => simp [diagPair, blockCons1]
          | succ b' =>
            by_cases ha0 : a' = 0
            · subst ha0
              by_cases hb0 : b' = 0
              · subst hb0
                dsimp only [diagPair, blockCons1]
                rw [Matrix.diagonal_mul, Matrix.diagonal_apply_eq,
                  if_neg (Fin.succ_ne_zero (0 : Fin (m + 1))), if_pos rfl, inv_inv,
                  Matrix.of_apply, Fin.cases_succ, Fin.cases_succ, Matrix.diagonal_apply_eq]
                simp [u, D']
              · dsimp only [diagPair, blockCons1]
                rw [Matrix.diagonal_mul,
                  Matrix.diagonal_apply_ne _ (fun h => hb0 (Fin.succ_inj.mp h).symm),
                  mul_zero, Matrix.of_apply, Fin.cases_succ, Fin.cases_succ,
                  Matrix.diagonal_apply_ne _ (Ne.symm hb0)]
            · by_cases hab : a' = b'
              · subst hab
                simp [diagPair, blockCons1, D', ha0,
                  show a'.succ ≠ (1 : Fin (m + 2)) from fun h => ha0 (Fin.succ_inj.mp h)]
              · simp [diagPair, blockCons1, D', hab]
      rw [← mul_left_elem_iff (diagPair_mem_elem (Fin.succ_ne_zero (0 : Fin (m + 1))).symm u⁻¹), hmul]
      exact blockCons1_mem_elem hdiag'

private lemma field_sl_mem_elem {n : ℕ} {𝕜 : Type*} [Field 𝕜]
    (M : Matrix.SpecialLinearGroup (Fin n) 𝕜) :
    (M : Matrix (Fin n) (Fin n) 𝕜) ∈ elemSubmonoid n 𝕜 := by
  obtain ⟨L, L', D, hM⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal_aux (Fin n)
      (M : Matrix (Fin n) (Fin n) 𝕜)
  have hL : (L.map Matrix.TransvectionStruct.toMatrix).prod ∈ elemSubmonoid n 𝕜 :=
    list_prod_mem_elem fun A hA => by
      rcases List.mem_map.mp hA with ⟨t, _, rfl⟩
      exact transvection_mem_elem t.hij t.c
  have hL' : (L'.map Matrix.TransvectionStruct.toMatrix).prod ∈ elemSubmonoid n 𝕜 :=
    list_prod_mem_elem fun A hA => by
      rcases List.mem_map.mp hA with ⟨t, _, rfl⟩
      exact transvection_mem_elem t.hij t.c
  have hdetD : Matrix.det (Matrix.diagonal D) = 1 := by
    rw [← hM, Matrix.det_mul, Matrix.det_mul,
      Matrix.TransvectionStruct.det_toMatrix_prod,
      Matrix.TransvectionStruct.det_toMatrix_prod, M.det_coe, one_mul, mul_one]
  have hdiag : (L.map Matrix.TransvectionStruct.toMatrix).prod *
      (M : Matrix (Fin n) (Fin n) 𝕜) *
      (L'.map Matrix.TransvectionStruct.toMatrix).prod ∈ elemSubmonoid n 𝕜 := by
    rw [hM]
    exact diagonal_mem_elem_of_det_one n D hdetD
  exact (mul_left_elem_iff hL).mp ((mul_right_elem_iff hL').mp hdiag)

private def rowClearProd {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R) :
    List (Fin n) → Matrix (Fin (n + 1)) (Fin (n + 1)) R
  | [] => 1
  | i :: l => Matrix.transvection i.succ 0 (c i) * rowClearProd c l

private lemma rowClearProd_mem_elem {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R)
    (l : List (Fin n)) : rowClearProd c l ∈ elemSubmonoid (n + 1) R := by
  induction l with
  | nil => exact (elemSubmonoid (n + 1) R).one_mem
  | cons i l ih =>
    exact (elemSubmonoid (n + 1) R).mul_mem (transvection_mem_elem (Fin.succ_ne_zero i) (c i)) ih

private lemma rowClearProd_zero {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R)
    (l : List (Fin n)) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (b : Fin (n + 1)) :
    (rowClearProd c l * M) 0 b = M 0 b := by
  induction l with
  | nil => simp [rowClearProd]
  | cons i l ih =>
    rw [rowClearProd, Matrix.mul_assoc,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ (Fin.succ_ne_zero i).symm, ih]

private lemma rowClearProd_succ {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R)
    {l : List (Fin n)} (hl : l.Nodup) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i : Fin n) (b : Fin (n + 1)) :
    (rowClearProd c l * M) i.succ b = if i ∈ l then M i.succ b + c i * M 0 b else M i.succ b := by
  induction l with
  | nil => simp [rowClearProd]
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [rowClearProd, Matrix.mul_assoc]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.transvection_mul_apply_same, ih hl.2, rowClearProd_zero]
      simp [hl.1]
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (fun h => hij (Fin.succ_inj.mp h)),
        ih hl.2]
      simp [hij]

private def colClearProd {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R) :
    List (Fin n) → Matrix (Fin (n + 1)) (Fin (n + 1)) R
  | [] => 1
  | j :: l => colClearProd c l * Matrix.transvection 0 j.succ (c j)

private lemma colClearProd_mem_elem {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R)
    (l : List (Fin n)) : colClearProd c l ∈ elemSubmonoid (n + 1) R := by
  induction l with
  | nil => exact (elemSubmonoid (n + 1) R).one_mem
  | cons j l ih =>
    exact (elemSubmonoid (n + 1) R).mul_mem ih
      (transvection_mem_elem (Fin.succ_ne_zero j).symm (c j))

private lemma colClearProd_zero {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R)
    (l : List (Fin n)) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (a : Fin (n + 1)) :
    (M * colClearProd c l) a 0 = M a 0 := by
  induction l with
  | nil => simp [colClearProd]
  | cons j l ih =>
    rw [colClearProd, ← Matrix.mul_assoc,
      Matrix.mul_transvection_apply_of_ne _ _ _ _ (Fin.succ_ne_zero j).symm, ih]

private lemma colClearProd_succ {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R)
    {l : List (Fin n)} (hl : l.Nodup) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (a : Fin (n + 1)) (j : Fin n) :
    (M * colClearProd c l) a j.succ = if j ∈ l then M a j.succ + c j * M a 0 else M a j.succ := by
  induction l with
  | nil => simp [colClearProd]
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    rw [colClearProd, ← Matrix.mul_assoc]
    by_cases hjk : j = k
    · subst hjk
      rw [Matrix.mul_transvection_apply_same, ih hl.2, colClearProd_zero]
      simp [hl.1]
    · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ (fun h => hjk (Fin.succ_inj.mp h)),
        ih hl.2]
      simp [hjk]

private abbrev D2 : Type := Metric.closedBall (0 : ℂ) 1

private instance : CompactSpace D2 :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)

private instance : Nonempty D2 := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩

private abbrev R2 : Type := C(D2, ℝ)

private def constRingHom : ℝ →+* R2 where
  toFun x := ContinuousMap.const D2 x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma near_id_mem_elem :
    ∀ (n : ℕ), 1 ≤ n → ∀ (M : Matrix.SpecialLinearGroup (Fin n) R2),
      (∀ i j (z : D2), |(M i j) z - (if i = j then 1 else 0)| < 1 / (4 : ℝ) ^ n) →
      (M : Matrix (Fin n) (Fin n) R2) ∈ elemSubmonoid n R2 := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ n ih =>
    cases n with
    | zero =>
      intro _ M _
      have hdet : M 0 0 = 1 := by
        have := M.det_coe
        simpa using this
      have h1 : (M : Matrix (Fin 1) (Fin 1) R2) = 1 := by
        apply Matrix.ext
        intro i j
        fin_cases i; fin_cases j
        exact hdet
      rw [h1]
      exact (elemSubmonoid 1 R2).one_mem
    | succ m =>
      intro _ M hM
      let n1 := m + 1
      have hm_ge1 : 1 ≤ n1 := by omega
      have hε_le : (1 / (4 : ℝ) ^ (n1 + 1)) ≤ 1 / 16 := by
        have h4 : (16 : ℝ) ≤ (4 : ℝ) ^ (n1 + 1) := by
          have : (4 : ℝ) ^ 2 ≤ (4 : ℝ) ^ (n1 + 1) := by
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at this ⊢
          exact this
        exact one_div_le_one_div_of_le (by norm_num) h4
      have h00_pos : ∀ z : D2, (15 / 16 : ℝ) < (M 0 0) z := fun z => by
        have h := hM 0 0 z
        simp only [↓reduceIte] at h
        have h1 := (abs_lt.mp h).1
        linarith
      have h00_ne0 : ∀ z : D2, (M 0 0) z ≠ 0 := fun z => (by linarith [h00_pos z] : (0 : ℝ) < (M 0 0) z).ne'
      let uinv : R2 := ⟨fun z => ((M 0 0) z)⁻¹, (M 0 0).continuous.inv₀ h00_ne0⟩
      let u : R2ˣ := ⟨M 0 0, uinv, by ext z; simp [uinv, h00_ne0 z], by ext z; simp [uinv, h00_ne0 z]⟩
      let L := rowClearProd (fun i : Fin n1 => -M i.succ 0 * ((u⁻¹ : R2ˣ) : R2)) (List.finRange n1)
      let U := colClearProd (fun j : Fin n1 => -((u⁻¹ : R2ˣ) : R2) * M 0 j.succ) (List.finRange n1)
      let M₁ := L * (M : Matrix (Fin (n1 + 1)) (Fin (n1 + 1)) R2)
      let M' := M₁ * U
      have hM₁_zero : ∀ b, M₁ 0 b = M 0 b := fun b =>
        rowClearProd_zero _ _ _ b
      have hM₁_succ : ∀ (i : Fin n1) b, M₁ i.succ b = M i.succ b - M i.succ 0 * ((u⁻¹ : R2ˣ) : R2) * M 0 b := by
        intro i b
        dsimp only [M₁, L]
        rw [rowClearProd_succ _ (List.nodup_finRange n1) _ i b, if_pos (List.mem_finRange i)]
        ring
      have hM'_00 : M' 0 0 = (u : R2) := by
        dsimp only [M', U]
        rw [colClearProd_zero, hM₁_zero]
      have hM'_succ0 : ∀ i : Fin n1, M' i.succ 0 = 0 := by
        intro i
        dsimp only [M', U]
        rw [colClearProd_zero, hM₁_succ i 0]
        ext z
        simp [u, uinv, h00_ne0 z]
      have hM'_0succ : ∀ j : Fin n1, M' 0 j.succ = 0 := by
        intro j
        dsimp only [M', U]
        rw [colClearProd_succ _ (List.nodup_finRange n1) _ 0 j, if_pos (List.mem_finRange j),
          hM₁_zero, hM₁_zero]
        ext z
        simp only [ContinuousMap.coe_add, ContinuousMap.coe_neg, ContinuousMap.coe_mul,
          ContinuousMap.coe_zero, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.zero_apply]
        have hne := h00_ne0 z
        have huinv_z : (((u⁻¹ : R2ˣ) : R2) z) = ((M 0 0) z)⁻¹ := rfl
        rw [huinv_z]
        field_simp [hne]
        ring
      have hM'_succ : ∀ i j : Fin n1,
          M' i.succ j.succ = M i.succ j.succ - M i.succ 0 * ((u⁻¹ : R2ˣ) : R2) * M 0 j.succ := by
        intro i j
        dsimp only [M', U]
        rw [colClearProd_succ _ (List.nodup_finRange n1) _ i.succ j, if_pos (List.mem_finRange j)]
        have hi0 : M₁ i.succ 0 = 0 := by
          rw [hM₁_succ i 0]
          ext z
          simp [u, uinv, h00_ne0 z]
        rw [hi0, mul_zero, add_zero, hM₁_succ i j.succ]
      let W : Matrix (Fin (n1 + 1)) (Fin (n1 + 1)) R2 := diagPair 0 1 u⁻¹
      let N : Matrix (Fin n1) (Fin n1) R2 := Matrix.of fun i j =>
        if i = 0 then (u : R2) * M' 1 j.succ else M' i.succ j.succ
      have hWM' : W * M' = blockCons1 N := by
        apply Matrix.ext
        intro a b
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero =>
            simp [W, diagPair, blockCons1, hM'_00, Units.inv_mul]
          | succ b' =>
            simp [W, diagPair, blockCons1, hM'_0succ b']
        | succ a' =>
          cases b using Fin.cases with
          | zero =>
            by_cases ha0 : a' = 0
            · subst ha0
              dsimp only [W, diagPair, blockCons1]
              rw [Matrix.diagonal_mul]
              have h10 : (1 : Fin (n1 + 1)) ≠ 0 := Fin.succ_ne_zero (0 : Fin n1)
              have hM10 : M' 1 0 = 0 := hM'_succ0 0
              rw [show (0 : Fin n1).succ = (1 : Fin (n1 + 1)) from rfl,
                if_neg h10, if_pos rfl, hM10, mul_zero]
              change (0 : R2) =
                Matrix.of (fun i j => Fin.cases (Fin.cases (1 : R2) (fun _ => 0) j)
                  (fun i' => Fin.cases 0 (fun j' => N i' j') j) i) (0 : Fin n1).succ 0
              rw [Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
            · simp [W, diagPair, blockCons1, hM'_succ0 a', Fin.succ_inj, ha0,
                show a'.succ ≠ 1 from fun h => ha0 (Fin.succ_inj.mp h)]
          | succ b' =>
            by_cases ha0 : a' = 0
            · subst ha0
              dsimp only [W, diagPair, blockCons1]
              rw [Matrix.diagonal_mul]
              have h10 : (1 : Fin (n1 + 1)) ≠ 0 := Fin.succ_ne_zero (0 : Fin n1)
              rw [show (0 : Fin n1).succ = (1 : Fin (n1 + 1)) from rfl,
                if_neg h10, if_pos rfl, inv_inv]
              change (u : R2) * M' 1 b'.succ =
                Matrix.of (fun i j => Fin.cases (Fin.cases (1 : R2) (fun _ => 0) j)
                  (fun i' => Fin.cases 0 (fun j' => N i' j') j) i) (0 : Fin n1).succ b'.succ
              rw [Matrix.of_apply, Fin.cases_succ, Fin.cases_succ]
              simp [N]
            · simp [W, diagPair, blockCons1, N, Fin.succ_inj, ha0,
                show a'.succ ≠ 1 from fun h => ha0 (Fin.succ_inj.mp h)]
      have hL_mem : L ∈ elemSubmonoid (n1 + 1) R2 := rowClearProd_mem_elem _ _
      have hU_mem : U ∈ elemSubmonoid (n1 + 1) R2 := colClearProd_mem_elem _ _
      have hW_mem : W ∈ elemSubmonoid (n1 + 1) R2 :=
        diagPair_mem_elem (Fin.succ_ne_zero (0 : Fin n1)).symm u⁻¹
      have hdetL : Matrix.det L = 1 := by
        have h : ∀ l, Matrix.det (rowClearProd (fun i : Fin n1 => -M i.succ 0 * ((u⁻¹ : R2ˣ) : R2)) l) = 1 := by
          intro l
          induction l with
          | nil => simp [rowClearProd]
          | cons i l ih_l =>
            simp only [rowClearProd, Matrix.det_mul,
              Matrix.det_transvection_of_ne _ _ (Fin.succ_ne_zero i), ih_l, one_mul]
        exact h _
      have hdetU : Matrix.det U = 1 := by
        have h : ∀ l, Matrix.det (colClearProd (fun j : Fin n1 => -((u⁻¹ : R2ˣ) : R2) * M 0 j.succ) l) = 1 := by
          intro l
          induction l with
          | nil => simp [colClearProd]
          | cons j l ih_l =>
            simp only [colClearProd, Matrix.det_mul,
              Matrix.det_transvection_of_ne _ _ (Fin.succ_ne_zero j).symm, ih_l, one_mul]
        exact h _
      have hdetW : Matrix.det W = 1 := by
        simp [W, diagPair, Matrix.det_diagonal]
        have hprod1 : (∏ a : Fin m, if a.succ.succ = (1 : Fin (m + 1 + 1)) then (u : R2) else 1) = 1 :=
          Finset.prod_eq_one fun a _ =>
            if_neg (fun h => Fin.succ_ne_zero a (Fin.succ_inj.mp h))
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp [show (0 : Fin (m + 1)).succ = (1 : Fin (m + 1 + 1)) from rfl,
          Fin.succ_ne_zero, hprod1, Units.inv_mul]
      have hdetN : Matrix.det N = 1 := by
        rw [← det_blockCons1 N, ← hWM']
        simp [M', M₁, Matrix.det_mul, hdetW, hdetL, hdetU, M.det_coe]
      let NSL : Matrix.SpecialLinearGroup (Fin n1) R2 := ⟨N, hdetN⟩
      have hN_bound : ∀ i j (z : D2), |(NSL i j) z - (if i = j then 1 else 0)| < 1 / (4 : ℝ) ^ n1 := by
        intro i j z
        let ε : ℝ := 1 / (4 : ℝ) ^ (n1 + 1)
        have hε_pos : 0 < ε := by positivity
        have hε_16 : ε ≤ 1 / 16 := hε_le
        have hpow_eq : (1 / (4 : ℝ) ^ n1) = 4 * ε := by
          dsimp only [ε]
          rw [pow_succ]
          ring
        rw [hpow_eq]
        have huinv : |((u⁻¹ : R2ˣ) : R2) z| < 16 / 15 := by
          have hp := h00_pos z
          have heq : ((u⁻¹ : R2ˣ) : R2) z = ((M 0 0) z)⁻¹ := rfl
          rw [heq, abs_of_pos (inv_pos.mpr (by linarith))]
          rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
          linarith
        have hM00_le : |(M 0 0) z - 1| < ε := by
          simpa only [ε, ↓reduceIte] using hM 0 0 z
        have hM00_abs : |(M 0 0) z| < 1 + ε := by
          have := (abs_lt.mp hM00_le).1
          have := (abs_lt.mp hM00_le).2
          rw [abs_lt]
          constructor <;> linarith
        by_cases hi0 : i = 0
        · subst hi0
          have h10 : |(M 1 0) z| < ε := by
            have h := hM 1 0 z
            have hne : (1 : Fin (n1 + 1)) ≠ 0 := Fin.succ_ne_zero (0 : Fin n1)
            rwa [if_neg hne, sub_zero] at h
          have h0j : |(M 0 j.succ) z| < ε := by
            have h := hM 0 j.succ z
            rwa [if_neg (Fin.succ_ne_zero j).symm, sub_zero] at h
          have hN0j : (NSL 0 j) z = (M 0 0) z * (M 1 j.succ) z - (M 1 0) z * (M 0 j.succ) z := by
            dsimp only [NSL, N]
            rw [Matrix.of_apply, if_pos rfl]
            have h1s : M' 1 j.succ = M' (0 : Fin n1).succ j.succ := rfl
            rw [h1s, hM'_succ 0 j]
            have hu_eq : ((u : R2) z) = (M 0 0) z := rfl
            have hu_inv : (((u⁻¹ : R2ˣ) : R2) z) = ((M 0 0) z)⁻¹ := rfl
            have hcoe : ((u : R2) * (M (0 : Fin n1).succ j.succ -
                M (0 : Fin n1).succ 0 * ((u⁻¹ : R2ˣ) : R2) * M 0 j.succ)) z =
                (u : R2) z * ((M 1 j.succ) z - (M 1 0) z * ((u⁻¹ : R2ˣ) : R2) z * (M 0 j.succ) z) := rfl
            rw [hcoe, hu_eq, hu_inv]
            have hne := h00_ne0 z
            field_simp [hne]
          rw [hN0j]
          by_cases hj0 : 0 = j
          · subst hj0
            simp only [↓reduceIte]
            have h11 : |(M 1 1) z - 1| < ε := by
              simpa only [ε, ↓reduceIte] using hM 1 1 z
            have h11_abs : |(M 1 1) z| < 1 + ε := by
              have := (abs_lt.mp h11).1
              have := (abs_lt.mp h11).2
              rw [abs_lt]
              constructor <;> linarith
            calc
              |(M 0 0) z * (M 1 1) z - (M 1 0) z * (M 0 1) z - 1|
                  = |((M 0 0) z - 1) * (M 1 1) z + ((M 1 1) z - 1) - (M 1 0) z * (M 0 1) z| := by
                      ring_nf
              _ ≤ |((M 0 0) z - 1) * (M 1 1) z| + |(M 1 1) z - 1| + |(M 1 0) z * (M 0 1) z| :=
                    (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
              _ = |(M 0 0) z - 1| * |(M 1 1) z| + |(M 1 1) z - 1| + |(M 1 0) z| * |(M 0 1) z| := by
                    rw [abs_mul, abs_mul]
              _ < ε * (1 + ε) + ε + ε * ε := by
                    have hmul1 : |(M 0 0) z - 1| * |(M 1 1) z| < ε * (1 + ε) :=
                      mul_lt_mul'' hM00_le h11_abs (abs_nonneg _) (abs_nonneg _)
                    have hmul2 : |(M 1 0) z| * |(M 0 1) z| < ε * ε :=
                      mul_lt_mul'' h10 h0j (abs_nonneg _) (abs_nonneg _)
                    linarith
              _ ≤ 4 * ε := by nlinarith
          · rw [if_neg hj0, sub_zero]
            have h1j : |(M 1 j.succ) z| < ε := by
              have hne : (1 : Fin (n1 + 1)) ≠ j.succ := fun h =>
                hj0 (Fin.succ_inj.mp ((show (0 : Fin n1).succ = (1 : Fin (n1 + 1)) from rfl).trans h))
              have h := hM 1 j.succ z
              rwa [if_neg hne, sub_zero] at h
            calc
              |(M 0 0) z * (M 1 j.succ) z - (M 1 0) z * (M 0 j.succ) z|
                  ≤ |(M 0 0) z * (M 1 j.succ) z| + |(M 1 0) z * (M 0 j.succ) z| := abs_sub _ _
              _ = |(M 0 0) z| * |(M 1 j.succ) z| + |(M 1 0) z| * |(M 0 j.succ) z| := by
                    rw [abs_mul, abs_mul]
              _ < (1 + ε) * ε + ε * ε := by
                    have hmul1 : |(M 0 0) z| * |(M 1 j.succ) z| < (1 + ε) * ε :=
                      mul_lt_mul'' hM00_abs h1j (abs_nonneg _) (abs_nonneg _)
                    have hmul2 : |(M 1 0) z| * |(M 0 j.succ) z| < ε * ε :=
                      mul_lt_mul'' h10 h0j (abs_nonneg _) (abs_nonneg _)
                    linarith
              _ ≤ 4 * ε := by nlinarith
        · have hNij : (NSL i j) z = (M i.succ j.succ) z -
              (M i.succ 0) z * ((u⁻¹ : R2ˣ) : R2) z * (M 0 j.succ) z := by
            dsimp only [NSL, N]
            rw [Matrix.of_apply, if_neg hi0, hM'_succ i j]
            simp
          have hi0_s : |(M i.succ 0) z| < ε := by
            have h := hM i.succ 0 z
            rwa [if_neg (Fin.succ_ne_zero i), sub_zero] at h
          have h0j_s : |(M 0 j.succ) z| < ε := by
            have h := hM 0 j.succ z
            rwa [if_neg (Fin.succ_ne_zero j).symm, sub_zero] at h
          have hij_s : |(M i.succ j.succ) z - (if i = j then 1 else 0)| < ε := by
            simpa only [ε, Fin.succ_inj] using hM i.succ j.succ z
          rw [hNij]
          calc
            |(M i.succ j.succ) z - (M i.succ 0) z * ((u⁻¹ : R2ˣ) : R2) z * (M 0 j.succ) z -
                (if i = j then 1 else 0)|
                = |((M i.succ j.succ) z - (if i = j then 1 else 0)) -
                    (M i.succ 0) z * ((u⁻¹ : R2ˣ) : R2) z * (M 0 j.succ) z| := by ring_nf
            _ ≤ |(M i.succ j.succ) z - (if i = j then 1 else 0)| +
                  |(M i.succ 0) z * ((u⁻¹ : R2ˣ) : R2) z * (M 0 j.succ) z| := abs_sub _ _
            _ = |(M i.succ j.succ) z - (if i = j then 1 else 0)| +
                  |(M i.succ 0) z| * |((u⁻¹ : R2ˣ) : R2) z| * |(M 0 j.succ) z| := by
                    rw [abs_mul, abs_mul]
            _ < ε + ε * (16 / 15) * ε := by
                  have h1 : |(M i.succ 0) z| * |((u⁻¹ : R2ˣ) : R2) z| < ε * (16 / 15) :=
                    mul_lt_mul'' hi0_s huinv (abs_nonneg _) (abs_nonneg _)
                  have h2 : |(M i.succ 0) z| * |((u⁻¹ : R2ˣ) : R2) z| * |(M 0 j.succ) z| <
                      ε * (16 / 15) * ε :=
                    mul_lt_mul'' h1 h0j_s
                      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
                  linarith
            _ ≤ 4 * ε := by nlinarith
      have hN_mem : N ∈ elemSubmonoid n1 R2 := ih hm_ge1 NSL hN_bound
      have hWM'_mem : W * M' ∈ elemSubmonoid (n1 + 1) R2 := by
        rw [hWM']
        exact blockCons1_mem_elem hN_mem
      have hM'_mem : M' ∈ elemSubmonoid (n1 + 1) R2 :=
        (mul_left_elem_iff hW_mem).mp hWM'_mem
      have hM₁_mem : M₁ ∈ elemSubmonoid (n1 + 1) R2 :=
        (mul_right_elem_iff hU_mem).mp hM'_mem
      exact (mul_left_elem_iff hL_mem).mp hM₁_mem

private lemma isGE_R2 : IsGE R2 := by
  intro n hn M
  have hn1 : 1 ≤ n := by omega
  let z0 : D2 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let eval0 : R2 →+* ℝ :=
    { toFun := fun f => f z0
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let M0_real : Matrix.SpecialLinearGroup (Fin n) ℝ :=
    ⟨eval0.mapMatrix (M : Matrix (Fin n) (Fin n) R2), by
      rw [← RingHom.map_det, M.det_coe, map_one]⟩
  have hM0_elem : (M0_real : Matrix (Fin n) (Fin n) ℝ) ∈ elemSubmonoid n ℝ :=
    field_sl_mem_elem M0_real
  let C0 : Matrix.SpecialLinearGroup (Fin n) R2 :=
    ⟨constRingHom.mapMatrix (M0_real : Matrix (Fin n) (Fin n) ℝ), by
      rw [← RingHom.map_det, M0_real.det_coe, map_one]⟩
  have hC0_mem : (C0 : Matrix (Fin n) (Fin n) R2) ∈ elemSubmonoid n R2 :=
    mapMatrix_mem_elem constRingHom hM0_elem
  let M_rel : Matrix.SpecialLinearGroup (Fin n) R2 := C0⁻¹ * M
  suffices hrel : (M_rel : Matrix (Fin n) (Fin n) R2) ∈ elemSubmonoid n R2 by
    have hEq : (M : Matrix (Fin n) (Fin n) R2) =
        (C0 : Matrix (Fin n) (Fin n) R2) * (M_rel : Matrix (Fin n) (Fin n) R2) := by
      have hM : M = C0 * M_rel := by simp [M_rel]
      exact congrArg (fun X : Matrix.SpecialLinearGroup (Fin n) R2 =>
        (X : Matrix (Fin n) (Fin n) R2)) hM
    rw [hEq]
    exact (elemSubmonoid n R2).mul_mem hC0_mem hrel
  have hrel_0 : ∀ i j, (M_rel i j) z0 = if i = j then 1 else 0 := by
    intro i j
    have hev_mul : ∀ A B : Matrix (Fin n) (Fin n) R2,
        eval0.mapMatrix (A * B) = eval0.mapMatrix A * eval0.mapMatrix B := by
      intro A B
      ext a b
      simp [RingHom.mapMatrix_apply, Matrix.mul_apply, map_mul]
    have hev_C0 : eval0.mapMatrix (C0 : Matrix (Fin n) (Fin n) R2) =
        (M0_real : Matrix (Fin n) (Fin n) ℝ) := by
      ext a b
      rfl
    have hM_eval : eval0.mapMatrix (M : Matrix (Fin n) (Fin n) R2) =
        (M0_real : Matrix (Fin n) (Fin n) ℝ) := rfl
    have hinv : eval0.mapMatrix ((C0⁻¹ : Matrix.SpecialLinearGroup (Fin n) R2) :
        Matrix (Fin n) (Fin n) R2) =
        ((M0_real⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      have hL : eval0.mapMatrix ((C0⁻¹ : Matrix.SpecialLinearGroup (Fin n) R2) :
          Matrix (Fin n) (Fin n) R2) * (M0_real : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        rw [← hev_C0, ← hev_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel C0,
          Matrix.SpecialLinearGroup.coe_one]
        ext a b
        simp [RingHom.mapMatrix_apply, Matrix.one_apply]
      calc eval0.mapMatrix ((C0⁻¹ : Matrix.SpecialLinearGroup (Fin n) R2) :
            Matrix (Fin n) (Fin n) R2)
          = eval0.mapMatrix ((C0⁻¹ : Matrix.SpecialLinearGroup (Fin n) R2) :
              Matrix (Fin n) (Fin n) R2) *
            ((M0_real : Matrix (Fin n) (Fin n) ℝ) *
              ((M0_real⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) := by
            have hR : (M0_real : Matrix (Fin n) (Fin n) ℝ) *
                ((M0_real⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 :=
              congrArg (fun X : Matrix.SpecialLinearGroup (Fin n) ℝ =>
                (X : Matrix (Fin n) (Fin n) ℝ)) (mul_inv_cancel M0_real)
            rw [hR, Matrix.mul_one]
        _ = (eval0.mapMatrix ((C0⁻¹ : Matrix.SpecialLinearGroup (Fin n) R2) :
              Matrix (Fin n) (Fin n) R2) * (M0_real : Matrix (Fin n) (Fin n) ℝ)) *
            ((M0_real⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
            rw [Matrix.mul_assoc]
        _ = ((M0_real⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
            rw [hL, Matrix.one_mul]
    have hev : eval0.mapMatrix (M_rel : Matrix (Fin n) (Fin n) R2) = 1 := by
      dsimp only [M_rel]
      rw [Matrix.SpecialLinearGroup.coe_mul, hev_mul, hinv, hM_eval]
      exact congrArg (fun X : Matrix.SpecialLinearGroup (Fin n) ℝ =>
        (X : Matrix (Fin n) (Fin n) ℝ)) (inv_mul_cancel M0_real)
    have h1 := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) hev
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply] at h1
    exact h1
  let scaleD2 : I × D2 → D2 := fun ⟨t, z⟩ =>
    ⟨(t : ℝ) • z.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg t.2.1]
      have hz : ‖z.1‖ ≤ 1 := by
        have hz0 := z.2
        rw [Metric.mem_closedBall, dist_zero_right] at hz0
        exact hz0
      exact mul_le_one₀ t.2.2 (norm_nonneg z.1) hz⟩
  have hscale_cont : Continuous scaleD2 :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)) _
  let scaleHom (t : I) : R2 →+* R2 :=
    { toFun := fun f => f.comp ⟨fun z => scaleD2 (t, z),
        hscale_cont.comp (continuous_const.prodMk continuous_id)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let H : I → Matrix.SpecialLinearGroup (Fin n) R2 := fun t =>
    ⟨(scaleHom t).mapMatrix (M_rel : Matrix (Fin n) (Fin n) R2), by
      rw [← RingHom.map_det, M_rel.det_coe, map_one]⟩
  have hH0 : H 0 = 1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    ext z
    have h0 : scaleD2 (0, z) = z0 := by ext; simp [scaleD2, z0]
    change (M_rel i j) (scaleD2 (0, z)) = ((1 : Matrix (Fin n) (Fin n) R2) i j) z
    rw [h0, hrel_0 i j, Matrix.one_apply]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij]; rfl
    · rw [if_neg hij, if_neg hij]; rfl
  have hH1 : H 1 = M_rel := by
    ext i j z
    simp [H, scaleHom, scaleD2]
  let Minv := (M_rel⁻¹ : Matrix.SpecialLinearGroup (Fin n) R2)
  have hH_inv : ∀ (t : I) i j (z : D2),
      (((H t)⁻¹ : Matrix.SpecialLinearGroup (Fin n) R2) i j) z = (Minv i j) (scaleD2 (t, z)) := by
    intro t i j z
    have hdet : ((scaleHom t).mapMatrix (Minv : Matrix (Fin n) (Fin n) R2)).det = 1 := by
      rw [← RingHom.map_det, Minv.det_coe, map_one]
    let Q : Matrix.SpecialLinearGroup (Fin n) R2 :=
      ⟨(scaleHom t).mapMatrix (Minv : Matrix (Fin n) (Fin n) R2), hdet⟩
    have hmul : H t * Q = 1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro a b
      change (∑ k : Fin n, (scaleHom t) (M_rel a k) * (scaleHom t) (Minv k b)) =
        (1 : Matrix (Fin n) (Fin n) R2) a b
      simp_rw [← map_mul, ← map_sum]
      have hM : (∑ k : Fin n, (M_rel a k) * (Minv k b)) =
          ((M_rel * Minv : Matrix.SpecialLinearGroup (Fin n) R2) a b) := rfl
      rw [hM, show M_rel * Minv = 1 from mul_inv_cancel M_rel, Matrix.one_apply]
      by_cases hab : a = b <;> simp [hab]
    have hinv : (H t)⁻¹ = Q := (eq_inv_of_mul_eq_one_right hmul).symm
    rw [hinv]
    rfl
  have hMinv_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ i j (w : D2), |(Minv i j) w| ≤ B := by
    have h_each : ∀ p : Fin n × Fin n, ∃ b : ℝ, ∀ w : D2, |(Minv p.1 p.2) w| ≤ b := by
      intro ⟨i, j⟩
      have hcont : Continuous (fun w : D2 => |(Minv i j) w|) := (Minv i j).continuous.abs
      have hcomp : IsCompact (Set.univ : Set D2) := CompactSpace.isCompact_univ
      obtain ⟨b, hb⟩ := (hcomp.image hcont).bddAbove
      refine ⟨b, fun w => hb ⟨w, Set.mem_univ w, rfl⟩⟩
    choose b hb using h_each
    let B : ℝ := 1 + ∑ p : Fin n × Fin n, max (b p) 0
    refine ⟨B, ?_, ?_⟩
    · have hnn : 0 ≤ ∑ p : Fin n × Fin n, max (b p) 0 :=
        Finset.sum_nonneg fun p _ => le_max_right _ _
      linarith
    · intro i j w
      have h1 : |(Minv i j) w| ≤ max (b (i, j)) 0 := (hb (i, j) w).trans (le_max_left _ _)
      have h2 : max (b (i, j)) 0 ≤ ∑ p : Fin n × Fin n, max (b p) 0 :=
        Finset.single_le_sum (fun p _ => le_max_right (b p) 0) (Finset.mem_univ (i, j))
      linarith
  obtain ⟨B, hB1, hB⟩ := hMinv_bound
  let ε : ℝ := 1 / ((4 : ℝ) ^ n * (n : ℝ) * B)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hε_pos : 0 < ε := by positivity
  have huc : ∀ p : Fin n × Fin n,
      UniformContinuous (fun x : I × D2 => (M_rel p.1 p.2) (scaleD2 x)) := by
    intro ⟨i, j⟩
    exact CompactSpace.uniformContinuous_of_continuous ((M_rel i j).continuous.comp hscale_cont)
  have hδ_each : ∀ p : Fin n × Fin n, ∃ δ : ℝ, 0 < δ ∧
      ∀ t₁ t₂ : I, ∀ z : D2, |((t₁ : ℝ) - (t₂ : ℝ))| < δ →
        |(M_rel p.1 p.2) (scaleD2 (t₁, z)) - (M_rel p.1 p.2) (scaleD2 (t₂, z))| < ε := by
    intro p
    have hucp := huc p
    rw [Metric.uniformContinuous_iff] at hucp
    obtain ⟨δ, hδ_pos, hδ⟩ := hucp ε hε_pos
    refine ⟨δ, hδ_pos, fun t₁ t₂ z ht => ?_⟩
    have hdist : dist (t₁, z) (t₂, z) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]
      exact ht
    simpa [Real.dist_eq] using hδ hdist
  choose δ hδ_pos hδ_spec using hδ_each
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let δmin : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ => hδ_pos p
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδmin_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  let pt : ℕ → I := fun k =>
    ⟨min ((k : ℝ) / ((K : ℝ) + 1)) 1,
      ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩
  have hpt0 : pt 0 = 0 := by ext; simp [pt]
  have hptK : pt (K + 1) = 1 := by
    ext
    simp only [pt, Nat.cast_add, Nat.cast_one, div_self hK_pos.ne', min_self,
      Set.Icc.coe_one]
  have hstep : ∀ k : ℕ,
      (((H (pt k))⁻¹ * H (pt (k + 1)) : Matrix.SpecialLinearGroup (Fin n) R2) :
        Matrix (Fin n) (Fin n) R2) ∈ elemSubmonoid n R2 := by
    intro k
    apply near_id_mem_elem n hn1 ((H (pt k))⁻¹ * H (pt (k + 1)))
    intro i j z
    have hprod_eval : ∀ (A B : Matrix.SpecialLinearGroup (Fin n) R2),
        (((A * B : Matrix.SpecialLinearGroup (Fin n) R2) i j) z) =
        ∑ l : Fin n, ((A i l) z) * ((B l j) z) := by
      intro A B
      have h1 : (((A * B : Matrix.SpecialLinearGroup (Fin n) R2) i j) : R2) =
          ∑ l : Fin n, (A i l) * (B l j) := by
        change ((A : Matrix (Fin n) (Fin n) R2) * (B : Matrix (Fin n) (Fin n) R2)) i j = _
        rw [Matrix.mul_apply]
      rw [h1, ContinuousMap.coe_sum, Finset.sum_apply]
      rfl
    have hdiff : ((((H (pt k))⁻¹ * H (pt (k + 1)) : Matrix.SpecialLinearGroup (Fin n) R2) i j) z -
        (if i = j then 1 else 0)) =
        ∑ l : Fin n, (((H (pt k))⁻¹ i l) z) *
          ((M_rel l j) (scaleD2 (pt (k + 1), z)) - (M_rel l j) (scaleD2 (pt k, z))) := by
      have hid : (if i = j then (1 : ℝ) else 0) =
          ∑ l : Fin n, (((H (pt k))⁻¹ i l) z) * ((M_rel l j) (scaleD2 (pt k, z))) := by
        have hmul1 : (((H (pt k))⁻¹ * H (pt k) : Matrix.SpecialLinearGroup (Fin n) R2) i j) z =
            ((1 : Matrix (Fin n) (Fin n) R2) i j) z := by rw [inv_mul_cancel]; rfl
        have h1ij : ((1 : Matrix (Fin n) (Fin n) R2) i j) z = if i = j then (1 : ℝ) else 0 := by
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        rw [← h1ij, ← hmul1, hprod_eval]
        rfl
      rw [hprod_eval, hid, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_sub]
      rfl
    rw [hdiff]
    have hpt_dist : |((pt (k + 1) : ℝ) - (pt k : ℝ))| < δmin := by
      have h1 : (pt k : ℝ) ≤ (pt (k + 1) : ℝ) := by
        dsimp [pt]
        exact min_le_min (div_le_div_of_nonneg_right (by norm_cast; omega) hK_pos.le) le_rfl
      have h2 : (pt (k + 1) : ℝ) - (pt k : ℝ) ≤ 1 / ((K : ℝ) + 1) := by
        by_cases hk : (k : ℝ) / ((K : ℝ) + 1) ≤ 1
        · have hptk : (pt k : ℝ) = (k : ℝ) / ((K : ℝ) + 1) := min_eq_left hk
          have hptk1 : (pt (k + 1) : ℝ) ≤ ((k : ℝ) + 1) / ((K : ℝ) + 1) := by
            have := min_le_left (((k + 1 : ℕ) : ℝ) / ((K : ℝ) + 1)) 1
            dsimp [pt]
            push_cast at this ⊢
            exact this
          linarith [show ((k : ℝ) + 1) / ((K : ℝ) + 1) - (k : ℝ) / ((K : ℝ) + 1) =
            1 / ((K : ℝ) + 1) by ring]
        · push Not at hk
          have hk1 : 1 ≤ ((k + 1 : ℕ) : ℝ) / ((K : ℝ) + 1) := by
            have : (K : ℝ) + 1 < (k : ℝ) := (one_lt_div hK_pos).1 hk
            push_cast
            rw [one_le_div hK_pos]
            linarith
          have hptk : (pt k : ℝ) = 1 := min_eq_right hk.le
          have hptk1 : (pt (k + 1) : ℝ) = 1 := min_eq_right hk1
          rw [hptk, hptk1, sub_self]
          positivity
      rw [abs_of_nonneg (sub_nonneg.2 h1)]
      exact h2.trans_lt hK
    have hsum_lt : ∑ l : Fin n, |(((H (pt k))⁻¹ i l) z) *
        ((M_rel l j) (scaleD2 (pt (k + 1), z)) - (M_rel l j) (scaleD2 (pt k, z)))| <
        1 / (4 : ℝ) ^ n := by
      have hterm : ∀ l : Fin n, |(((H (pt k))⁻¹ i l) z) *
          ((M_rel l j) (scaleD2 (pt (k + 1), z)) - (M_rel l j) (scaleD2 (pt k, z)))| <
          B * ε := by
        intro l
        rw [abs_mul, hH_inv]
        have hB_le : |(Minv i l) (scaleD2 (pt k, z))| ≤ B := hB i l (scaleD2 (pt k, z))
        have hδl : |((pt (k + 1) : ℝ) - (pt k : ℝ))| < δ (l, j) :=
          hpt_dist.trans_le (Finset.inf'_le δ (Finset.mem_univ (l, j)))
        have hM_lt : |(M_rel l j) (scaleD2 (pt (k + 1), z)) -
            (M_rel l j) (scaleD2 (pt k, z))| < ε :=
          hδ_spec (l, j) (pt (k + 1)) (pt k) z hδl
        calc |(Minv i l) (scaleD2 (pt k, z))| *
            |(M_rel l j) (scaleD2 (pt (k + 1), z)) - (M_rel l j) (scaleD2 (pt k, z))|
            ≤ B * |(M_rel l j) (scaleD2 (pt (k + 1), z)) - (M_rel l j) (scaleD2 (pt k, z))| :=
              mul_le_mul_of_nonneg_right hB_le (abs_nonneg _)
          _ < B * ε := mul_lt_mul_of_pos_left hM_lt (by linarith)
      have hcard : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩
      calc ∑ l : Fin n, |(((H (pt k))⁻¹ i l) z) *
            ((M_rel l j) (scaleD2 (pt (k + 1), z)) - (M_rel l j) (scaleD2 (pt k, z)))|
          < ∑ _l : Fin n, (B * ε) := Finset.sum_lt_sum_of_nonempty hcard (fun l _ => hterm l)
        _ = (n : ℝ) * (B * ε) := by simp
        _ = 1 / (4 : ℝ) ^ n := by
            dsimp [ε]
            field_simp
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt hsum_lt
  have hH_mem : ∀ m : ℕ, (H (pt m) : Matrix (Fin n) (Fin n) R2) ∈ elemSubmonoid n R2 := by
    intro m
    induction m with
    | zero =>
      rw [hpt0, hH0]
      exact (elemSubmonoid n R2).one_mem
    | succ m ih =>
      have hfac : (H (pt (m + 1)) : Matrix (Fin n) (Fin n) R2) =
          (H (pt m) : Matrix (Fin n) (Fin n) R2) *
          (((H (pt m))⁻¹ * H (pt (m + 1)) : Matrix.SpecialLinearGroup (Fin n) R2) :
            Matrix (Fin n) (Fin n) R2) := by
        have hgp : H (pt (m + 1)) = H (pt m) * ((H (pt m))⁻¹ * H (pt (m + 1))) := by group
        exact congrArg (fun X : Matrix.SpecialLinearGroup (Fin n) R2 =>
          (X : Matrix (Fin n) (Fin n) R2)) hgp
      rw [hfac]
      exact (elemSubmonoid n R2).mul_mem ih (hstep m)
  rw [← hH1, ← hptK]
  exact hH_mem (K + 1)

private noncomputable def circlePoint (z : Circle) : D2 :=
  ⟨(z : ℂ), by simp [Metric.mem_closedBall, dist_zero_right, z.norm_coe]⟩

private def I2 : Ideal R2 where
  carrier := {f : R2 | ∀ z : Circle, f (circlePoint z) = 0}
  add_mem' ha hb z := by simp [ha z, hb z]
  zero_mem' z := rfl
  smul_mem' c f hf z := by simp [hf z]

private noncomputable def xCoord : R2 :=
  ⟨fun z => z.1.re, Complex.continuous_re.comp continuous_subtype_val⟩

private noncomputable def yCoord : R2 :=
  ⟨fun z => z.1.im, Complex.continuous_im.comp continuous_subtype_val⟩

private lemma winding_homotopy_obstruction
    (H : C(I × I, {z : ℂ // z ≠ 0}))
    (hH0 : ∀ s : I, H (0, s) = ⟨1, one_ne_zero⟩)
    (hH_per : ∀ t : I, H (t, 0) = H (t, 1))
    (hH1 : ∀ s : I, (H (1, s) : ℂ) = Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I)) :
    False := by
  let f0 : C(I, ℂ) := ContinuousMap.const I (0 : ℂ)
  have hf0 : ∀ s : I, H (0, s) =
      (⟨Complex.exp (f0 s), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := by
    intro s
    rw [hH0 s]
    ext
    simp [f0]
  have hH'_ex : ∃ H' : C(I × I, ℂ),
      (∀ p : I × I, (⟨Complex.exp (H' p), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) = H p) ∧
      (∀ s : I, H' (0, s) = f0 s) :=
    ⟨Complex.isCoveringMap_exp.liftHomotopy H f0 hf0,
      fun p => congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H f0 hf0) p,
      fun s => Complex.isCoveringMap_exp.liftHomotopy_zero H f0 hf0 s⟩
  obtain ⟨H', hH'_lifts, hH'_zero⟩ := hH'_ex
  let diff : I → ℂ := fun t => H' (t, 1) - H' (t, 0)
  have hdiff_cont : Continuous diff :=
    (H'.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (H'.continuous.comp (continuous_id.prodMk continuous_const))
  have hdiff_zmul : ∀ t : I, ∃ k : ℤ, diff t = k * (2 * Real.pi * Complex.I) := by
    intro t
    have hexp : Complex.exp (diff t) = 1 := by
      rw [Complex.exp_sub]
      have h1 := congrArg Subtype.val (hH'_lifts (t, 1))
      have h0 := congrArg Subtype.val (hH'_lifts (t, 0))
      dsimp at h1 h0
      rw [h1, h0, hH_per t, div_self (H (t, 1)).2]
    exact Complex.exp_eq_one_iff.1 hexp
  have hdiff_const : diff 0 = diff 1 := by
    let S : Set I := {t : I | diff t = diff 0}
    have hS_closed : IsClosed S := isClosed_singleton.preimage hdiff_cont
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      have ht0 : diff t = diff 0 := ht
      have hnb : S ∈ nhds t := by
        have hball : diff ⁻¹' Metric.ball (diff t) (2 * Real.pi) ∈ nhds t :=
          (hdiff_cont.continuousAt).preimage_mem_nhds
            (Metric.ball_mem_nhds _ (by positivity))
        refine Filter.mem_of_superset hball ?_
        intro u hu
        rw [Set.mem_preimage, Metric.mem_ball, Complex.dist_eq] at hu
        obtain ⟨kt, hkt⟩ := hdiff_zmul t
        obtain ⟨ku, hku⟩ := hdiff_zmul u
        have hsub : diff u - diff t = ((ku - kt : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hku, hkt]
          push_cast
          ring
        rw [hsub, norm_mul, Complex.norm_intCast, norm_mul, norm_mul] at hu
        simp only [Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one] at hu
        have hk_lt : |(ku - kt : ℤ)| < 1 := by
          have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
          rw [← Int.cast_abs] at hu
          have hreal : ((|(ku - kt : ℤ)| : ℤ) : ℝ) < 1 := by
            nlinarith
          exact_mod_cast hreal
        have hk_zero : ku - kt = 0 := Int.abs_lt_one_iff.1 hk_lt
        have heq : diff u = diff t := by
          rw [hku, hkt, show ku = kt by omega]
        exact heq.trans ht0
      exact hnb
    have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
    have huniv : S = Set.univ := hclopen.eq_univ ⟨0, rfl⟩
    have h1 : (1 : I) ∈ S := huniv ▸ Set.mem_univ (1 : I)
    exact h1.symm
  have hdiff0 : diff 0 = 0 := by
    dsimp [diff]
    rw [hH'_zero 1, hH'_zero 0]
    simp [f0]
  have hdiff1 : diff 1 = 2 * Real.pi * Complex.I := by
    let path1 : C(I, ℂ) := ⟨fun s => H' (1, s), H'.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let path2 : C(I, ℂ) :=
      ⟨fun s => H' (1, 0) + 2 * Real.pi * (s : ℝ) * Complex.I,
        continuous_const.add
          (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val)).mul
            continuous_const))⟩
    have hcomp : ∀ s : I,
        (⟨Complex.exp (path1 s), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) =
        ⟨Complex.exp (path2 s), Complex.exp_ne_zero _⟩ := by
      intro s
      have hs1 := hH'_lifts (1, s)
      have hs0 := congrArg Subtype.val (hH'_lifts (1, 0))
      dsimp at hs0
      ext
      calc Complex.exp (path1 s)
          = (H (1, s) : ℂ) := congrArg Subtype.val hs1
        _ = Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I) := hH1 s
        _ = (H (1, 0) : ℂ) * Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I) := by
            have hz0 : (H (1, 0) : ℂ) = 1 := by
              rw [hH1 0]
              simp
            rw [hz0, one_mul]
        _ = Complex.exp (H' (1, 0)) * Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I) := by
            rw [hs0]
        _ = Complex.exp (path2 s) := by
            dsimp [path2]
            rw [← Complex.exp_add]
    have hpeq : (path1 : I → ℂ) = (path2 : I → ℂ) := by
      apply Complex.isCoveringMap_exp.eq_of_comp_eq path1.continuous path2.continuous
      · funext s; exact hcomp s
      · show (path1 : I → ℂ) 0 = (path2 : I → ℂ) 0
        simp [path1, path2]
    have h1 := congrFun hpeq 1
    dsimp [path1, path2] at h1
    dsimp [diff]
    rw [h1]
    simp
  rw [hdiff0, hdiff1] at hdiff_const
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact hpi hdiff_const.symm

private theorem not_isGE_quot : ¬ OMA.S_mo_240078.IsGE (R2 ⧸ I2) := by
  intro hge
  let q : R2 →+* (R2 ⧸ I2) := Ideal.Quotient.mk I2
  let Mbar_mat : Matrix (Fin 2) (Fin 2) (R2 ⧸ I2) :=
    ![![q xCoord, -q yCoord], ![q yCoord, q xCoord]]
  have hdet_one : Mbar_mat.det = 1 := by
    have hxy : xCoord * xCoord + yCoord * yCoord - 1 ∈ I2 := by
      intro z
      change (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im - 1 = 0
      have hns : Complex.normSq (z : ℂ) = 1 := Circle.normSq_coe z
      rw [Complex.normSq_apply] at hns
      linarith
    have hq_one : q xCoord * q xCoord + q yCoord * q yCoord = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, ← map_one q, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hxy
    rw [Matrix.det_fin_two]
    simp only [Mbar_mat, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hq_one]
    ring
  let Mbar : Matrix.SpecialLinearGroup (Fin 2) (R2 ⧸ I2) := ⟨Mbar_mat, hdet_one⟩
  have hmem := hge 2 (le_refl 2) Mbar
  have hlist_all : ∀ A ∈ Submonoid.closure
      {A : Matrix (Fin 2) (Fin 2) (R2 ⧸ I2) |
        ∃ (i j : Fin 2) (c : R2 ⧸ I2), i ≠ j ∧ A = Matrix.transvection i j c},
      ∃ L : List (Fin 2 × Fin 2 × R2),
        (∀ g ∈ L, g.1 ≠ g.2.1) ∧
        (L.map (fun g => Matrix.transvection g.1 g.2.1 (q g.2.2))).prod = A := by
    intro A hA
    induction hA using Submonoid.closure_induction with
    | mem B hB =>
      obtain ⟨i, j, c, hij, rfl⟩ := hB
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact ⟨[(i, j, r)], fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact hij,
        by simp [q]⟩
    | one =>
      exact ⟨[], fun _ h => by simp at h, by simp⟩
    | mul _ _ _ _ ih1 ih2 =>
      obtain ⟨L1, h1, hp1⟩ := ih1
      obtain ⟨L2, h2, hp2⟩ := ih2
      refine ⟨L1 ++ L2, fun g hg => ?_, by simp [hp1, hp2]⟩
      rcases List.mem_append.1 hg with hg1 | hg2
      · exact h1 g hg1
      · exact h2 g hg2
  obtain ⟨L, hL_ne, hL_prod⟩ := hlist_all Mbar_mat hmem
  let P : I × I → Matrix (Fin 2) (Fin 2) ℝ := fun ⟨t, s⟩ =>
    (L.map (fun g => Matrix.transvection g.1 g.2.1
      ((t : ℝ) * g.2.2 (circlePoint (Circle.exp (2 * Real.pi * (s : ℝ))))))).prod
  have hP_cont : Continuous P := by
    have hterm : ∀ g ∈ L, Continuous (fun p : I × I => Matrix.transvection g.1 g.2.1
        ((p.1 : ℝ) * g.2.2 (circlePoint (Circle.exp (2 * Real.pi * (p.2 : ℝ)))))) := by
      intro ⟨i, j, c⟩ _
      have hsc : Continuous (fun p : I × I =>
          (p.1 : ℝ) * c (circlePoint (Circle.exp (2 * Real.pi * (p.2 : ℝ))))) := by
        refine (continuous_subtype_val.comp continuous_fst).mul ?_
        refine c.continuous.comp ?_
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp
          (Circle.exp.continuous.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
      refine continuous_pi fun a => continuous_pi fun b => ?_
      change Continuous fun p : I × I =>
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) a b) +
          (Matrix.single i j ((p.1 : ℝ) * c (circlePoint (Circle.exp (2 * Real.pi * (p.2 : ℝ))))) a b)
      refine continuous_const.add ?_
      by_cases h : a = i ∧ b = j
      · simpa [Matrix.single_apply, h.1, h.2] using hsc
      · simp [show ¬(i = a ∧ j = b) from fun hh => h ⟨hh.1.symm, hh.2.symm⟩]
        exact continuous_const
    rw [show P = fun p : I × I =>
        (L.map (fun g => Matrix.transvection g.1 g.2.1
          ((p.1 : ℝ) * g.2.2 (circlePoint (Circle.exp (2 * Real.pi * (p.2 : ℝ))))))).prod from rfl]
    clear hL_prod P
    induction L with
    | nil => simp; exact continuous_const
    | cons g gs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (hterm g List.mem_cons_self).matrix_mul
        (ih (fun x hx => hL_ne x (List.mem_cons_of_mem _ hx))
            (fun x hx => hterm x (List.mem_cons_of_mem _ hx)))
  have hP_det : ∀ p : I × I, (P p).det = 1 := by
    intro ⟨t, s⟩
    dsimp [P]
    clear hP_cont hL_prod
    induction L with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.det_mul]
      have hne : g.1 ≠ g.2.1 := hL_ne g List.mem_cons_self
      rw [Matrix.det_transvection_of_ne g.1 g.2.1 hne _,
          ih (fun x hx => hL_ne x (List.mem_cons_of_mem _ hx)), one_mul]
  let Hfun : I × I → {z : ℂ // z ≠ 0} := fun p =>
    ⟨(P p 0 0 : ℂ) + (P p 1 0 : ℂ) * Complex.I, by
      intro h0
      have hre : P p 0 0 = 0 := by simpa using congrArg Complex.re h0
      have him : P p 1 0 = 0 := by simpa using congrArg Complex.im h0
      have hd := hP_det p
      rw [Matrix.det_fin_two] at hd
      simp [hre, him] at hd⟩
  have hH_cont : Continuous Hfun := by
    refine Continuous.subtype_mk ?_ _
    have h00 : Continuous (fun p : I × I => P p 0 0) :=
      (continuous_apply 0).comp ((continuous_apply 0).comp hP_cont)
    have h10 : Continuous (fun p : I × I => P p 1 0) :=
      (continuous_apply 0).comp ((continuous_apply 1).comp hP_cont)
    exact (Complex.continuous_ofReal.comp h00).add
      ((Complex.continuous_ofReal.comp h10).mul continuous_const)
  let H : C(I × I, {z : ℂ // z ≠ 0}) := ⟨Hfun, hH_cont⟩
  have hH0 : ∀ s : I, H (0, s) = ⟨1, one_ne_zero⟩ := by
    intro s
    ext
    have hP0 : P (0, s) = 1 := by
      dsimp [P]
      have : ∀ g ∈ L, Matrix.transvection g.1 g.2.1
          (((0 : I) : ℝ) * g.2.2 (circlePoint (Circle.exp (2 * Real.pi * (s : ℝ))))) = 1 := by
        intro g hg
        simp [Matrix.transvection_zero]
      rw [List.prod_eq_one]
      intro M hM
      rcases List.mem_map.1 hM with ⟨g, hg, rfl⟩
      exact this g hg
    simp [H, Hfun, hP0]
  have hH_per : ∀ t : I, H (t, 0) = H (t, 1) := by
    intro t
    ext
    simp [H, Hfun, P]
  have hH1 : ∀ s : I,
      (H (1, s) : ℂ) = Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I) := by
    intro s
    let z : Circle := Circle.exp (2 * Real.pi * (s : ℝ))
    let evFun : R2 →+* ℝ :=
      { toFun := fun f => f (circlePoint z)
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let ev : (R2 ⧸ I2) →+* ℝ :=
      Ideal.Quotient.lift I2 evFun (fun f hf => hf z)
    have hev_mul : ∀ A B : Matrix (Fin 2) (Fin 2) (R2 ⧸ I2),
        ev.mapMatrix (A * B) = ev.mapMatrix A * ev.mapMatrix B := by
      intro A B
      ext a b
      simp [RingHom.mapMatrix_apply, Matrix.mul_apply, map_mul]
    have hev_list : ∀ xs : List (Fin 2 × Fin 2 × R2),
        ev.mapMatrix (xs.map (fun g => Matrix.transvection g.1 g.2.1 (q g.2.2))).prod =
        (xs.map (fun g => Matrix.transvection g.1 g.2.1 (g.2.2 (circlePoint z)))).prod := by
      intro xs
      induction xs with
      | nil => simp
      | cons g gs ih =>
        simp only [List.map_cons, List.prod_cons, hev_mul, ih]
        congr 1
        ext a b
        have hevq : ev (q g.2.2) = g.2.2 (circlePoint z) := Ideal.Quotient.lift_mk I2 _ _
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transvection, Matrix.transvection,
          Matrix.add_apply, map_add, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
          Matrix.one_apply, Matrix.single_apply]
        split_ifs <;> simp [hevq]
    have hev_prod : ev.mapMatrix Mbar_mat = P (1, s) := by
      rw [← hL_prod, hev_list L]
      dsimp [P, z]
      congr 1
      refine List.map_congr_left fun g _ => ?_
      simp
    have h00 : P (1, s) 0 0 = (z : ℂ).re := by
      have h00_ev : ev.mapMatrix Mbar_mat 0 0 = (z : ℂ).re := by
        rw [RingHom.mapMatrix_apply]
        change ev (q xCoord) = (z : ℂ).re
        rw [show ev (q xCoord) = evFun xCoord from Ideal.Quotient.lift_mk I2 _ _]
        rfl
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hev_prod
      exact this.symm.trans h00_ev
    have h10 : P (1, s) 1 0 = (z : ℂ).im := by
      have h10_ev : ev.mapMatrix Mbar_mat 1 0 = (z : ℂ).im := by
        rw [RingHom.mapMatrix_apply]
        change ev (q yCoord) = (z : ℂ).im
        rw [show ev (q yCoord) = evFun yCoord from Ideal.Quotient.lift_mk I2 _ _]
        rfl
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hev_prod
      exact this.symm.trans h10_ev
    change (P (1, s) 0 0 : ℂ) + (P (1, s) 1 0 : ℂ) * Complex.I =
      Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I)
    rw [h00, h10, Complex.re_add_im]
    simp [z, Circle.coe_exp]
  exact winding_homotopy_obstruction H hH0 hH_per hH1

theorem OMA.solution : type_of% @OMA.S_mo_240078.main :=
  ⟨R2, inferInstance, I2, isGE_R2, not_isGE_quot⟩

end
