import OMAStatements.S_mo_364759

namespace Solution_mo_364759

open OMA.S_mo_364759
open Matrix

lemma realify_one {n : ℕ} :
    realify (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;>
    simp [realify, Matrix.one_apply, hij]

lemma realify_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    realify (A * B) = realify A * realify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;>
    simp [realify, Matrix.mul_apply, Complex.re_sum, Complex.im_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> ring

lemma realify_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    realify (A - B) = realify A - realify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> (simp [realify]; try ring)

lemma realify_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    realify (star A) = (realify A)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [realify, Matrix.star_apply, Matrix.transpose_apply]

lemma realify_injective {n : ℕ} : Function.Injective (@realify n) := by
  intro A B h
  ext i j
  apply Complex.ext
  · have h00 := congr_fun (congr_fun h (i, 0)) (j, 0)
    simpa [realify] using h00
  · have h10 := congr_fun (congr_fun h (i, 1)) (j, 0)
    simpa [realify] using h10

lemma realify_mem_orthogonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    realify A ∈ Matrix.orthogonalGroup (Fin n × Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, ← realify_star, ← realify_mul,
    Matrix.mem_unitaryGroup_iff.mp hA, realify_one]

lemma star_diagonal {n : ℕ} (d : Fin n → ℂ) :
    star (Matrix.diagonal d) = Matrix.diagonal (star ∘ d) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.star_apply]
  · simp [Matrix.star_apply, hij, Ne.symm hij]

lemma diagonal_mem_unitary_iff {n : ℕ} (d : Fin n → ℂ) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ ↔ ∀ i, d i * star (d i) = 1 := by
  rw [Matrix.mem_unitaryGroup_iff, star_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  constructor
  · intro h i
    have hi := congr_fun (congr_fun h i) i
    simpa using hi
  · intro h
    ext i j
    by_cases hij : i = j
    · subst hij; simpa using h i
    · simp [hij]

lemma diagonal_mem_su_iff {n : ℕ} (d : Fin n → ℂ) :
    Matrix.diagonal d ∈ Matrix.specialUnitaryGroup (Fin n) ℂ ↔
      (∀ i, d i * star (d i) = 1) ∧ (∏ i, d i = 1) := by
  rw [Matrix.mem_specialUnitaryGroup_iff, diagonal_mem_unitary_iff, Matrix.det_diagonal]

lemma orth_inv_val {n : ℕ} (g : Matrix.orthogonalGroup (Fin n × Fin 2) ℝ) :
    (g⁻¹ : Matrix.orthogonalGroup (Fin n × Fin 2) ℝ).1 = g.1ᵀ := rfl

def conjMat (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  Matrix.diagonal fun p => if p.2 = 0 then 1 else -1

lemma conjMat_mul_self (n : ℕ) : conjMat n * conjMat n = 1 := by
  unfold conjMat
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext ⟨i, a⟩
  fin_cases a <;> norm_num

lemma conjMat_transpose (n : ℕ) : (conjMat n)ᵀ = conjMat n := by
  simp [conjMat]

lemma conjMat_mem_orth (n : ℕ) :
    conjMat n ∈ Matrix.orthogonalGroup (Fin n × Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, conjMat_transpose, conjMat_mul_self]

def conjElt (n : ℕ) : Matrix.orthogonalGroup (Fin n × Fin 2) ℝ :=
  ⟨conjMat n, conjMat_mem_orth n⟩

lemma conjElt_mem_conjugation (n : ℕ) : conjElt n ∈ conjugation n := rfl

lemma conjElt_inv (n : ℕ) : (conjElt n)⁻¹ = conjElt n := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change (conjMat n)ᵀ (i, a) (j, b) = conjMat n (i, a) (j, b)
  rw [conjMat_transpose]

lemma conjMat_mul_realify_diag {n : ℕ} (d : Fin n → ℂ) :
    conjMat n * realify (Matrix.diagonal d) * conjMat n =
      realify (Matrix.diagonal (star ∘ d)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [conjMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;> simp [realify, hij]

lemma permMatrix_mem_unitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℂ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

def permElt {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix.orthogonalGroup (Fin n × Fin 2) ℝ :=
  ⟨realify (σ.permMatrix ℂ), realify_mem_orthogonal (permMatrix_mem_unitary σ)⟩

lemma permElt_mem_permutations {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permElt σ ∈ permutations n :=
  ⟨σ, rfl⟩

lemma permElt_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permElt σ)⁻¹ = permElt σ⁻¹ := by
  apply Subtype.ext
  rw [orth_inv_val]
  change (realify (σ.permMatrix ℂ))ᵀ = realify (σ⁻¹.permMatrix ℂ)
  rw [← realify_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]

lemma permMatrix_mul_diagonal_mul_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ) :
    σ.permMatrix ℂ * Matrix.diagonal d * σ⁻¹.permMatrix ℂ =
      Matrix.diagonal (d ∘ σ) := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hij, ite_false]
    rw [Finset.sum_eq_zero]
    intro k _
    by_cases hki : σ i = k
    · subst hki
      simp [hij]
    · simp [hki]

lemma fullTorus_conj_torus {n : ℕ} {g t : Matrix.orthogonalGroup (Fin n × Fin 2) ℝ}
    (hg : g ∈ fullTorus n) (ht : t ∈ torus n) :
    g * t * g⁻¹ = t := by
  rcases hg with ⟨d₁, hd₁u, hg_eq⟩
  rcases ht with ⟨d, _, ht_eq⟩
  apply Subtype.ext
  change g.1 * t.1 * g⁻¹.1 = t.1
  have hinv : g⁻¹.1 = realify (star (Matrix.diagonal d₁)) := by
    rw [orth_inv_val, hg_eq, realify_star]
  rw [hg_eq, ht_eq, hinv, ← realify_mul, ← realify_mul, star_diagonal]
  congr 1
  ext p q
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq
    have hu : d₁ p * star (d₁ p) = 1 := (diagonal_mem_unitary_iff d₁).mp hd₁u p
    simp only [ite_true, Function.comp_apply]
    rw [mul_right_comm, hu, one_mul]
  · simp [hpq]

lemma conjElt_conj_torus {n : ℕ} {t : Matrix.orthogonalGroup (Fin n × Fin 2) ℝ}
    (ht : t ∈ torus n) :
    conjElt n * t * (conjElt n)⁻¹ ∈ torus n := by
  rcases ht with ⟨d, hd, ht_eq⟩
  refine ⟨star ∘ d, ?_, ?_⟩
  · rw [diagonal_mem_su_iff] at hd ⊢
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Function.comp_apply, star_star]
      rw [mul_comm]
      exact hd.1 i
    · change ∏ i, star (d i) = 1
      rw [← star_prod, hd.2, star_one]
  · change (conjElt n).1 * t.1 * (conjElt n)⁻¹.1 = realify (Matrix.diagonal (star ∘ d))
    rw [conjElt_inv, ht_eq]
    exact conjMat_mul_realify_diag d

lemma permElt_conj_torus {n : ℕ} (σ : Equiv.Perm (Fin n))
    {t : Matrix.orthogonalGroup (Fin n × Fin 2) ℝ} (ht : t ∈ torus n) :
    permElt σ * t * (permElt σ)⁻¹ ∈ torus n := by
  rcases ht with ⟨d, hd, ht_eq⟩
  refine ⟨d ∘ σ, ?_, ?_⟩
  · rw [diagonal_mem_su_iff] at hd ⊢
    refine ⟨fun i => hd.1 (σ i), ?_⟩
    simpa only [Function.comp_apply] using (Equiv.prod_comp σ d).trans hd.2
  · change (permElt σ).1 * t.1 * (permElt σ)⁻¹.1 = realify (Matrix.diagonal (d ∘ σ))
    rw [permElt_inv, ht_eq]
    change realify (σ.permMatrix ℂ) * realify (Matrix.diagonal d) * realify (σ⁻¹.permMatrix ℂ) =
      realify (Matrix.diagonal (d ∘ σ))
    rw [← realify_mul, ← realify_mul, permMatrix_mul_diagonal_mul_inv]

lemma closure_le_normalizer (n : ℕ) :
    Subgroup.closure (fullTorus n ∪ conjugation n ∪ permutations n) ≤
      Subgroup.normalizer (torus n) := by
  rw [Subgroup.closure_le]
  intro g hg
  rw [SetLike.mem_coe, Subgroup.mem_set_normalizer_iff]
  rcases hg with (hg | hg) | hg
  · intro t
    constructor
    · intro ht
      rw [fullTorus_conj_torus hg ht]
      exact ht
    · intro hgt
      have hcomm : g⁻¹ * (g * t * g⁻¹) * (g⁻¹)⁻¹ = g * t * g⁻¹ := by
        have hg_inv : g⁻¹ ∈ fullTorus n := by
          rcases hg with ⟨d, hdu, hgd⟩
          refine ⟨star ∘ d, ?_, ?_⟩
          · rw [diagonal_mem_unitary_iff] at hdu ⊢
            intro i
            simp only [Function.comp_apply, star_star]
            rw [mul_comm]
            exact hdu i
          · rw [orth_inv_val, hgd, ← realify_star, star_diagonal]
        exact fullTorus_conj_torus hg_inv hgt
      have hteq : g⁻¹ * (g * t * g⁻¹) * (g⁻¹)⁻¹ = t := by group
      rw [← hteq, hcomm]
      exact hgt
  · have hge : g = conjElt n := Subtype.ext hg
    subst hge
    intro t
    constructor
    · exact conjElt_conj_torus
    · intro hgt
      have hback := conjElt_conj_torus hgt
      have hc : conjElt n * conjElt n = 1 := Subtype.ext (conjMat_mul_self n)
      have hteq : conjElt n * (conjElt n * t * (conjElt n)⁻¹) * (conjElt n)⁻¹ = t := by
        rw [conjElt_inv]
        calc
          conjElt n * (conjElt n * t * conjElt n) * conjElt n
              = (conjElt n * conjElt n) * t * (conjElt n * conjElt n) := by simp only [mul_assoc]
          _ = 1 * t * 1 := by rw [hc]
          _ = t := by simp
      rwa [hteq] at hback
  · rcases hg with ⟨σ, hgσ⟩
    have hge : g = permElt σ := Subtype.ext hgσ
    subst hge
    intro t
    constructor
    · exact permElt_conj_torus σ
    · intro hgt
      have hback := permElt_conj_torus σ⁻¹ hgt
      have hteq : permElt σ⁻¹ * (permElt σ * t * (permElt σ)⁻¹) * (permElt σ⁻¹)⁻¹ = t := by
        rw [← permElt_inv, inv_inv]
        group
      rwa [hteq] at hback

/-! ### Forward direction: normalizer ≤ closure -/

def coordSubspace {n : ℕ} (K : Finset (Fin n)) : Submodule ℝ (Fin n × Fin 2 → ℝ) where
  carrier := {v | ∀ m, m ∉ K → v (m, 0) = 0 ∧ v (m, 1) = 0}
  zero_mem' m _ := ⟨rfl, rfl⟩
  add_mem' ha hb m hm := ⟨by simp [(ha m hm).1, (hb m hm).1], by simp [(ha m hm).2, (hb m hm).2]⟩
  smul_mem' c x hx m hm := ⟨by simp [(hx m hm).1], by simp [(hx m hm).2]⟩

lemma mem_coordSubspace_iff {n : ℕ} {K : Finset (Fin n)} {v : Fin n × Fin 2 → ℝ} :
    v ∈ coordSubspace K ↔ ∀ m, m ∉ K → v (m, 0) = 0 ∧ v (m, 1) = 0 := Iff.rfl

lemma mem_coordSubspace_singleton_iff {n : ℕ} {j : Fin n} {v : Fin n × Fin 2 → ℝ} :
    v ∈ coordSubspace ({j} : Finset (Fin n)) ↔ ∀ m, m ≠ j → v (m, 0) = 0 ∧ v (m, 1) = 0 := by
  simp [mem_coordSubspace_iff, Finset.mem_singleton]

lemma coordSubspace_inf {n : ℕ} (K₁ K₂ : Finset (Fin n)) :
    coordSubspace K₁ ⊓ coordSubspace K₂ = coordSubspace (K₁ ∩ K₂) := by
  ext v
  simp only [Submodule.mem_inf, mem_coordSubspace_iff, Finset.mem_inter, not_and_or]
  constructor
  · rintro ⟨h1, h2⟩ m (hm | hm)
    · exact h1 m hm
    · exact h2 m hm
  · intro h
    exact ⟨fun m hm => h m (Or.inl hm), fun m hm => h m (Or.inr hm)⟩

noncomputable def coordSubspaceEquiv {n : ℕ} (K : Finset (Fin n)) :
    coordSubspace K ≃ₗ[ℝ] ({p : Fin n × Fin 2 // p.1 ∈ K} → ℝ) where
  toFun v p := v.1 p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun p => if hp : p.1 ∈ K then f ⟨p, hp⟩ else 0, fun m hm => ⟨by simp [hm], by simp [hm]⟩⟩
  left_inv v := by
    ext ⟨m, a⟩
    by_cases hm : m ∈ K
    · simp [hm]
    · simp only [hm, ↓reduceDIte]
      fin_cases a
      · exact (v.2 m hm).1.symm
      · exact (v.2 m hm).2.symm
  right_inv f := by
    ext ⟨⟨m, a⟩, hm⟩
    simp [hm]

lemma finrank_coordSubspace {n : ℕ} (K : Finset (Fin n)) :
    Module.finrank ℝ (coordSubspace K) = 2 * K.card := by
  rw [(coordSubspaceEquiv K).finrank_eq, Module.finrank_fintype_fun_eq_card ℝ]
  have hcard : Fintype.card {p : Fin n × Fin 2 // p.1 ∈ K} = 2 * K.card := by
    have heq : {p : Fin n × Fin 2 // p.1 ∈ K} ≃ ({m : Fin n // m ∈ K} × Fin 2) :=
      { toFun := fun ⟨⟨m, a⟩, hm⟩ => (⟨m, hm⟩, a)
        invFun := fun ⟨⟨m, hm⟩, a⟩ => ⟨(m, a), hm⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, mul_comm]
  exact hcard

lemma realify_diag_sub_one_mulVec_0 {n : ℕ} (d : Fin n → ℂ) (v : Fin n × Fin 2 → ℝ) (m : Fin n) :
    ((realify (Matrix.diagonal d) - 1) *ᵥ v) (m, 0) =
      ((d m).re - 1) * v (m, 0) - (d m).im * v (m, 1) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [Finset.sum_eq_single m]
  · simp [realify]; try ring
  · intro k _ hk
    simp [realify, hk.symm]
  · intro h
    exact absurd (Finset.mem_univ m) h

lemma realify_diag_sub_one_mulVec_1 {n : ℕ} (d : Fin n → ℂ) (v : Fin n × Fin 2 → ℝ) (m : Fin n) :
    ((realify (Matrix.diagonal d) - 1) *ᵥ v) (m, 1) =
      (d m).im * v (m, 0) + ((d m).re - 1) * v (m, 1) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [Finset.sum_eq_single m]
  · simp [realify]; try ring
  · intro k _ hk
    simp [realify, hk.symm]
  · intro h
    exact absurd (Finset.mem_univ m) h

lemma range_realify_diag_sub_one {n : ℕ} (d : Fin n → ℂ) [DecidablePred (fun m => d m ≠ 1)] :
    LinearMap.range (Matrix.toLin' (realify (Matrix.diagonal d) - 1)) =
      coordSubspace (Finset.univ.filter (fun m => d m ≠ 1)) := by
  ext v
  rw [LinearMap.mem_range, mem_coordSubspace_iff]
  constructor
  · rintro ⟨u, rfl⟩ m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hm
    change ((realify (Matrix.diagonal d) - 1) *ᵥ u) (m, 0) = 0 ∧
      ((realify (Matrix.diagonal d) - 1) *ᵥ u) (m, 1) = 0
    rw [realify_diag_sub_one_mulVec_0, realify_diag_sub_one_mulVec_1, hm]
    simp
  · intro hv
    refine ⟨fun ⟨m, a⟩ => if d m = 1 then 0 else
      let x := (d m).re - 1
      let y := (d m).im
      let r := x ^ 2 + y ^ 2
      if a = 0 then (x * v (m, 0) + y * v (m, 1)) / r
      else (-y * v (m, 0) + x * v (m, 1)) / r, ?_⟩
    ext ⟨m, a⟩
    change ((realify (Matrix.diagonal d) - 1) *ᵥ _) (m, a) = v (m, a)
    by_cases hdm : d m = 1
    · have hnot : m ∉ Finset.univ.filter (fun m => d m ≠ 1) := by simp [hdm]
      have hvm := hv m hnot
      by_cases ha : a = 0
      · subst ha
        rw [realify_diag_sub_one_mulVec_0, hdm]
        simp [hvm.1]
      · have ha1 : a = 1 := Fin.ext (by have := a.2; have := Fin.val_ne_of_ne ha; omega)
        subst ha1
        rw [realify_diag_sub_one_mulVec_1, hdm]
        simp [hvm.2]
    · have hr : ((d m).re - 1) ^ 2 + (d m).im ^ 2 ≠ 0 := by
        intro h0
        have hx : (d m).re - 1 = 0 := by nlinarith [sq_nonneg ((d m).re - 1), sq_nonneg (d m).im]
        have hy : (d m).im = 0 := by nlinarith [sq_nonneg ((d m).re - 1), sq_nonneg (d m).im]
        apply hdm
        apply Complex.ext <;> linarith [Complex.one_re, Complex.one_im]
      by_cases ha : a = 0
      · subst ha
        rw [realify_diag_sub_one_mulVec_0]
        simp only [hdm, ↓reduceIte, one_ne_zero]
        field_simp [hr]
        ring
      · have ha1 : a = 1 := Fin.ext (by have := a.2; have := Fin.val_ne_of_ne ha; omega)
        subst ha1
        rw [realify_diag_sub_one_mulVec_1]
        simp only [hdm, ↓reduceIte, one_ne_zero]
        field_simp [hr]
        ring

def orthLin {n : ℕ} (g : Matrix.orthogonalGroup (Fin n × Fin 2) ℝ) :
    (Fin n × Fin 2 → ℝ) ≃ₗ[ℝ] (Fin n × Fin 2 → ℝ) where
  toLinearMap := Matrix.toLin' g.1
  invFun := Matrix.toLin' g⁻¹.1
  left_inv v := by
    change g⁻¹.1 *ᵥ (g.1 *ᵥ v) = v
    rw [Matrix.mulVec_mulVec]
    have h1 : g⁻¹.1 * g.1 = 1 := by
      change (g⁻¹ * g).1 = 1
      rw [inv_mul_cancel]
      rfl
    rw [h1, Matrix.one_mulVec]
  right_inv v := by
    change g.1 *ᵥ (g⁻¹.1 *ᵥ v) = v
    rw [Matrix.mulVec_mulVec]
    have h1 : g.1 * g⁻¹.1 = 1 := by
      change (g * g⁻¹).1 = 1
      rw [mul_inv_cancel]
      rfl
    rw [h1, Matrix.one_mulVec]

lemma map_range_conj {n : ℕ} (g t : Matrix.orthogonalGroup (Fin n × Fin 2) ℝ) :
    Submodule.map (orthLin g).toLinearMap (LinearMap.range (Matrix.toLin' (t.1 - 1))) =
      LinearMap.range (Matrix.toLin' ((g * t * g⁻¹).1 - 1)) := by
  have hmat : (g * t * g⁻¹).1 - 1 = g.1 * (t.1 - 1) * g⁻¹.1 := by
    change g.1 * t.1 * g⁻¹.1 - 1 = _
    have hg : g.1 * g⁻¹.1 = 1 := by
      change (g * g⁻¹).1 = 1
      rw [mul_inv_cancel]
      rfl
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hg]
  rw [hmat, Matrix.toLin'_mul, Matrix.toLin'_mul]
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply, orthLin]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨g.1 *ᵥ u, ?_⟩
    have hg : g⁻¹.1 * g.1 = 1 := by
      change (g⁻¹ * g).1 = 1
      rw [inv_mul_cancel]
      rfl
    have hinv_g : g⁻¹.1 *ᵥ (g.1 *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, hg, Matrix.one_mulVec]
    change g.1 *ᵥ ((t.1 - 1) *ᵥ (g⁻¹.1 *ᵥ (g.1 *ᵥ u))) = g.1 *ᵥ ((t.1 - 1) *ᵥ u)
    rw [hinv_g]
  · rintro ⟨u, rfl⟩
    refine ⟨(t.1 - 1) *ᵥ (g⁻¹.1 *ᵥ u), ⟨g⁻¹.1 *ᵥ u, rfl⟩, rfl⟩

noncomputable def diagPair {n : ℕ} (a b : Fin n) : Fin n → ℂ :=
  fun m => if m = a then Complex.I else if m = b then -Complex.I else 1

lemma diagPair_mem_su {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Matrix.diagonal (diagPair a b) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  rw [diagonal_mem_su_iff]
  constructor
  · intro m
    unfold diagPair
    split_ifs <;> simp [Complex.conj_I]
  · have hprod : ∏ m : Fin n, diagPair a b m =
        diagPair a b a * (diagPair a b b * ∏ m ∈ (Finset.univ.erase a).erase b, diagPair a b m) := by
      rw [← Finset.mul_prod_erase Finset.univ (diagPair a b) (Finset.mem_univ a)]
      congr 1
      rw [← Finset.mul_prod_erase (Finset.univ.erase a) (diagPair a b)
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    rw [hprod]
    have ha : diagPair a b a = Complex.I := by simp [diagPair]
    have hb : diagPair a b b = -Complex.I := by simp [diagPair, hab.symm]
    have hrest : ∏ m ∈ (Finset.univ.erase a).erase b, diagPair a b m = 1 := by
      refine Finset.prod_eq_one fun m hm => ?_
      have hmb : m ≠ b := (Finset.mem_erase.mp hm).1
      have hma : m ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      simp [diagPair, hma, hmb]
    rw [ha, hb, hrest]
    simp

lemma filter_diagPair {n : ℕ} {a b : Fin n} (hab : a ≠ b) [DecidablePred (fun m => diagPair a b m ≠ 1)] :
    Finset.univ.filter (fun m => diagPair a b m ≠ 1) = {a, b} := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  unfold diagPair
  by_cases hma : m = a
  · subst hma
    have hne : Complex.I ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      simp at this
    simp [hne]
  · by_cases hmb : m = b
    · subst hmb
      have hne : -Complex.I ≠ 1 := by
        intro h
        have := congrArg Complex.im h
        simp at this
      simp [hma, hne]
    · simp [hma, hmb]

lemma normalizer_maps_coord {n : ℕ} (hn : 3 ≤ n)
    {g : Matrix.orthogonalGroup (Fin n × Fin 2) ℝ}
    (hg : g ∈ Subgroup.normalizer (torus n)) (j : Fin n) :
    ∃ k' : Fin n, Submodule.map (orthLin g).toLinearMap (coordSubspace ({j} : Finset (Fin n))) =
      coordSubspace ({k'} : Finset (Fin n)) := by
  classical
  have hj : j.1 < n := j.2
  let l₁ : Fin n := if h1 : j.1 + 1 < n then ⟨j.1 + 1, h1⟩ else ⟨0, by omega⟩
  let l₂ : Fin n := if h2 : j.1 + 2 < n then ⟨j.1 + 2, h2⟩ else
    if h1 : j.1 + 1 < n then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hl₁_val : l₁.1 = if j.1 + 1 < n then j.1 + 1 else 0 := by
    dsimp [l₁]
    split_ifs <;> rfl
  have hl₂_val : l₂.1 = if j.1 + 2 < n then j.1 + 2 else if j.1 + 1 < n then 0 else 1 := by
    dsimp [l₂]
    split_ifs <;> rfl
  have hjl₁ : j ≠ l₁ := by
    intro h
    have := congrArg Fin.val h
    rw [hl₁_val] at this
    split_ifs at this <;> omega
  have hjl₂ : j ≠ l₂ := by
    intro h
    have := congrArg Fin.val h
    rw [hl₂_val] at this
    split_ifs at this <;> omega
  have hl₁₂ : l₁ ≠ l₂ := by
    intro h
    have := congrArg Fin.val h
    rw [hl₁_val, hl₂_val] at this
    split_ifs at this
    all_goals omega
  let t₁ : Matrix.orthogonalGroup (Fin n × Fin 2) ℝ :=
    ⟨realify (Matrix.diagonal (diagPair j l₁)),
      realify_mem_orthogonal (specialUnitaryGroup_le_unitaryGroup (diagPair_mem_su hjl₁))⟩
  let t₂ : Matrix.orthogonalGroup (Fin n × Fin 2) ℝ :=
    ⟨realify (Matrix.diagonal (diagPair j l₂)),
      realify_mem_orthogonal (specialUnitaryGroup_le_unitaryGroup (diagPair_mem_su hjl₂))⟩
  have ht₁ : t₁ ∈ torus n := ⟨diagPair j l₁, diagPair_mem_su hjl₁, rfl⟩
  have ht₂ : t₂ ∈ torus n := ⟨diagPair j l₂, diagPair_mem_su hjl₂, rfl⟩
  have hgt₁ : g * t₁ * g⁻¹ ∈ torus n := by
    rw [Subgroup.mem_set_normalizer_iff] at hg
    exact (hg t₁).mp ht₁
  have hgt₂ : g * t₂ * g⁻¹ ∈ torus n := by
    rw [Subgroup.mem_set_normalizer_iff] at hg
    exact (hg t₂).mp ht₂
  rcases hgt₁ with ⟨d₁, _, hd₁⟩
  rcases hgt₂ with ⟨d₂, _, hd₂⟩
  let K₁ : Finset (Fin n) := Finset.univ.filter (fun m => d₁ m ≠ 1)
  let K₂ : Finset (Fin n) := Finset.univ.filter (fun m => d₂ m ≠ 1)
  have hmap₁ : Submodule.map (orthLin g).toLinearMap (coordSubspace {j, l₁}) = coordSubspace K₁ := by
    rw [← filter_diagPair hjl₁, ← range_realify_diag_sub_one]
    change Submodule.map (orthLin g).toLinearMap (LinearMap.range (Matrix.toLin' (t₁.1 - 1))) = _
    rw [map_range_conj, hd₁, range_realify_diag_sub_one]
  have hmap₂ : Submodule.map (orthLin g).toLinearMap (coordSubspace {j, l₂}) = coordSubspace K₂ := by
    rw [← filter_diagPair hjl₂, ← range_realify_diag_sub_one]
    change Submodule.map (orthLin g).toLinearMap (LinearMap.range (Matrix.toLin' (t₂.1 - 1))) = _
    rw [map_range_conj, hd₂, range_realify_diag_sub_one]
  have hinter : ({j, l₁} : Finset (Fin n)) ∩ {j, l₂} = {j} := by
    ext m
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1 with rfl | rfl
      · rfl
      · rcases h2 with h | h
        · exact h
        · exact absurd h hl₁₂
    · rintro rfl; simp
  have hmap_j : Submodule.map (orthLin g).toLinearMap (coordSubspace {j}) =
      coordSubspace (K₁ ∩ K₂) := by
    rw [← hinter, ← coordSubspace_inf, Submodule.map_inf _ (orthLin g).injective,
      hmap₁, hmap₂, coordSubspace_inf]
  have hcard : (K₁ ∩ K₂).card = 1 := by
    have hfin := LinearEquiv.finrank_map_eq (orthLin g) (coordSubspace ({j} : Finset (Fin n)))
    change Module.finrank ℝ (Submodule.map (orthLin g).toLinearMap (coordSubspace {j})) =
      Module.finrank ℝ (coordSubspace ({j} : Finset (Fin n))) at hfin
    rw [hmap_j, finrank_coordSubspace, finrank_coordSubspace, Finset.card_singleton] at hfin
    omega
  rcases Finset.card_eq_one.mp hcard with ⟨k', hk'⟩
  exact ⟨k', by rw [hmap_j, hk']⟩

lemma permElt_mulVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n × Fin 2 → ℝ) (m : Fin n) (a : Fin 2) :
    ((permElt σ).1 *ᵥ v) (m, a) = v (σ m, a) := by
  change (realify (σ.permMatrix ℂ) *ᵥ v) (m, a) = v (σ m, a)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, realify,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  rw [Finset.sum_eq_single (σ m)]
  · fin_cases a <;> simp
  · intro k _ hk
    fin_cases a <;> simp [hk.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma orth_two_by_two_classification (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    (∃ z : ℂ, z * star z = 1 ∧
      B = !![z.re, -z.im; z.im, z.re]) ∨
    (∃ z : ℂ, z * star z = 1 ∧
      B = !![1, 0; 0, -1] * !![z.re, -z.im; z.im, z.re]) := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hB
  have h00 : B 0 0 ^ 2 + B 1 0 ^ 2 = 1 := by
    have := congr_fun (congr_fun hB 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at this
    linarith
  have h11 : B 0 1 ^ 2 + B 1 1 ^ 2 = 1 := by
    have := congr_fun (congr_fun hB 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at this
    linarith
  have h01 : B 0 0 * B 0 1 + B 1 0 * B 1 1 = 0 := by
    have := congr_fun (congr_fun hB 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, not_false_eq_true] at this
    linarith
  have hdet_sq : (-B 1 0 * B 0 1 + B 0 0 * B 1 1) ^ 2 = 1 := by
    nlinarith
  have hdet : -B 1 0 * B 0 1 + B 0 0 * B 1 1 = 1 ∨ -B 1 0 * B 0 1 + B 0 0 * B 1 1 = -1 :=
    sq_eq_one_iff.mp hdet_sq
  let z : ℂ := ⟨B 0 0, B 1 0⟩
  have hz : z * star z = 1 := by
    apply Complex.ext
    · simp only [z, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
        sub_neg_eq_add, Complex.one_re]
      linarith
    · simp only [z, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]
      ring
  rcases hdet with hd | hd
  · left
    refine ⟨z, hz, ?_⟩
    have hB01 : B 0 1 = -B 1 0 := by
      calc
        B 0 1 = B 0 1 * (B 0 0 ^ 2 + B 1 0 ^ 2) := by rw [h00, mul_one]
        _ = B 0 0 * (B 0 0 * B 0 1 + B 1 0 * B 1 1) -
              B 1 0 * (-B 1 0 * B 0 1 + B 0 0 * B 1 1) := by ring
        _ = B 0 0 * 0 - B 1 0 * 1 := by rw [h01, hd]
        _ = -B 1 0 := by ring
    have hB11 : B 1 1 = B 0 0 := by
      calc
        B 1 1 = B 1 1 * (B 0 0 ^ 2 + B 1 0 ^ 2) := by rw [h00, mul_one]
        _ = B 1 0 * (B 0 0 * B 0 1 + B 1 0 * B 1 1) +
              B 0 0 * (-B 1 0 * B 0 1 + B 0 0 * B 1 1) := by ring
        _ = B 1 0 * 0 + B 0 0 * 1 := by rw [h01, hd]
        _ = B 0 0 := by ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [z, hB01, hB11]
  · right
    refine ⟨star z, ?_, ?_⟩
    · rw [star_star, mul_comm]; exact hz
    · have hB01 : B 0 1 = B 1 0 := by
        calc
          B 0 1 = B 0 1 * (B 0 0 ^ 2 + B 1 0 ^ 2) := by rw [h00, mul_one]
          _ = B 0 0 * (B 0 0 * B 0 1 + B 1 0 * B 1 1) -
                B 1 0 * (-B 1 0 * B 0 1 + B 0 0 * B 1 1) := by ring
          _ = B 0 0 * 0 - B 1 0 * (-1) := by rw [h01, hd]
          _ = B 1 0 := by ring
      have hB11 : B 1 1 = -B 0 0 := by
        calc
          B 1 1 = B 1 1 * (B 0 0 ^ 2 + B 1 0 ^ 2) := by rw [h00, mul_one]
          _ = B 1 0 * (B 0 0 * B 0 1 + B 1 0 * B 1 1) +
                B 0 0 * (-B 1 0 * B 0 1 + B 0 0 * B 1 1) := by ring
          _ = B 1 0 * 0 + B 0 0 * (-1) := by rw [h01, hd]
          _ = -B 0 0 := by ring
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [z, hB01, hB11, Matrix.mul_apply, Fin.sum_univ_two]

lemma normalizer_le_closure {n : ℕ} (hn : 3 ≤ n) :
    Subgroup.normalizer (torus n) ≤
      Subgroup.closure (fullTorus n ∪ conjugation n ∪ permutations n) := by
  classical
  intro g hg
  have hmap : ∀ j : Fin n, ∃ k' : Fin n,
      Submodule.map (orthLin g).toLinearMap (coordSubspace ({j} : Finset (Fin n))) =
        coordSubspace ({k'} : Finset (Fin n)) :=
    normalizer_maps_coord hn hg
  choose f hf using hmap
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hfeq
    have heq : Submodule.map (orthLin g).toLinearMap (coordSubspace ({j₁} : Finset (Fin n))) =
        Submodule.map (orthLin g).toLinearMap (coordSubspace ({j₂} : Finset (Fin n))) := by
      rw [hf j₁, hf j₂, hfeq]
    have hsub : coordSubspace ({j₁} : Finset (Fin n)) = coordSubspace ({j₂} : Finset (Fin n)) :=
      Submodule.map_injective_of_injective (orthLin g).injective heq
    have hp : Pi.single ((j₁, (0 : Fin 2))) (1 : ℝ) ∈ coordSubspace ({j₂} : Finset (Fin n)) := by
      rw [← hsub, mem_coordSubspace_singleton_iff]
      intro m hm
      simp [hm]
    by_contra hne
    have h0 := ((mem_coordSubspace_singleton_iff.mp hp) j₁ hne).1
    simp at h0
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  have hσ_apply : ∀ j : Fin n, σ j = f j := fun _ => rfl
  let h : Matrix.orthogonalGroup (Fin n × Fin 2) ℝ := permElt σ * g
  have h_norm : h ∈ Subgroup.normalizer (torus n) := by
    refine Subgroup.mul_mem _ ?_ hg
    exact (closure_le_normalizer n) (Subgroup.subset_closure (Or.inr (permElt_mem_permutations σ)))
  have hh_stab : ∀ j : Fin n, ∀ v ∈ coordSubspace ({j} : Finset (Fin n)),
      h.1 *ᵥ v ∈ coordSubspace ({j} : Finset (Fin n)) := by
    intro j v hv
    have hgv : (orthLin g) v ∈ coordSubspace ({f j} : Finset (Fin n)) := by
      rw [← hf j]
      exact Submodule.mem_map_of_mem hv
    rw [mem_coordSubspace_singleton_iff]
    intro m hm
    have hperm : h.1 *ᵥ v = (permElt σ).1 *ᵥ (g.1 *ᵥ v) := by
      change (permElt σ * g).1 *ᵥ v = _
      change ((permElt σ).1 * g.1) *ᵥ v = _
      rw [Matrix.mulVec_mulVec]
    rw [hperm, permElt_mulVec, permElt_mulVec]
    have hne : σ m ≠ f j := by
      rw [hσ_apply, ← hσ_apply j, hσ_apply]
      intro heq
      exact hm (hf_inj heq)
    exact mem_coordSubspace_singleton_iff.mp hgv (σ m) hne
  have hh_zero : ∀ m j : Fin n, m ≠ j → ∀ a b : Fin 2, h.1 (m, a) (j, b) = 0 := by
    intro m j hmj a b
    let e : Fin n × Fin 2 → ℝ := Pi.single (j, b) 1
    have he_mem : e ∈ coordSubspace ({j} : Finset (Fin n)) := by
      rw [mem_coordSubspace_singleton_iff]
      intro k hk
      simp [e, hk]
    have hmul := hh_stab j e he_mem
    have h0 := mem_coordSubspace_singleton_iff.mp hmul m hmj
    have hval : (h.1 *ᵥ e) (m, a) = h.1 (m, a) (j, b) := by
      simp [e, Matrix.mulVec_single]
    rw [← hval]
    fin_cases a
    · exact h0.1
    · exact h0.2
  let B : Fin n → Matrix (Fin 2) (Fin 2) ℝ := fun j a b => h.1 (j, a) (j, b)
  have hB_orth : ∀ j : Fin n, B j ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    intro j
    rw [Matrix.mem_orthogonalGroup_iff']
    ext a b
    have hht : h.1ᵀ * h.1 = 1 := h.2.1
    have hval := congr_fun (congr_fun hht (j, a)) (j, b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type] at hval
    rw [Finset.sum_eq_single j] at hval
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply,
        Matrix.one_apply]
      simp only [Fin.sum_univ_two, Matrix.one_apply, Prod.mk.injEq, true_and] at hval
      exact hval
    · intro m _ hm
      simp [hh_zero m j hm]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  have hB_class : ∀ j : Fin n,
      (∃ z : ℂ, z * star z = 1 ∧ B j = !![z.re, -z.im; z.im, z.re]) ∨
      (∃ z : ℂ, z * star z = 1 ∧ B j = !![1, 0; 0, -1] * !![z.re, -z.im; z.im, z.re]) :=
    fun j => orth_two_by_two_classification (B j) (hB_orth j)
  have hrot_mul : ∀ (z w : ℂ),
      !![z.re, -z.im; z.im, z.re] * !![w.re, -w.im; w.im, w.re] =
        !![(z * w).re, -(z * w).im; (z * w).im, (z * w).re] := by
    intro z w
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;>
      ring
  have hrot_tr : ∀ (z : ℂ),
      (!![z.re, -z.im; z.im, z.re])ᵀ = !![(star z).re, -(star z).im; (star z).im, (star z).re] := by
    intro z
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.transpose_apply]
  have hconj2_mul : ∀ (w : ℂ),
      !![(1 : ℝ), 0; 0, -1] * !![w.re, -w.im; w.im, w.re] * !![(1 : ℝ), 0; 0, -1] =
        !![(star w).re, -(star w).im; (star w).im, (star w).re] := by
    intro w
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hconj2_tr : (!![(1 : ℝ), 0; 0, -1])ᵀ = !![(1 : ℝ), 0; 0, -1] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hblock_rot : ∀ (z w : ℂ), z * star z = 1 →
      !![z.re, -z.im; z.im, z.re] * !![w.re, -w.im; w.im, w.re] *
        (!![z.re, -z.im; z.im, z.re])ᵀ = !![w.re, -w.im; w.im, w.re] := by
    intro z w hz
    rw [hrot_tr, hrot_mul, hrot_mul, mul_assoc, mul_comm w (star z), ← mul_assoc, hz, one_mul]
  have hblock_conj : ∀ (z w : ℂ), z * star z = 1 →
      (!![1, 0; 0, -1] * !![z.re, -z.im; z.im, z.re]) * !![w.re, -w.im; w.im, w.re] *
        (!![1, 0; 0, -1] * !![z.re, -z.im; z.im, z.re])ᵀ =
          !![(star w).re, -(star w).im; (star w).im, (star w).re] := by
    intro z w hz
    rw [Matrix.transpose_mul, hconj2_tr, ← Matrix.mul_assoc, Matrix.mul_assoc (!![(1 : ℝ), 0; 0, -1]),
      Matrix.mul_assoc (!![(1 : ℝ), 0; 0, -1]), hblock_rot z w hz]
    exact hconj2_mul w
  have hsame : (∀ j : Fin n, ∃ z : ℂ, z * star z = 1 ∧ B j = !![z.re, -z.im; z.im, z.re]) ∨
      (∀ j : Fin n, ∃ z : ℂ, z * star z = 1 ∧
        B j = !![1, 0; 0, -1] * !![z.re, -z.im; z.im, z.re]) := by
    by_contra hnot
    rcases not_or.mp hnot with ⟨hnotP, hnotQ⟩
    rw [not_forall] at hnotP hnotQ
    rcases hnotP with ⟨l, hl⟩
    rcases hnotQ with ⟨j, hj⟩
    have hPj : ∃ z : ℂ, z * star z = 1 ∧ B j = !![z.re, -z.im; z.im, z.re] :=
      (hB_class j).resolve_right hj
    have hQl : ∃ z : ℂ, z * star z = 1 ∧
        B l = !![1, 0; 0, -1] * !![z.re, -z.im; z.im, z.re] :=
      (hB_class l).resolve_left hl
    have hjl : j ≠ l := by
      intro hEq
      subst hEq
      exact hl hPj
    let t : Matrix.orthogonalGroup (Fin n × Fin 2) ℝ :=
      ⟨realify (Matrix.diagonal (diagPair j l)),
        realify_mem_orthogonal (specialUnitaryGroup_le_unitaryGroup (diagPair_mem_su hjl))⟩
    have ht_mem : t ∈ torus n := ⟨diagPair j l, diagPair_mem_su hjl, rfl⟩
    have hconj : h * t * h⁻¹ ∈ torus n := by
      rw [Subgroup.mem_set_normalizer_iff] at h_norm
      exact (h_norm t).mp ht_mem
    rcases hconj with ⟨d, hd, hdeq⟩
    have hdet1 : ∏ m : Fin n, d m = 1 := (diagonal_mem_su_iff d).mp hd |>.2
    have hd_block : ∀ m : Fin n,
        !![(d m).re, -(d m).im; (d m).im, (d m).re] =
          B m * !![(diagPair j l m).re, -(diagPair j l m).im;
            (diagPair j l m).im, (diagPair j l m).re] * (B m)ᵀ := by
      intro m
      have ht1 : ∀ a c : Fin 2, (h.1 * t.1) (m, a) (m, c) =
          ∑ e : Fin 2, h.1 (m, a) (m, e) * t.1 (m, e) (m, c) := by
        intro a c
        simp only [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single m]
        · intro k _ hkm
          simp [hh_zero m k hkm.symm]
        · intro hm
          exact absurd (Finset.mem_univ m) hm
      ext a b
      have h0 := congr_fun (congr_fun hdeq (m, a)) (m, b)
      change (h.1 * t.1 * h⁻¹.1) (m, a) (m, b) = (realify (Matrix.diagonal d)) (m, a) (m, b) at h0
      rw [orth_inv_val] at h0
      have hLHS : (realify (Matrix.diagonal d)) (m, a) (m, b) =
          !![(d m).re, -(d m).im; (d m).im, (d m).re] a b := by
        fin_cases a <;> fin_cases b <;> simp [realify]
      rw [← hLHS, ← h0]
      have ht_eq : ∀ e c : Fin 2, t.1 (m, e) (m, c) =
          !![(diagPair j l m).re, -(diagPair j l m).im;
            (diagPair j l m).im, (diagPair j l m).re] e c := by
        intro e c
        fin_cases e <;> fin_cases c <;> simp [t, realify]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Matrix.transpose_apply]
      rw [Finset.sum_eq_single m]
      · rw [Fin.sum_univ_two, ht1 a 0, ht1 a 1, Fin.sum_univ_two, Fin.sum_univ_two]
        simp_rw [ht_eq]
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply]
      · intro k _ hkm
        simp [hh_zero m k hkm.symm]
      · intro hm
        exact absurd (Finset.mem_univ m) hm
    have hdm : ∀ m : Fin n,
        d m = diagPair j l m ∨ d m = star (diagPair j l m) := by
      intro m
      rcases hB_class m with ⟨z, hz, hBm⟩ | ⟨z, hz, hBm⟩
      · left
        have hblk := hd_block m
        rw [hBm, hblock_rot z _ hz] at hblk
        apply Complex.ext
        · simpa using congr_fun (congr_fun hblk 0) 0
        · simpa using congr_fun (congr_fun hblk 1) 0
      · right
        have hblk := hd_block m
        rw [hBm, hblock_conj z _ hz] at hblk
        apply Complex.ext
        · simpa using congr_fun (congr_fun hblk 0) 0
        · simpa using congr_fun (congr_fun hblk 1) 0
    have hdj : d j = Complex.I := by
      rcases hPj with ⟨z, hz, hBj⟩
      have hblk := hd_block j
      rw [hBj, hblock_rot z _ hz] at hblk
      have hdiag : diagPair j l j = Complex.I := by simp [diagPair]
      rw [hdiag] at hblk
      apply Complex.ext
      · simpa using congr_fun (congr_fun hblk 0) 0
      · simpa using congr_fun (congr_fun hblk 1) 0
    have hdl : d l = Complex.I := by
      rcases hQl with ⟨z, hz, hBl⟩
      have hblk := hd_block l
      rw [hBl, hblock_conj z _ hz] at hblk
      have hdiag : diagPair j l l = -Complex.I := by simp [diagPair, hjl.symm]
      rw [hdiag] at hblk
      apply Complex.ext
      · simpa [Complex.conj_I] using congr_fun (congr_fun hblk 0) 0
      · simpa [Complex.conj_I] using congr_fun (congr_fun hblk 1) 0
    have hprod_eq : ∏ m : Fin n, d m = -1 := by
      have hprod : ∏ m : Fin n, d m =
          d j * (d l * ∏ m ∈ (Finset.univ.erase j).erase l, d m) := by
        rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ j)]
        congr 1
        rw [← Finset.mul_prod_erase (Finset.univ.erase j) d
          (Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_univ l⟩)]
      rw [hprod]
      have hrest : ∏ m ∈ (Finset.univ.erase j).erase l, d m = 1 := by
        refine Finset.prod_eq_one fun m hm => ?_
        have hml : m ≠ l := (Finset.mem_erase.mp hm).1
        have hmj : m ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        have hdiag : diagPair j l m = 1 := by simp [diagPair, hmj, hml]
        rcases hdm m with h1 | h1
        · rw [h1, hdiag]
        · rw [h1, hdiag, star_one]
      rw [hdj, hdl, hrest, mul_one, Complex.I_mul_I]
    rw [hprod_eq] at hdet1
    norm_num at hdet1
  have hg_eq : g = (permElt σ)⁻¹ * h := by
    dsimp [h]
    group
  rw [hg_eq]
  refine Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inr (permElt_mem_permutations σ)))) ?_
  rcases hsame with hP | hQ
  · choose d hd using hP
    have hh_mem : h ∈ fullTorus n := by
      refine ⟨d, (diagonal_mem_unitary_iff d).mpr fun j => (hd j).1, ?_⟩
      ext ⟨m, a⟩ ⟨k, b⟩
      by_cases hmk : m = k
      · subst hmk
        have hBm := congr_fun (congr_fun (hd m).2 a) b
        change B m a b = _ at hBm
        fin_cases a <;> fin_cases b <;> simpa [B, realify] using hBm
      · rw [hh_zero m k hmk a b]
        fin_cases a <;> fin_cases b <;> simp [realify, hmk]
    exact Subgroup.subset_closure (Or.inl (Or.inl hh_mem))
  · choose d hd using hQ
    let h' : Matrix.orthogonalGroup (Fin n × Fin 2) ℝ := conjElt n * h
    have hh'_mem : h' ∈ fullTorus n := by
      refine ⟨d, (diagonal_mem_unitary_iff d).mpr fun j => (hd j).1, ?_⟩
      ext ⟨m, a⟩ ⟨k, b⟩
      change (conjMat n * h.1) (m, a) (k, b) = realify (Matrix.diagonal d) (m, a) (k, b)
      have hconj_mul : (conjMat n * h.1) (m, a) (k, b) = (if a = 0 then 1 else -1) * h.1 (m, a) (k, b) := by
        rw [conjMat, Matrix.diagonal_mul]
      rw [hconj_mul]
      by_cases hmk : m = k
      · subst hmk
        have hBm := congr_fun (congr_fun (hd m).2 a) b
        change B m a b = _ at hBm
        fin_cases a <;> fin_cases b <;>
          simp [B, Matrix.mul_apply, Fin.sum_univ_two, realify] at hBm ⊢ <;>
          linarith
      · rw [hh_zero m k hmk a b, mul_zero]
        fin_cases a <;> fin_cases b <;> simp [realify, hmk]
    have hh_eq : h = conjElt n * h' := by
      dsimp [h']
      have hc : conjElt n * conjElt n = 1 := by
        apply Subtype.ext
        exact conjMat_mul_self n
      rw [← mul_assoc, hc, one_mul]
    rw [hh_eq]
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inl (Or.inr (conjElt_mem_conjugation n))))
      (Subgroup.subset_closure (Or.inl (Or.inl hh'_mem)))

end Solution_mo_364759

theorem OMA.solution : type_of% @OMA.S_mo_364759.main := by
  intro k hk
  exact le_antisymm
    (Solution_mo_364759.normalizer_le_closure (by omega))
    (Solution_mo_364759.closure_le_normalizer (k + 1))
