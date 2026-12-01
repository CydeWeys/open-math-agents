import OMAStatements.S_mo_92846

open Matrix

private lemma skew_ind : ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ = -A →
    ∃ O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∃ a : ℕ → ℝ,
      O * A * Oᵀ = OMA.S_mo_92846.skewBlockDiagonal n a := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | m
    · intro A _
      refine ⟨1, one_mem _, fun _ => 0, ?_⟩
      ext i
      exact i.elim0
    · intro A hA
      refine ⟨1, one_mem _, fun _ => 0, ?_⟩
      have h00 : A 0 0 = 0 := by
        have h := congr_fun (congr_fun hA 0) 0
        simp only [transpose_apply, Matrix.neg_apply] at h
        linarith
      ext i j
      fin_cases i; fin_cases j
      simp [OMA.S_mo_92846.skewBlockDiagonal, h00]
    · intro A hA
      by_cases hAz : A = 0
      · refine ⟨1, one_mem _, fun _ => 0, ?_⟩
        rw [hAz]
        ext i j
        simp only [mul_zero, zero_mul, Matrix.zero_apply, OMA.S_mo_92846.skewBlockDiagonal,
          of_apply]
        split_ifs <;> simp
      · let B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := -(A * A)
        have hB_eq : B = Aᵀ * A := by
          dsimp [B]
          rw [hA, neg_mul]
        have hB_herm : B.IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hB_eq,
            transpose_mul, transpose_transpose]
        have hquad : ∀ v : EuclideanSpace ℝ (Fin (m + 2)),
            inner ℝ v (WithLp.toLp 2 (B *ᵥ ⇑v)) = ∑ k, (A *ᵥ ⇑v) k ^ 2 := by
          intro v
          rw [PiLp.inner_apply]
          simp only [WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
          have h1 : (∑ i, (B *ᵥ ⇑v) i * v i) = ⇑v ⬝ᵥ (B *ᵥ ⇑v) := by
            simp [dotProduct, mul_comm]
          rw [h1, hB_eq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
          simp [dotProduct, sq]
        have hex : ∃ i₀ : Fin (m + 2), 0 < hB_herm.eigenvalues i₀ := by
          by_contra hno
          push_neg at hno
          have hzero_b : ∀ i : Fin (m + 2), A *ᵥ ⇑(hB_herm.eigenvectorBasis i) = 0 := by
            intro i
            have hev : B *ᵥ ⇑(hB_herm.eigenvectorBasis i) =
                hB_herm.eigenvalues i • ⇑(hB_herm.eigenvectorBasis i) :=
              hB_herm.mulVec_eigenvectorBasis i
            have hq := hquad (hB_herm.eigenvectorBasis i)
            have hnorm : ‖hB_herm.eigenvectorBasis i‖ = 1 :=
              (hB_herm.eigenvectorBasis.orthonormal.1 i)
            have hin : inner ℝ (hB_herm.eigenvectorBasis i)
                (WithLp.toLp 2 (B *ᵥ ⇑(hB_herm.eigenvectorBasis i))) =
                hB_herm.eigenvalues i := by
              rw [hev]
              have hcast : WithLp.toLp 2 (hB_herm.eigenvectorBasis i : Fin (m + 2) → ℝ) =
                  hB_herm.eigenvectorBasis i := rfl
              have : WithLp.toLp 2 (hB_herm.eigenvalues i • ⇑(hB_herm.eigenvectorBasis i)) =
                  hB_herm.eigenvalues i • hB_herm.eigenvectorBasis i := rfl
              rw [this, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
            rw [hin] at hq
            have hsum0 : ∑ k, (A *ᵥ ⇑(hB_herm.eigenvectorBasis i)) k ^ 2 = 0 :=
              le_antisymm (by linarith [hno i]) (Finset.sum_nonneg fun k _ => sq_nonneg _)
            rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)] at hsum0
            ext k
            exact sq_eq_zero_iff.mp (hsum0 k (Finset.mem_univ k))
          have hzero_all : ∀ x : EuclideanSpace ℝ (Fin (m + 2)), A *ᵥ ⇑x = 0 := by
            intro x
            have hx := (hB_herm.eigenvectorBasis.toBasis.sum_repr x).symm
            have hx_fun : (⇑x : Fin (m + 2) → ℝ) =
                ∑ i, hB_herm.eigenvectorBasis.toBasis.repr x i • ⇑(hB_herm.eigenvectorBasis i) := by
              ext k
              have := congr_fun (congr_arg WithLp.ofLp hx) k
              simpa using this
            rw [hx_fun, mulVec_sum]
            simp only [mulVec_smul, hzero_b, smul_zero, Finset.sum_const_zero]
          apply hAz
          ext p q
          have h := congr_fun (hzero_all (EuclideanSpace.single q 1)) p
          simpa [mulVec_single] using h
        obtain ⟨i₀, hi₀⟩ := hex
        let μ : ℝ := hB_herm.eigenvalues i₀
        have hμ : 0 < μ := hi₀
        let a₀ : ℝ := Real.sqrt μ
        have ha₀_pos : 0 < a₀ := Real.sqrt_pos.mpr hμ
        have ha₀_sq : a₀ ^ 2 = μ := Real.sq_sqrt hμ.le
        let u : EuclideanSpace ℝ (Fin (m + 2)) := hB_herm.eigenvectorBasis i₀
        let w : EuclideanSpace ℝ (Fin (m + 2)) := (-a₀⁻¹) • WithLp.toLp 2 (A *ᵥ ⇑u)
        have hu_norm : ‖u‖ = 1 := hB_herm.eigenvectorBasis.orthonormal.1 i₀
        have hskew_dot : ∀ x y : Fin (m + 2) → ℝ, x ⬝ᵥ (A *ᵥ y) = -(y ⬝ᵥ (A *ᵥ x)) := by
          intro x y
          simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have hpq : A q p = -A p q := by
            have h := congr_fun (congr_fun hA p) q
            simpa using h
          rw [hpq]
          ring
        have huAu : ⇑u ⬝ᵥ (A *ᵥ ⇑u) = 0 := by
          have h1 := hskew_dot ⇑u ⇑u
          linarith
        have huw : inner ℝ u w = 0 := by
          dsimp [w]
          rw [real_inner_smul_right, PiLp.inner_apply]
          have : (∑ i, (WithLp.toLp 2 (A *ᵥ ⇑u)) i * u i) = ⇑u ⬝ᵥ (A *ᵥ ⇑u) := by
            simp [dotProduct, mul_comm]
          simp only [WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
          rw [this, huAu, mul_zero]
        have hw_norm : ‖w‖ = 1 := by
          have hw_sq : ‖w‖ ^ 2 = 1 := by
            dsimp [w]
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr ha₀_pos), mul_pow,
              EuclideanSpace.real_norm_sq_eq]
            simp only [WithLp.ofLp_toLp]
            have hq := hquad u
            have hev : B *ᵥ ⇑u = μ • ⇑u := hB_herm.mulVec_eigenvectorBasis i₀
            have hin : inner ℝ u (WithLp.toLp 2 (B *ᵥ ⇑u)) = μ := by
              rw [hev]
              have : WithLp.toLp 2 (μ • ⇑u) = μ • u := rfl
              rw [this, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
            rw [hin] at hq
            rw [← hq, inv_pow, ha₀_sq]
            field_simp [hμ.ne']
          have hnn : 0 ≤ ‖w‖ := norm_nonneg _
          nlinarith
        have hAu : A *ᵥ ⇑u = (-a₀) • ⇑w := by
          dsimp [w]
          change A *ᵥ ⇑u = (-a₀) • ((-a₀⁻¹) • (A *ᵥ ⇑u))
          rw [smul_smul]
          have : (-a₀) * (-a₀⁻¹) = 1 := by field_simp [ha₀_pos.ne']
          rw [this, one_smul]
        have hAw : A *ᵥ ⇑w = a₀ • ⇑u := by
          dsimp [w]
          change A *ᵥ ((-a₀⁻¹) • (A *ᵥ ⇑u)) = a₀ • ⇑u
          rw [mulVec_smul, mulVec_mulVec, show A * A = -B from (neg_neg (A * A)).symm,
            neg_mulVec, hB_herm.mulVec_eigenvectorBasis i₀]
          ext k
          simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
          change -a₀⁻¹ * -(μ * u k) = a₀ * u k
          rw [← ha₀_sq]
          field_simp [ha₀_pos.ne']
        let v_init : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2)) := fun i => if i = 0 then u else w
        have hv_orth : Orthonormal ℝ (({0, 1} : Set (Fin (m + 2))).domRestrict v_init) := by
          rw [orthonormal_iff_ite]
          rintro ⟨i, hi⟩ ⟨j, hj⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
          simp only [Set.domRestrict_apply, v_init]
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
          · simp [hu_norm]
          · simp [huw]
          · simp [Fin.zero_ne_one.symm, real_inner_comm, huw]
          · simp [hw_norm]
        obtain ⟨b₀, hb₀⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq
          (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = Fintype.card (Fin (m + 2)))
        have hb₀0 : b₀ 0 = u := hb₀ 0 (by simp)
        have hb₀1 : b₀ 1 = w := hb₀ 1 (by simp)
        let M₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
          (EuclideanSpace.basisFun (Fin (m + 2)) ℝ).toBasis.toMatrix b₀.toBasis
        have hM₀_det := OrthonormalBasis.det_to_matrix_orthonormalBasis_real
          (EuclideanSpace.basisFun (Fin (m + 2)) ℝ) b₀
        let e : Equiv.Perm (Fin (m + 2)) := if M₀.det = 1 then Equiv.refl _ else Equiv.swap 0 1
        let b : OrthonormalBasis (Fin (m + 2)) ℝ (EuclideanSpace ℝ (Fin (m + 2))) := b₀.reindex e
        let a_first : ℝ := if M₀.det = 1 then a₀ else -a₀
        let M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
          (EuclideanSpace.basisFun (Fin (m + 2)) ℝ).toBasis.toMatrix b.toBasis
        have hM_orth : M ∈ Matrix.orthogonalGroup (Fin (m + 2)) ℝ :=
          OrthonormalBasis.toMatrix_orthonormalBasis_mem_orthogonal _ b
        have hM_sub : M = M₀.submatrix id e.symm := by
          ext i j
          simp only [M, M₀, b, submatrix_apply, id_eq, Module.Basis.toMatrix_apply,
            OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_reindex, Function.comp_apply]
        have hM_det : M.det = 1 := by
          rw [hM_sub, ← Matrix.det_transpose, Matrix.transpose_submatrix,
            Matrix.det_permute e.symm M₀ᵀ, Matrix.det_transpose]
          by_cases h1 : M₀.det = 1
          · have he : e = Equiv.refl _ := if_pos h1
            simp [he, h1]
          · have hm1 : M₀.det = -1 := hM₀_det.resolve_left h1
            have he : e = Equiv.swap 0 1 := if_neg h1
            have hne : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
            rw [he, Equiv.symm_swap, Equiv.Perm.sign_swap hne, hm1]
            norm_num
        let P : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Mᵀ
        have hP_mem : P ∈ Matrix.specialOrthogonalGroup (Fin (m + 2)) ℝ := by
          rw [Matrix.mem_specialOrthogonalGroup_iff]
          refine ⟨Matrix.transpose_mem_unitaryGroup_iff.mpr hM_orth, ?_⟩
          rw [Matrix.det_transpose, hM_det]
        let A' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := P * A * Pᵀ
        have hA'_skew : A'ᵀ = -A' := by
          dsimp [A']
          rw [transpose_mul, transpose_mul, transpose_transpose, hA, neg_mul, mul_neg, mul_assoc]
        have hb_col : ∀ i k : Fin (m + 2), P i k = (b i) k := by
          intro i k
          change ((EuclideanSpace.basisFun (Fin (m + 2)) ℝ).toBasis.toMatrix b.toBasis) k i =
            (b i) k
          rw [Module.Basis.toMatrix_apply]
          simp
        have hA'_entry : ∀ i j : Fin (m + 2),
            A' i j = inner ℝ (b i) (WithLp.toLp 2 (A *ᵥ ⇑(b j))) := by
          intro i j
          dsimp [A']
          rw [mul_assoc, mul_apply]
          simp_rw [hb_col, mul_apply, transpose_apply, hb_col]
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial, mulVec, dotProduct]
          ring_nf
        have hb0_mul : A *ᵥ ⇑(b 0) = (-a_first) • ⇑(b 1) := by
          by_cases h1 : M₀.det = 1
          · have hb0' : b 0 = u := by simp [b, e, h1, hb₀0]
            have hb1' : b 1 = w := by simp [b, e, h1, hb₀1]
            have ha' : a_first = a₀ := if_pos h1
            rw [hb0', hb1', ha', hAu]
          · have hb0' : b 0 = w := by simp [b, e, h1, hb₀1]
            have hb1' : b 1 = u := by simp [b, e, h1, hb₀0]
            have ha' : a_first = -a₀ := if_neg h1
            rw [hb0', hb1', ha', neg_neg, hAw]
        have hb1_mul : A *ᵥ ⇑(b 1) = a_first • ⇑(b 0) := by
          by_cases h1 : M₀.det = 1
          · have hb0' : b 0 = u := by simp [b, e, h1, hb₀0]
            have hb1' : b 1 = w := by simp [b, e, h1, hb₀1]
            have ha' : a_first = a₀ := if_pos h1
            rw [hb0', hb1', ha', hAw]
          · have hb0' : b 0 = w := by simp [b, e, h1, hb₀1]
            have hb1' : b 1 = u := by simp [b, e, h1, hb₀0]
            have ha' : a_first = -a₀ := if_neg h1
            rw [hb0', hb1', ha', hAu]
        have hA'_00 : A' 0 0 = 0 := by
          rw [hA'_entry, hb0_mul]
          have : WithLp.toLp 2 ((-a_first) • ⇑(b 1)) = (-a_first) • b 1 := rfl
          rw [this, real_inner_smul_right, b.orthonormal.inner_eq_zero Fin.zero_ne_one, mul_zero]
        have hA'_11 : A' 1 1 = 0 := by
          rw [hA'_entry, hb1_mul]
          have : WithLp.toLp 2 (a_first • ⇑(b 0)) = a_first • b 0 := rfl
          rw [this, real_inner_smul_right, b.orthonormal.inner_eq_zero Fin.zero_ne_one.symm,
            mul_zero]
        have hA'_01 : A' 0 1 = a_first := by
          rw [hA'_entry, hb1_mul]
          have : WithLp.toLp 2 (a_first • ⇑(b 0)) = a_first • b 0 := rfl
          rw [this, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow,
            mul_one]
        have hA'_10 : A' 1 0 = -a_first := by
          have h := congr_fun (congr_fun hA'_skew 1) 0
          simp only [transpose_apply, Matrix.neg_apply, hA'_01] at h
          linarith
        let eSum : Fin 2 ⊕ Fin m ≃ Fin (m + 2) := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 m))
        have he_inr : ∀ k : Fin m, (eSum (Sum.inr k) : ℕ) = 2 + (k : ℕ) := fun k => by
          simp [eSum]
          omega
        have hA'_0k : ∀ k : Fin m, A' 0 (eSum (Sum.inr k)) = 0 := by
          intro k
          have hne : (1 : Fin (m + 2)) ≠ eSum (Sum.inr k) := by
            intro heq
            have := congr_arg Fin.val heq
            rw [he_inr k] at this
            simp only [Fin.val_one] at this
            omega
          rw [hA'_entry]
          have hsym : inner ℝ (b 0) (WithLp.toLp 2 (A *ᵥ ⇑(b (eSum (Sum.inr k))))) =
              -inner ℝ (WithLp.toLp 2 (A *ᵥ ⇑(b 0))) (b (eSum (Sum.inr k))) := by
            rw [PiLp.inner_apply, PiLp.inner_apply]
            simp only [RCLike.inner_apply, conj_trivial]
            have h1 : (∑ i, (A *ᵥ ⇑(b (eSum (Sum.inr k)))) i * (b 0) i) =
                ⇑(b 0) ⬝ᵥ (A *ᵥ ⇑(b (eSum (Sum.inr k)))) := by
              simp [dotProduct, mul_comm]
            have h2 : (∑ i, (b (eSum (Sum.inr k))) i * (A *ᵥ ⇑(b 0)) i) =
                ⇑(b (eSum (Sum.inr k))) ⬝ᵥ (A *ᵥ ⇑(b 0)) := by
              simp [dotProduct, mul_comm]
            rw [h1, h2, hskew_dot]
          rw [hsym, hb0_mul]
          have : WithLp.toLp 2 ((-a_first) • ⇑(b 1)) = (-a_first) • b 1 := rfl
          rw [this, real_inner_smul_left, b.orthonormal.inner_eq_zero hne, mul_zero, neg_zero]
        have hA'_1k : ∀ k : Fin m, A' 1 (eSum (Sum.inr k)) = 0 := by
          intro k
          have hne : (0 : Fin (m + 2)) ≠ eSum (Sum.inr k) := by
            intro heq
            have := congr_arg Fin.val heq
            rw [he_inr k] at this
            simp only [Fin.val_zero] at this
            omega
          rw [hA'_entry]
          have hsym : inner ℝ (b 1) (WithLp.toLp 2 (A *ᵥ ⇑(b (eSum (Sum.inr k))))) =
              -inner ℝ (WithLp.toLp 2 (A *ᵥ ⇑(b 1))) (b (eSum (Sum.inr k))) := by
            rw [PiLp.inner_apply, PiLp.inner_apply]
            simp only [RCLike.inner_apply, conj_trivial]
            have h1 : (∑ i, (A *ᵥ ⇑(b (eSum (Sum.inr k)))) i * (b 1) i) =
                ⇑(b 1) ⬝ᵥ (A *ᵥ ⇑(b (eSum (Sum.inr k)))) := by
              simp [dotProduct, mul_comm]
            have h2 : (∑ i, (b (eSum (Sum.inr k))) i * (A *ᵥ ⇑(b 1)) i) =
                ⇑(b (eSum (Sum.inr k))) ⬝ᵥ (A *ᵥ ⇑(b 1)) := by
              simp [dotProduct, mul_comm]
            rw [h1, h2, hskew_dot]
          rw [hsym, hb1_mul]
          have : WithLp.toLp 2 (a_first • ⇑(b 0)) = a_first • b 0 := rfl
          rw [this, real_inner_smul_left, b.orthonormal.inner_eq_zero hne, mul_zero, neg_zero]
        have hA'_k0 : ∀ k : Fin m, A' (eSum (Sum.inr k)) 0 = 0 := fun k => by
          have h := congr_fun (congr_fun hA'_skew (eSum (Sum.inr k))) 0
          simp only [transpose_apply, Matrix.neg_apply, hA'_0k k] at h
          linarith
        have hA'_k1 : ∀ k : Fin m, A' (eSum (Sum.inr k)) 1 = 0 := fun k => by
          have h := congr_fun (congr_fun hA'_skew (eSum (Sum.inr k))) 1
          simp only [transpose_apply, Matrix.neg_apply, hA'_1k k] at h
          linarith
        let A_tail : Matrix (Fin m) (Fin m) ℝ :=
          Matrix.of fun k l => A' (eSum (Sum.inr k)) (eSum (Sum.inr l))
        have hA_tail_skew : A_tailᵀ = -A_tail := by
          ext k l
          have h := congr_fun (congr_fun hA'_skew (eSum (Sum.inr k))) (eSum (Sum.inr l))
          simpa [A_tail] using h
        obtain ⟨O₁, hO₁_mem, a_tail, hO₁_eq⟩ := ih m (by omega) A_tail hA_tail_skew
        rw [Matrix.mem_specialOrthogonalGroup_iff] at hO₁_mem
        have hO₁_orth : O₁ * O₁ᵀ = 1 := by simpa [Matrix.mem_orthogonalGroup_iff] using hO₁_mem.1
        have hO₁_det : O₁.det = 1 := hO₁_mem.2
        let O_lift : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
          Matrix.reindex eSum eSum (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 O₁)
        have hO_lift_mem : O_lift ∈ Matrix.specialOrthogonalGroup (Fin (m + 2)) ℝ := by
          rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
          refine ⟨?_, ?_⟩
          · have hOeq : O_lift = Matrix.reindexRingEquiv ℝ eSum
                (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 O₁) := rfl
            have htr : O_liftᵀ = Matrix.reindexRingEquiv ℝ eSum
                (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 O₁)ᵀ := by
              ext i j; simp [O_lift]
            rw [htr, hOeq, ← map_mul, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
            simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
              add_zero, zero_add, Matrix.transpose_zero, hO₁_orth, Matrix.fromBlocks_one, map_one]
          · show (Matrix.reindex eSum eSum
                (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 O₁)).det = 1
            rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, hO₁_det,
              one_mul]
        let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, a_first; -a_first, 0]
        have he0 : eSum (Sum.inl 0) = 0 := by ext; simp [eSum]
        have he1 : eSum (Sum.inl 1) = 1 := by ext; simp [eSum]
        have hA'_blocks : A' = Matrix.reindex eSum eSum (Matrix.fromBlocks A₂ 0 0 A_tail) := by
          ext i j
          obtain ⟨x, rfl⟩ := eSum.surjective i
          obtain ⟨y, rfl⟩ := eSum.surjective j
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
          rcases x with r | k <;> rcases y with s | l
          · fin_cases r <;> fin_cases s <;>
              simp [he0, he1, A₂, hA'_00, hA'_01, hA'_10, hA'_11]
          · fin_cases r
            · simpa [he0] using hA'_0k l
            · simpa [he1] using hA'_1k l
          · fin_cases s
            · simpa [he0] using hA'_k0 k
            · simpa [he1] using hA'_k1 k
          · simp [A_tail]
        let O : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := O_lift * P
        have hO_mem : O ∈ Matrix.specialOrthogonalGroup (Fin (m + 2)) ℝ :=
          mul_mem hO_lift_mem hP_mem
        let a : ℕ → ℝ := fun k => if k = 0 then a_first else a_tail (k - 1)
        refine ⟨O, hO_mem, a, ?_⟩
        have hprod : O * A * Oᵀ =
            Matrix.reindex eSum eSum (Matrix.fromBlocks A₂ 0 0 (OMA.S_mo_92846.skewBlockDiagonal m a_tail)) := by
          calc
            O * A * Oᵀ = O_lift * (P * A * Pᵀ) * O_liftᵀ := by
              dsimp [O]
              rw [Matrix.transpose_mul]
              simp only [Matrix.mul_assoc]
            _ = O_lift * A' * O_liftᵀ := rfl
            _ = Matrix.reindexRingEquiv ℝ eSum
                  (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 O₁) *
                Matrix.reindexRingEquiv ℝ eSum (Matrix.fromBlocks A₂ 0 0 A_tail) *
                Matrix.reindexRingEquiv ℝ eSum
                  (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 O₁)ᵀ := by
              have hOeq : O_lift = Matrix.reindexRingEquiv ℝ eSum
                  (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 O₁) := rfl
              have htr : O_liftᵀ = Matrix.reindexRingEquiv ℝ eSum
                  (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 O₁)ᵀ := by
                ext i j; simp [O_lift]
              rw [htr, hOeq, hA'_blocks]
              rfl
            _ = Matrix.reindex eSum eSum
                  (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 O₁ *
                   Matrix.fromBlocks A₂ 0 0 A_tail *
                   (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 O₁)ᵀ) := by
              rw [← map_mul, ← map_mul]
              rfl
            _ = Matrix.reindex eSum eSum
                  (Matrix.fromBlocks A₂ 0 0 (OMA.S_mo_92846.skewBlockDiagonal m a_tail)) := by
              rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
                Matrix.fromBlocks_multiply]
              simp [Matrix.transpose_one, hO₁_eq]
        rw [hprod]
        ext i j
        obtain ⟨x, rfl⟩ := eSum.surjective i
        obtain ⟨y, rfl⟩ := eSum.surjective j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        rcases x with r | k <;> rcases y with s | l
        · fin_cases r <;> fin_cases s <;>
            simp [he0, he1, A₂, OMA.S_mo_92846.skewBlockDiagonal, a]
        · fin_cases r <;>
            simp [he0, he1, he_inr l, OMA.S_mo_92846.skewBlockDiagonal, Nat.not_even_one] <;>
            omega
        · fin_cases s <;>
            simp [he0, he1, he_inr k, OMA.S_mo_92846.skewBlockDiagonal, Nat.not_even_one] <;>
            omega
        · simp only [Matrix.fromBlocks_apply₂₂, OMA.S_mo_92846.skewBlockDiagonal, Matrix.of_apply,
            he_inr k, he_inr l]
          have hk_even : Even (2 + (k : ℕ)) ↔ Even (k : ℕ) := by simp [Nat.even_add]
          have hl_even : Even (2 + (l : ℕ)) ↔ Even (l : ℕ) := by simp [Nat.even_add]
          have hk_div : (2 + (k : ℕ)) / 2 = (k : ℕ) / 2 + 1 := by omega
          have hl_div : (2 + (l : ℕ)) / 2 = (l : ℕ) / 2 + 1 := by omega
          have hadd1 : (2 + (k : ℕ)) + 1 = 2 + (l : ℕ) ↔ (k : ℕ) + 1 = (l : ℕ) := by omega
          have hadd2 : (2 + (l : ℕ)) + 1 = 2 + (k : ℕ) ↔ (l : ℕ) + 1 = (k : ℕ) := by omega
          simp only [hadd1, hadd2, hk_even, hl_even, hk_div, hl_div, a, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_92846.main :=
  fun n A hA => skew_ind n A hA
