import OMAStatements.S_mo_465882

open scoped InnerProductSpace Matrix

theorem OMA.solution : type_of% @OMA.S_mo_465882.main := by
  intro k n a b A B L T kernelBasis
  have hL_symm : L.transpose = L := by
    simp [L, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hT_symm : ∀ x y : EuclideanSpace ℝ (Fin k), ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by
    intro x y
    simp only [T, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.piLp_ofLp_toEuclideanLin, Matrix.toLin'_apply']
    calc ∑ i, y.ofLp i * (L *ᵥ x.ofLp) i
        = ∑ i, ∑ j, y.ofLp i * (L i j * x.ofLp j) := by
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ j, ∑ i, (L i j * y.ofLp i) * x.ofLp j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j, (L *ᵥ y.ofLp) j * x.ofLp j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hij : ∀ i, L i j = L j i := fun i => congr_fun (congr_fun hL_symm j) i
          simp [Matrix.mulVec, dotProduct, Finset.sum_mul, hij]
  have hdim : Module.finrank ℝ (LinearMap.ker T)ᗮ = k - n := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker T)
    have hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
    have hker : Module.finrank ℝ (LinearMap.ker T) = n :=
      (Module.finrank_eq_card_basis kernelBasis).trans (Fintype.card_fin n)
    omega
  let U : OrthonormalBasis (Fin (k - n)) ℝ (LinearMap.ker T)ᗮ :=
    (stdOrthonormalBasis ℝ (LinearMap.ker T)ᗮ).reindex (finCongr hdim)
  refine ⟨U, ?_⟩
  intro C
  have hT_mem : ∀ j : Fin (k - n), T (U j : EuclideanSpace ℝ (Fin k)) ∈ (LinearMap.ker T)ᗮ := by
    intro j w hw
    rw [← hT_symm, hw, inner_zero_left]
  have hTU : ∀ j : Fin (k - n),
      T (U j : EuclideanSpace ℝ (Fin k)) = ∑ i, C i j • (U i : EuclideanSpace ℝ (Fin k)) := by
    intro j
    let y : (LinearMap.ker T)ᗮ := ⟨T (U j : EuclideanSpace ℝ (Fin k)), hT_mem j⟩
    have hy : y = ∑ i, ⟪U i, y⟫_ℝ • U i := (U.sum_repr' y).symm
    have hyE := congr_arg Subtype.val hy
    simpa [y, C, Submodule.coe_sum, Submodule.coe_smul, OrthonormalBasis.coe_toBasis] using hyE
  refine ⟨?_, ?_⟩
  · by_contra hdet
    obtain ⟨v, hv0, hCv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let w : (LinearMap.ker T)ᗮ := ∑ j, v j • U j
    have hw0 : (w : EuclideanSpace ℝ (Fin k)) ≠ 0 := by
      intro hw
      have hw' : w = 0 := Subtype.ext hw
      have hv_zero : ∀ j, v j = 0 := fun j => by
        have := congr_fun (congr_arg DFunLike.coe (U.toBasis.repr.map_eq_zero_iff.mpr hw')) j
        simpa [w, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using this
      exact hv0 (funext hv_zero)
    have hw_ker : (w : EuclideanSpace ℝ (Fin k)) ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker]
      calc T (w : EuclideanSpace ℝ (Fin k))
          = ∑ j, v j • T (U j : EuclideanSpace ℝ (Fin k)) := by
            simp [w, map_sum, map_smul]
        _ = ∑ j, v j • ∑ i, C i j • (U i : EuclideanSpace ℝ (Fin k)) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hTU j]
        _ = ∑ i, (C *ᵥ v) i • (U i : EuclideanSpace ℝ (Fin k)) := by
            simp_rw [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Matrix.mulVec, dotProduct, Finset.sum_smul, mul_comm]
        _ = 0 := by simp [hCv]
    have hw_perp : (w : EuclideanSpace ℝ (Fin k)) ∈ (LinearMap.ker T)ᗮ := w.2
    have hzero : (w : EuclideanSpace ℝ (Fin k)) = 0 :=
      (Submodule.inf_orthogonal_eq_bot (LinearMap.ker T)).le ⟨hw_ker, hw_perp⟩
    exact hw0 hzero
  · have hcompl : IsCompl (LinearMap.ker T) (LinearMap.ker T)ᗮ :=
      Submodule.isCompl_orthogonal (LinearMap.ker T)
    let e := Submodule.prodEquivOfIsCompl (LinearMap.ker T) (LinearMap.ker T)ᗮ hcompl
    let Bfull : Module.Basis (Fin n ⊕ Fin (k - n)) ℝ (EuclideanSpace ℝ (Fin k)) :=
      (kernelBasis.prod U.toBasis).map e
    have hB_inl : ∀ j, Bfull (Sum.inl j) = (kernelBasis j : EuclideanSpace ℝ (Fin k)) := by
      intro j
      simp [Bfull, e, Module.Basis.prod_apply]
    have hB_inr : ∀ j, Bfull (Sum.inr j) = (U j : EuclideanSpace ℝ (Fin k)) := by
      intro j
      simp [Bfull, e, Module.Basis.prod_apply]
    have hM : LinearMap.toMatrix Bfull Bfull T = Matrix.fromBlocks 0 0 0 C := by
      ext p q
      rw [LinearMap.toMatrix_apply]
      rcases q with j | j
      · have h0 : T (Bfull (Sum.inl j)) = 0 := by
          rw [hB_inl j]
          exact (kernelBasis j).2
        rw [h0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        rcases p with i | i <;> simp
      · rw [hB_inr j, hTU j]
        simp_rw [← hB_inr]
        rw [map_sum]
        simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
        rcases p with i | i <;> simp
    have hT_cp : T.charpoly = L.charpoly := by
      let b0 := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      have hT_eq : T = Matrix.toLin b0 b0 L := by
        simp [T, b0, Matrix.toEuclideanLin_eq_toLin_orthonormal]
      rw [← LinearMap.charpoly_toMatrix T b0, hT_eq, LinearMap.toMatrix_toLin]
    rw [← hT_cp, ← LinearMap.charpoly_toMatrix T Bfull, hM,
      Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero, Fintype.card_fin]
