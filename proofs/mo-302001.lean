import OMAStatements.S_mo_302001

namespace Mo302001Proof

open OMA.S_mo_302001
open Matrix Polynomial

private lemma rho_le_one_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    rho A ≤ 1 ↔ ∀ μ : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → ‖μ‖ ≤ 1 := by
  have hchar : (A.map (algebraMap ℝ ℂ)).charpoly = A.charpoly.map (algebraMap ℝ ℂ) :=
    Matrix.charpoly_map A (algebraMap ℝ ℂ)
  simp only [rho, spectralRadius, iSup₂_le_iff]
  constructor
  · intro h μ hμ
    have hmem : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (by rw [hchar]; exact hμ)
    exact_mod_cast h μ hmem
  · intro h μ hmem
    have hμ : (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ := by
      rw [← hchar]
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hmem
    exact_mod_cast h μ hμ

private lemma rho_lt_one_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    rho A < 1 ↔ ∀ μ : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → ‖μ‖ < 1 := by
  have hchar : (A.map (algebraMap ℝ ℂ)).charpoly = A.charpoly.map (algebraMap ℝ ℂ) :=
    Matrix.charpoly_map A (algebraMap ℝ ℂ)
  let p : Polynomial ℂ := A.charpoly.map (algebraMap ℝ ℂ)
  have hp_ne : p ≠ 0 := (A.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  constructor
  · intro h μ hμ
    have hmem : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (by rw [hchar]; exact hμ)
    have hlt : (‖μ‖₊ : ENNReal) < 1 := lt_of_le_of_lt (le_iSup₂ (α := ENNReal) μ hmem) h
    exact_mod_cast hlt
  · intro h
    let s : Finset ℂ := p.roots.toFinset
    have hsup_lt : s.sup (fun μ => (‖μ‖₊ : ENNReal)) < 1 := by
      rw [Finset.sup_lt_iff zero_lt_one]
      intro μ hμ
      have hroot : p.IsRoot μ := (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp hμ)
      exact_mod_cast h μ hroot
    refine lt_of_le_of_lt (iSup₂_le fun μ hmem => ?_) hsup_lt
    have hroot : p.IsRoot μ := by
      change (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ
      rw [← hchar]
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hmem
    have hmem_s : μ ∈ s := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr hroot)
    exact Finset.le_sup (f := fun μ => (‖μ‖₊ : ENNReal)) hmem_s

private lemma isClosed_rho_le_one (n m : ℕ)
    (M : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) :
    IsClosed {X : Matrix (Fin m) (Fin n) ℝ | rho (M - N * X) ≤ 1} := by
  let _ : SequentialSpace (Matrix (Fin m) (Fin n) ℝ) :=
    inferInstanceAs (SequentialSpace (Fin m → Fin n → ℝ))
  refine IsSeqClosed.isClosed fun u X hu hlim => ?_
  change rho (M - N * X) ≤ 1
  rw [rho_le_one_iff]
  intro μ hμ
  let p := fun k : ℕ => ((M - N * u k).charpoly).map (algebraMap ℝ ℂ)
  have hp_deg : ∀ k, (p k).roots.card = n := fun k => by
    have hmon : (p k).Monic := (M - N * u k).charpoly_monic.map (algebraMap ℝ ℂ)
    have hsplit : (p k).Splits := IsAlgClosed.splits (p k)
    rw [← hsplit.natDegree_eq_card_roots]
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ))]
    exact (Matrix.charpoly_natDegree_eq_dim (M - N * u k)).trans (Fintype.card_fin n)
  let r : ℕ → Fin n → Metric.closedBall (0 : ℂ) 1 := fun k i =>
    ⟨(p k).roots.toList.get (Fin.cast (by simp [hp_deg k]) i), by
      have hmem : (p k).roots.toList.get (Fin.cast (by simp [hp_deg k]) i) ∈ (p k).roots :=
        Multiset.mem_toList.mp (List.get_mem _ _)
      have hne : p k ≠ 0 := ((M - N * u k).charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
      have hroot : (p k).IsRoot _ := (Polynomial.mem_roots hne).mp hmem
      simpa [Metric.mem_closedBall, dist_zero_right] using (rho_le_one_iff _).mp (hu k) _ hroot⟩
  have : CompactSpace (Fin n → Metric.closedBall (0 : ℂ) 1) := Pi.compactSpace
  obtain ⟨r₀, _, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (fun k => Set.mem_univ (r k))
  have hprod : ∀ k, p k = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r k i : ℂ)) := fun k => by
    have hmon : (p k).Monic := (M - N * u k).charpoly_monic.map (algebraMap ℝ ℂ)
    have hsplit : (p k).Splits := IsAlgClosed.splits (p k)
    rw [hsplit.eq_prod_roots_of_monic hmon]
    have hlist : (p k).roots = ↑((p k).roots.toList) := (Multiset.coe_toList _).symm
    conv_lhs => rw [hlist]; simp only [Multiset.map_coe, Multiset.prod_coe]
    have hlist_prod : ∀ (m : ℕ) (l : List ℂ) (hlen : l.length = m) (g : ℂ → Polynomial ℂ),
        (l.map g).prod = ∏ i : Fin m, g (l.get (Fin.cast hlen.symm i)) := by
      intro m
      induction m with
      | zero =>
        intro l hlen g
        cases l with
        | nil => simp
        | cons _ _ => simp at hlen
      | succ m ih =>
        intro l hlen g
        cases l with
        | nil => simp at hlen
        | cons a l' =>
          simp only [List.map_cons, List.prod_cons, Fin.prod_univ_succ]
          congr 1
          have hlen' : l'.length = m := by simpa using hlen
          rw [ih l' hlen' g]
          rfl
    rw [hlist_prod n (p k).roots.toList (by simp [hp_deg k])]
  have heval_lim : Filter.Tendsto (fun k => (p (φ k)).eval μ) Filter.atTop
      (nhds (∏ i : Fin n, (μ - (r₀ i : ℂ)))) := by
    have heq : (fun k => (p (φ k)).eval μ) = fun k => ∏ i : Fin n, (μ - (r (φ k) i : ℂ)) := by
      ext k
      rw [hprod (φ k), Polynomial.eval_prod]
      simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [heq]
    refine tendsto_finsetProd Finset.univ fun i _ => ?_
    exact tendsto_const_nhds.sub
      (continuous_subtype_val.continuousAt.tendsto.comp ((continuous_apply i).continuousAt.tendsto.comp hφ_lim))
  have hcont_eval : Continuous (fun Y : Matrix (Fin m) (Fin n) ℝ =>
      Matrix.det (Matrix.diagonal (fun _ => μ) - (M - N * Y).map (algebraMap ℝ ℂ))) := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.map_apply, Matrix.mul_apply]
    fun_prop
  have heval_lim2 : Filter.Tendsto (fun k => (p (φ k)).eval μ) Filter.atTop
      (nhds (((M - N * X).charpoly.map (algebraMap ℝ ℂ)).eval μ)) := by
    have heq : (fun k => (p (φ k)).eval μ) = fun k =>
        Matrix.det (Matrix.diagonal (fun _ => μ) - (M - N * u (φ k)).map (algebraMap ℝ ℂ)) := by
      ext k
      dsimp only [p]
      rw [← Matrix.charpoly_map, Matrix.eval_charpoly]
      rfl
    rw [heq]
    have hlim_sub := hlim.comp hφ_mono.tendsto_atTop
    have ht := hcont_eval.continuousAt.tendsto.comp hlim_sub
    have hlim_eq : ((M - N * X).charpoly.map (algebraMap ℝ ℂ)).eval μ =
        Matrix.det (Matrix.diagonal (fun _ => μ) - (M - N * X).map (algebraMap ℝ ℂ)) := by
      rw [← Matrix.charpoly_map, Matrix.eval_charpoly]
      rfl
    rwa [hlim_eq]
  have hzero : ∏ i : Fin n, (μ - (r₀ i : ℂ)) = 0 := by
    have huniq := tendsto_nhds_unique heval_lim heval_lim2
    rw [hμ.eq_zero] at huniq
    exact huniq
  rw [Finset.prod_eq_zero_iff] at hzero
  obtain ⟨i, _, hi⟩ := hzero
  rw [sub_eq_zero] at hi
  rw [hi]
  have hmem : (r₀ i : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := (r₀ i).2
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem

private lemma charpoly_restrict_mul_comp
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (L : Module.End ℝ E) (W W' : Submodule ℝ E) (hcompl : IsCompl W W')
    (hW : ∀ w ∈ W, L w ∈ W) :
    L.charpoly =
      (L.restrict hW).charpoly *
        (((LinearMap.snd ℝ W W').comp (Submodule.prodEquivOfIsCompl W W' hcompl).symm.toLinearMap).comp
          (L.comp W'.subtype)).charpoly := by
  let b₁ := Module.finBasis ℝ W
  let b₂ := Module.finBasis ℝ W'
  let e : (W × W') ≃ₗ[ℝ] E := Submodule.prodEquivOfIsCompl W W' hcompl
  let b : Module.Basis (Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ W')) ℝ E :=
    (b₁.prod b₂).map e
  have hmat := LinearMap.charpoly_toMatrix L b
  have he_left : ∀ w : W, e.symm (w : E) = (w, 0) := fun w =>
    e.symm_apply_eq.mpr (by simp [e])
  have hzero : ∀ i j, LinearMap.toMatrix b b L (Sum.inr i) (Sum.inl j) = 0 := by
    intro i j
    have hLbj : L (b (Sum.inl j)) = (((L.restrict hW (b₁ j) : W)) : E) := by
      simp [b, e]
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.map_repr, Module.Basis.prod_repr_inr]
    change (b₂.repr (e.symm (L (b (Sum.inl j)))).2) i = 0
    rw [hLbj, he_left]
    simp
  have h11 : (LinearMap.toMatrix b b L).toBlocks₁₁ = LinearMap.toMatrix b₁ b₁ (L.restrict hW) := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, LinearMap.toMatrix_apply, b,
      Module.Basis.map_repr, Module.Basis.prod_repr_inl]
    have hLbj : L (e ((b₁.prod b₂) (Sum.inl j))) = (((L.restrict hW (b₁ j) : W)) : E) := by
      simp [e]
    change (b₁.repr (e.symm (L (e ((b₁.prod b₂) (Sum.inl j))))).1) i = _
    rw [hLbj, he_left]
  have h22 : (LinearMap.toMatrix b b L).toBlocks₂₂ =
      LinearMap.toMatrix b₂ b₂
        (((LinearMap.snd ℝ W W').comp e.symm.toLinearMap).comp (L.comp W'.subtype)) := by
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, LinearMap.toMatrix_apply, b,
      Module.Basis.map_repr, Module.Basis.prod_repr_inr, LinearMap.comp_apply, Submodule.coe_subtype]
    change (b₂.repr (e.symm (L (e ((b₁.prod b₂) (Sum.inr j))))).2) i = _
    simp [e]
  have hfrom : LinearMap.toMatrix b b L =
      Matrix.fromBlocks (LinearMap.toMatrix b b L).toBlocks₁₁
        (LinearMap.toMatrix b b L).toBlocks₁₂ 0 (LinearMap.toMatrix b b L).toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (LinearMap.toMatrix b b L)]
    congr 1
    ext i j
    exact hzero i j
  rw [← hmat, hfrom, Matrix.charpoly_fromBlocks_zero₂₁, h11, h22,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]

private lemma charpoly_companion_matrix {d : ℕ} (hd : 0 < d) (c : Fin d → ℝ) :
    (Matrix.of (fun i j : Fin d =>
      (if (i : ℕ) + 1 = (j : ℕ) then (1 : ℝ) else 0) -
      (if (i : ℕ) + 1 = d then c j else 0))).charpoly =
      Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) := by
  cases d with
  | zero => omega
  | succ d' =>
    let A : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ := Matrix.of fun i j =>
      (if (i : ℕ) + 1 = (j : ℕ) then (1 : ℝ) else 0) -
      (if (i : ℕ) + 1 = d' + 1 then c j else 0)
    let U : Matrix (Fin (d' + 1)) (Fin (d' + 1)) (Polynomial ℝ) := Matrix.of fun i j =>
      if (j : ℕ) = 0 then Polynomial.X ^ (i : ℕ) else if i = j then 1 else 0
    have hU_tri : Uᵀ.BlockTriangular id := by
      intro i j hij
      change U j i = 0
      simp only [U, Matrix.of_apply]
      have hij' : j < i := hij
      have hi0 : (i : ℕ) ≠ 0 := by omega
      have hji : j ≠ i := ne_of_lt hij'
      simp [hi0, hji]
    have hU_det : U.det = 1 := by
      rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular hU_tri]
      refine Finset.prod_eq_one fun i _ => ?_
      change U i i = 1
      dsimp only [U]
      rw [Matrix.of_apply]
      by_cases hi : (i : ℕ) = 0
      · simp [hi]
      · simp [hi]
    let M : Matrix (Fin (d' + 1)) (Fin (d' + 1)) (Polynomial ℝ) := A.charmatrix
    have hM_mul_det : (M * U).det = M.det := by
      rw [Matrix.det_mul, hU_det, mul_one]
    have hcol0 : ∀ i : Fin (d' + 1), (M * U) i 0 =
        if (i : ℕ) = d' then
          Polynomial.X ^ (d' + 1) + ∑ j : Fin (d' + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
        else 0 := by
      intro i
      rw [Matrix.mul_apply]
      simp only [M, Matrix.charmatrix_apply, Matrix.diagonal_apply, U, Matrix.of_apply,
        Fin.val_zero, ↓reduceIte, A]
      by_cases hi : (i : ℕ) = d'
      · simp only [hi, ↓reduceIte]
        have hi_eq : i = ⟨d', Nat.lt_succ_self d'⟩ := Fin.ext hi
        rw [hi_eq]
        have h1 : ∀ x : Fin (d' + 1), d' + 1 ≠ (x : ℕ) := fun x => by omega
        simp only [h1, ↓reduceIte, zero_sub, map_neg, sub_neg_eq_add, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single ⟨d', Nat.lt_succ_self d'⟩]
        · simp [pow_succ']
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi, ↓reduceIte]
        have hlt : (i : ℕ) < d' := by omega
        have hne_d : (i : ℕ) + 1 ≠ d' + 1 := by omega
        have h1 : ∀ x : Fin (d' + 1),
            ((if i = x then Polynomial.X else 0) -
              Polynomial.C ((if (i : ℕ) + 1 = (x : ℕ) then (1 : ℝ) else 0) -
                (if (i : ℕ) + 1 = d' + 1 then c x else 0))) * Polynomial.X ^ (x : ℕ) =
            (if x = i then Polynomial.X ^ ((i : ℕ) + 1) else 0) -
              (if (x : ℕ) = (i : ℕ) + 1 then Polynomial.X ^ ((i : ℕ) + 1) else 0) := by
          intro x
          by_cases hx1 : x = i
          · rw [hx1]
            have hne_self : (i : ℕ) + 1 ≠ (i : ℕ) := by omega
            simp [hi, hne_self]
            ring
          · by_cases hx2 : (x : ℕ) = (i : ℕ) + 1
            · have hxi : i ≠ x := fun h => hx1 h.symm
              simp [hx1, hxi, hx2, hi]
            · have hxi : i ≠ x := fun h => hx1 h.symm
              have hne2 : (i : ℕ) + 1 ≠ (x : ℕ) := fun h => hx2 h.symm
              simp [hx1, hxi, hx2, hne2, hi]
        simp_rw [h1, Finset.sum_sub_distrib]
        rw [Finset.sum_ite_eq' Finset.univ i (fun _ => Polynomial.X ^ ((i : ℕ) + 1))]
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, by omega⟩]
        · simp
        · intro x _ hx
          have hne2 : (x : ℕ) ≠ (i : ℕ) + 1 := fun h => hx (Fin.ext h)
          simp [hne2]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hcol_succ : ∀ i : Fin (d' + 1), ∀ j : Fin d', (M * U) i j.succ = M i j.succ := by
      intro i j
      rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
      · simp [U]
      · intro x _ hx
        simp [U, hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    change M.det = _
    rw [← hM_mul_det, Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (Fin.last d')]
    · rw [hcol0 (Fin.last d')]
      simp only [Fin.val_last, ↓reduceIte]
      let S : Matrix (Fin d') (Fin d') (Polynomial ℝ) :=
        ((M * U).submatrix (Fin.last d').succAbove Fin.succ)
      have hS_tri : Sᵀ.BlockTriangular id := by
        intro a b hab
        change S b a = 0
        simp only [S, Matrix.submatrix_apply, hcol_succ]
        have hba : (b : ℕ) < (a : ℕ) := hab
        have hsucc_above : (Fin.last d').succAbove b = b.castSucc :=
          Fin.succAbove_of_castSucc_lt (Fin.last d') b (Fin.castSucc_lt_last b)
        rw [hsucc_above]
        simp only [M, Matrix.charmatrix_apply, Matrix.diagonal_apply, A, Matrix.of_apply,
          Fin.coe_castSucc, Fin.val_succ]
        have hne2 : (b : ℕ) + 1 ≠ (a : ℕ) + 1 := by omega
        have hne3 : (b : ℕ) ≠ d' := by omega
        have hba_ne : (b : ℕ) ≠ (a : ℕ) := by omega
        have hb_eq : (b.castSucc : Fin (d' + 1)) ≠ a.succ := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv; omega
        simp [hb_eq, hb_eq.symm, hne2, hne3, hba_ne]
      have hS_det : S.det = (-1 : Polynomial ℝ) ^ d' := by
        rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular hS_tri]
        have hdiag : ∀ a : Fin d', Sᵀ a a = -1 := by
          intro a
          change S a a = -1
          simp only [S, Matrix.submatrix_apply, hcol_succ]
          have hsucc_above : (Fin.last d').succAbove a = a.castSucc :=
            Fin.succAbove_of_castSucc_lt (Fin.last d') a (Fin.castSucc_lt_last a)
          rw [hsucc_above]
          simp only [M, Matrix.charmatrix_apply, Matrix.diagonal_apply, A, Matrix.of_apply,
            Fin.coe_castSucc, Fin.val_succ]
          have hne1 : a.castSucc ≠ a.succ := by intro h; have := congrArg Fin.val h; simp at this
          have hne3 : (a : ℕ) ≠ d' := by omega
          simp [hne1, hne1.symm, hne3]
        rw [Finset.prod_congr rfl (fun a _ => hdiag a), Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      change (-1 : Polynomial ℝ) ^ d' * (Polynomial.X ^ (d' + 1) +
        ∑ j : Fin (d' + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) * S.det = _
      rw [hS_det]
      calc
        (-1 : Polynomial ℝ) ^ d' * (Polynomial.X ^ (d' + 1) +
          ∑ j : Fin (d' + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) * (-1 : Polynomial ℝ) ^ d'
            = ((-1 : Polynomial ℝ) ^ d' * (-1 : Polynomial ℝ) ^ d') *
              (Polynomial.X ^ (d' + 1) +
                ∑ j : Fin (d' + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) := by ring
        _ = Polynomial.X ^ (d' + 1) +
              ∑ j : Fin (d' + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · intro i _ hi
      rw [hcol0 i]
      have hiv : (i : ℕ) ≠ d' := by
        intro h
        exact hi (Fin.ext (by simpa using h))
      simp [hiv]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma companion_perturb
    {C₁ : Type} [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [FiniteDimensional ℝ C₁]
    (T₁ : Module.End ℝ C₁) (b : C₁) (hb : b ≠ 0)
    (hspan : Submodule.span ℝ (Set.range (fun k : ℕ => (T₁ ^ k) b)) = ⊤)
    (hroots : ∀ μ : ℂ, (T₁.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → ‖μ‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₁ : C₁ →ₗ[ℝ] ℝ, (∀ w : C₁, ‖k₁ w‖ ≤ δ * ‖w‖) ∧
      ∀ μ : ℂ, (((T₁ - (LinearMap.toSpanSingleton ℝ C₁ b).comp k₁).charpoly).map (algebraMap ℝ ℂ)).IsRoot μ →
        ‖μ‖ < 1 := by
  let d₁ := Module.finrank ℝ C₁
  have hd₁ : 0 < d₁ := by
    haveI : Nontrivial C₁ := ⟨⟨b, 0, hb⟩⟩
    exact Module.finrank_pos
  have hp_deg' : T₁.charpoly.natDegree = d₁ := LinearMap.charpoly_natDegree T₁
  have hp_mon' : T₁.charpoly.Monic := LinearMap.charpoly_monic T₁
  have hT₁_aeval : Polynomial.aeval T₁ T₁.charpoly = 0 := LinearMap.aeval_self_charpoly T₁
  generalize T₁.charpoly = p at hp_deg' hp_mon' hT₁_aeval hroots ⊢
  rename' hp_deg' => hp_deg, hp_mon' => hp_mon
  let q : Fin d₁ → Polynomial ℝ := fun j =>
    ∑ i ∈ Finset.range (d₁ - (j : ℕ)), Polynomial.C (p.coeff ((j : ℕ) + 1 + i)) * Polynomial.X ^ i
  let f : Fin d₁ → C₁ := fun j => Polynomial.aeval T₁ (q j) b
  have hlast_q : q ⟨d₁ - 1, Nat.sub_lt hd₁ zero_lt_one⟩ = 1 := by
    have h1 : d₁ - (d₁ - 1) = 1 := by omega
    simp only [q, h1, Finset.range_one, Finset.sum_singleton, add_zero]
    have hidx : d₁ - 1 + 1 = d₁ := by omega
    rw [hidx, ← hp_deg, p.coeff_natDegree, hp_mon.leadingCoeff]
    simp
  have hf_last : f ⟨d₁ - 1, Nat.sub_lt hd₁ zero_lt_one⟩ = b := by
    simp [f, hlast_q]
  have hstep_q : ∀ j : Fin d₁, (hj : 0 < (j : ℕ)) →
      Polynomial.X * q j + Polynomial.C (p.coeff (j : ℕ)) = q ⟨(j : ℕ) - 1, by omega⟩ := by
    intro j hj
    have hlen : d₁ - ((j : ℕ) - 1) = (d₁ - (j : ℕ)) + 1 := by omega
    dsimp only [q]
    rw [hlen, Finset.sum_range_succ', Finset.mul_sum]
    refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
    · have hidx : (j : ℕ) - 1 + 1 + (i + 1) = (j : ℕ) + 1 + i := by omega
      rw [hidx, pow_succ']
      ring
    · simp only [Nat.sub_add_cancel hj, add_zero, pow_zero, mul_one]
  have hzero_q : Polynomial.X * q ⟨0, hd₁⟩ + Polynomial.C (p.coeff 0) = p := by
    dsimp only [q]
    simp only [Fin.val_zero, tsub_zero, zero_add, Finset.mul_sum]
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, hp_deg, Finset.sum_range_succ']
    refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (by simp)
    rw [add_comm 1 i, pow_succ']
    ring
  have hTf_step : ∀ j : Fin d₁, (hj : 0 < (j : ℕ)) →
      T₁ (f j) = f ⟨(j : ℕ) - 1, by omega⟩ - p.coeff (j : ℕ) • b := by
    intro j hj
    have h1 := congrArg (fun g => Polynomial.aeval T₁ g b) (hstep_q j hj)
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Module.End.mul_apply,
      Algebra.smul_def, Module.algebraMap_end_apply] at h1
    change T₁ (f j) + p.coeff (j : ℕ) • b = f ⟨(j : ℕ) - 1, by omega⟩ at h1
    exact eq_sub_of_add_eq h1
  have hTf_zero : T₁ (f ⟨0, hd₁⟩) = - p.coeff 0 • b := by
    have h1 := congrArg (fun g => Polynomial.aeval T₁ g b) hzero_q
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Module.End.mul_apply,
      Algebra.smul_def, Module.algebraMap_end_apply] at h1
    rw [hT₁_aeval] at h1
    change T₁ (f ⟨0, hd₁⟩) + p.coeff 0 • b = 0 at h1
    exact (eq_neg_of_add_eq_zero_left h1).trans (neg_smul _ _).symm
  have hspan_f : Submodule.span ℝ (Set.range f) = ⊤ := by
    have hinv : ∀ k : ℕ, (T₁ ^ k) b ∈ Submodule.span ℝ (Set.range f) := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, Module.End.one_apply, ← hf_last]
        exact Submodule.subset_span ⟨⟨d₁ - 1, Nat.sub_lt hd₁ zero_lt_one⟩, rfl⟩
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply]
        have hsub : ∀ x ∈ Submodule.span ℝ (Set.range f), T₁ x ∈ Submodule.span ℝ (Set.range f) := by
          intro x hx
          refine Submodule.span_induction (p := fun y _ => T₁ y ∈ Submodule.span ℝ (Set.range f))
            (fun y hy => ?_) (by simp) (fun y z _ _ hy hz => by rw [map_add]; exact add_mem hy hz)
            (fun a y _ hy => by rw [map_smul]; exact Submodule.smul_mem _ a hy) hx
          obtain ⟨j, rfl⟩ := hy
          by_cases hj : (j : ℕ) = 0
          · have hj' : j = ⟨0, hd₁⟩ := Fin.ext hj
            rw [hj', hTf_zero, ← hf_last]
            exact Submodule.smul_mem _ _
              (Submodule.subset_span ⟨⟨d₁ - 1, Nat.sub_lt hd₁ zero_lt_one⟩, rfl⟩)
          · have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj
            rw [hTf_step j hjpos, ← hf_last]
            exact Submodule.sub_mem _
              (Submodule.subset_span ⟨⟨(j : ℕ) - 1, by omega⟩, rfl⟩)
              (Submodule.smul_mem _ _
                (Submodule.subset_span ⟨⟨d₁ - 1, Nat.sub_lt hd₁ zero_lt_one⟩, rfl⟩))
        exact hsub _ ih
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hinv k
  let bf : Module.Basis (Fin d₁) ℝ C₁ :=
    basisOfTopLeSpanOfCardEqFinrank f (le_of_eq hspan_f.symm) (Fintype.card_fin d₁)
  have hbf_eq : ∀ j, bf j = f j := fun j => by simp [bf, coe_basisOfTopLeSpanOfCardEqFinrank]
  let coord_clm : Fin d₁ → (C₁ →L[ℝ] ℝ) := fun j =>
    ⟨bf.coord j, LinearMap.continuous_of_finiteDimensional _⟩
  let C_coord : ℝ := ∑ j : Fin d₁, ‖coord_clm j‖
  let B_coeff : ℝ := 1 + ∑ j : Fin d₁, |p.coeff (j : ℕ)|
  have hC_pos : 0 ≤ C_coord := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hB_pos : 0 < B_coeff := by
    have : 0 ≤ ∑ j : Fin d₁, |p.coeff (j : ℕ)| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  let eps_r : ℝ := δ / (2 * (d₁ : ℝ) * B_coeff * (C_coord + 1))
  have heps_pos : 0 < eps_r := by positivity
  let r : ℝ := max (1 / 2) (1 - eps_r)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_lt1 : r < 1 := max_lt (by norm_num) (by linarith)
  have hr_sub : 1 - r ≤ eps_r := by
    have := le_max_right (1 / 2 : ℝ) (1 - eps_r)
    linarith
  let c' : Fin d₁ → ℝ := fun j => r ^ (d₁ - (j : ℕ)) * p.coeff (j : ℕ)
  let k₁ : C₁ →ₗ[ℝ] ℝ := bf.constr ℝ (fun j => c' j - p.coeff (j : ℕ))
  refine ⟨k₁, ?_, ?_⟩
  · intro w
    have hk_eq : k₁ w = ∑ j : Fin d₁, (c' j - p.coeff (j : ℕ)) * bf.coord j w := by
      have hw : w = ∑ j : Fin d₁, bf.coord j w • bf j := (bf.sum_repr w).symm
      conv_lhs => rw [hw, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [k₁]
      rw [map_smul, smul_eq_mul, Module.Basis.constr_basis, mul_comm]
    rw [hk_eq]
    refine (norm_sum_le _ _).trans ?_
    have hpow_le : ∀ j : Fin d₁, |c' j - p.coeff (j : ℕ)| ≤ (d₁ : ℝ) * (1 - r) * B_coeff := by
      intro j
      have hpow : |r ^ (d₁ - (j : ℕ)) - 1| ≤ (d₁ - (j : ℕ) : ℕ) * (1 - r) := by
        have h1 : 1 - r ^ (d₁ - (j : ℕ)) ≤ (d₁ - (j : ℕ) : ℕ) * (1 - r) := by
          clear * - hr_pos hr_lt1
          induction (d₁ - (j : ℕ)) with
          | zero => simp
          | succ m ih =>
            have hm : r ^ m ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
            have hrm : r ^ m * (1 - r) ≤ 1 * (1 - r) :=
              mul_le_mul_of_nonneg_right hm (by linarith)
            push_cast
            calc
              1 - r ^ (m + 1) = (1 - r ^ m) + r ^ m * (1 - r) := by ring
              _ ≤ (m : ℝ) * (1 - r) + 1 * (1 - r) := add_le_add ih hrm
              _ = ((m : ℝ) + 1) * (1 - r) := by ring
        have hle1 : r ^ (d₁ - (j : ℕ)) ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
        rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
        exact h1
      have hsub_le : (d₁ - (j : ℕ) : ℕ) * (1 - r) ≤ (d₁ : ℝ) * (1 - r) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d₁ (j : ℕ)) (by linarith)
      have heq_sub : c' j - p.coeff (j : ℕ) = (r ^ (d₁ - (j : ℕ)) - 1) * p.coeff (j : ℕ) := by
        dsimp [c']; ring
      rw [heq_sub, abs_mul]
      have hleB : |p.coeff (j : ℕ)| ≤ B_coeff := by
        have hsumB : |p.coeff (j : ℕ)| ≤ ∑ i : Fin d₁, |p.coeff (i : ℕ)| :=
          Finset.single_le_sum (f := fun i : Fin d₁ => |p.coeff (i : ℕ)|)
            (fun i _ => abs_nonneg _) (Finset.mem_univ j)
        dsimp only [B_coeff]
        linarith
      exact (mul_le_mul (hpow.trans hsub_le) hleB (abs_nonneg _) (by positivity))
    have hterm : ∀ j : Fin d₁, ‖(c' j - p.coeff (j : ℕ)) * bf.coord j w‖ ≤
        ((d₁ : ℝ) * (1 - r) * B_coeff) * (‖coord_clm j‖ * ‖w‖) := by
      intro j
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (hpow_le j) ((coord_clm j).le_opNorm w) (norm_nonneg _) (by positivity)
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    have hsum_eq : ∑ j : Fin d₁, ((d₁ : ℝ) * (1 - r) * B_coeff) * (‖coord_clm j‖ * ‖w‖) =
        ((d₁ : ℝ) * (1 - r) * B_coeff * C_coord) * ‖w‖ := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [C_coord]
      ring
    rw [hsum_eq]
    have hbound1 : (d₁ : ℝ) * (1 - r) * B_coeff * C_coord ≤ δ := by
      have h1 : (d₁ : ℝ) * (1 - r) * B_coeff ≤ (d₁ : ℝ) * eps_r * B_coeff := by
        nlinarith [show (0 : ℝ) ≤ (d₁ : ℝ) * B_coeff by positivity]
      have h2 : (d₁ : ℝ) * eps_r * B_coeff * C_coord ≤ (d₁ : ℝ) * eps_r * B_coeff * (C_coord + 1) := by
        nlinarith [show (0 : ℝ) ≤ (d₁ : ℝ) * eps_r * B_coeff by positivity]
      have h3 : (d₁ : ℝ) * eps_r * B_coeff * (C_coord + 1) = δ / 2 := by
        dsimp only [eps_r]
        have hd_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
        have hB_ne : B_coeff ≠ 0 := hB_pos.ne'
        have hC_ne : C_coord + 1 ≠ 0 := by linarith
        field_simp [hd_ne, hB_ne, hC_ne]
      nlinarith [hδ, hC_pos]
    exact mul_le_mul_of_nonneg_right hbound1 (norm_nonneg w)
  · intro μ hμ
    let L := T₁ - (LinearMap.toSpanSingleton ℝ C₁ b).comp k₁
    have hmat : LinearMap.toMatrix bf bf L = Matrix.of (fun i j : Fin d₁ =>
        (if (i : ℕ) + 1 = (j : ℕ) then (1 : ℝ) else 0) -
        (if (i : ℕ) + 1 = d₁ then c' j else 0)) := by
      ext i j
      rw [LinearMap.toMatrix_apply, hbf_eq j]
      have hLj : L (f j) = (if hj : 0 < (j : ℕ) then f ⟨(j : ℕ) - 1, by omega⟩ else 0) - c' j • b := by
        dsimp only [L]
        rw [← hbf_eq j]
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
          smul_eq_mul, k₁, Module.Basis.constr_basis]
        rw [hbf_eq j]
        by_cases hj : (j : ℕ) = 0
        · have hj' : j = ⟨0, hd₁⟩ := Fin.ext hj
          rw [hj', hTf_zero]
          simp [hj]
          module
        · have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj
          rw [hTf_step j hjpos]
          simp [hjpos]
          module
      rw [hLj, ← hf_last, map_sub, map_smul, ← hbf_eq ⟨d₁ - 1, Nat.sub_lt hd₁ zero_lt_one⟩,
        Module.Basis.repr_self]
      by_cases hj : 0 < (j : ℕ)
      · simp only [hj, ↓reduceDIte, ← hbf_eq ⟨(j : ℕ) - 1, by omega⟩, Module.Basis.repr_self,
          Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Matrix.of_apply]
        congr 1
        · by_cases hi : (i : ℕ) + 1 = (j : ℕ)
          · have heq : (⟨(j : ℕ) - 1, by omega⟩ : Fin d₁) = i := Fin.ext (by simp; omega)
            simp [heq, hi]
          · have hne : (⟨(j : ℕ) - 1, by omega⟩ : Fin d₁) ≠ i := by
              intro h; exact hi (by have := congrArg Fin.val h; simp at this; omega)
            simp [hne, hi]
        · by_cases hi : (i : ℕ) + 1 = d₁
          · have heq : (⟨d₁ - 1, Nat.sub_lt hd₁ zero_lt_one⟩ : Fin d₁) = i := Fin.ext (by simp; omega)
            simp [heq, hi]
          · have hne : (⟨d₁ - 1, Nat.sub_lt hd₁ zero_lt_one⟩ : Fin d₁) ≠ i := by
              intro h; exact hi (by have := congrArg Fin.val h; simp at this; omega)
            simp [hne, hi]
      · have hj0 : (j : ℕ) = 0 := by omega
        simp only [hj, ↓reduceDIte, map_zero, zero_sub, Finsupp.coe_neg, Finsupp.coe_smul,
          Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, Matrix.of_apply, hj0]
        have hne0 : (i : ℕ) + 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte, zero_sub]
        by_cases hi : (i : ℕ) + 1 = d₁
        · have heq : (⟨d₁ - 1, Nat.sub_lt hd₁ zero_lt_one⟩ : Fin d₁) = i := Fin.ext (by simp; omega)
          simp [heq, hi]
        · have hne : (⟨d₁ - 1, Nat.sub_lt hd₁ zero_lt_one⟩ : Fin d₁) ≠ i := by
            intro h; exact hi (by have := congrArg Fin.val h; simp at this; omega)
          simp [hne, hi]
    have hL_char : L.charpoly =
        Polynomial.X ^ d₁ + ∑ j : Fin d₁, Polynomial.C (c' j) * Polynomial.X ^ (j : ℕ) := by
      rw [← LinearMap.charpoly_toMatrix L bf, hmat, charpoly_companion_matrix hd₁ c']
    rw [hL_char] at hμ
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hscale : (p.map (algebraMap ℝ ℂ)).IsRoot (μ / (r : ℂ)) := by
      rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      have hμ_eval := hμ.eq_zero
      rw [Polynomial.eval_map_algebraMap] at hμ_eval
      have hp_eval : Polynomial.aeval (μ / (r : ℂ)) p =
          (r : ℂ)⁻¹ ^ d₁ * Polynomial.aeval μ
            (Polynomial.X ^ d₁ + ∑ j : Fin d₁, Polynomial.C (c' j) * Polynomial.X ^ (j : ℕ)) := by
        have hp_lead : p.coeff d₁ = 1 := by
          rw [← hp_deg, p.coeff_natDegree, hp_mon.leadingCoeff]
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, hp_deg, Finset.sum_range_succ]
        simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        rw [hp_lead, map_one, one_mul]
        rw [← Fin.sum_univ_eq_sum_range]
        have hlead : (μ / (r : ℂ)) ^ d₁ = (r : ℂ)⁻¹ ^ d₁ * μ ^ d₁ := by
          rw [div_eq_mul_inv, mul_pow, mul_comm]
        rw [hlead, mul_add, Finset.mul_sum, add_comm ((r : ℂ)⁻¹ ^ d₁ * μ ^ d₁)]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [c']
        rw [map_mul, map_pow, div_pow]
        have hrcoe : algebraMap ℝ ℂ r = (r : ℂ) := by simp
        have hpow_r : algebraMap ℝ ℂ (p.coeff (j : ℕ)) * (μ ^ (j : ℕ) / (r : ℂ) ^ (j : ℕ)) =
            (r : ℂ)⁻¹ ^ d₁ * ((algebraMap ℝ ℂ r ^ (d₁ - (j : ℕ)) *
              algebraMap ℝ ℂ (p.coeff (j : ℕ))) * μ ^ (j : ℕ)) := by
          have hsub : (r : ℂ)⁻¹ ^ d₁ = (r : ℂ)⁻¹ ^ (d₁ - (j : ℕ)) * (r : ℂ)⁻¹ ^ (j : ℕ) := by
            rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
          rw [hsub, hrcoe, inv_pow, inv_pow]
          field_simp [hrC]
        exact hpow_r
      rw [hp_eval, hμ_eval, mul_zero]
    have hnorm_div : ‖μ / (r : ℂ)‖ ≤ 1 := hroots (μ / (r : ℂ)) hscale
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_le_one hr_pos] at hnorm_div
    exact lt_of_le_of_lt hnorm_div hr_lt1

private lemma inductive_perturb (m : ℕ) : ∀ (d : ℕ) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : Module.End ℝ E) (B : (Fin m → ℝ) →ₗ[ℝ] E),
    Module.finrank ℝ E ≤ d →
    (⨆ k : ℕ, LinearMap.range ((T ^ k).comp B) = ⊤) →
    (∀ μ : ℂ, (T.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → ‖μ‖ ≤ 1) →
    ∀ {ε : ℝ}, 0 < ε → ∃ K : E →ₗ[ℝ] (Fin m → ℝ),
      (∀ x : E, ‖K x‖ ≤ ε * ‖x‖) ∧
      ∀ μ : ℂ, (((T - B.comp K).charpoly).map (algebraMap ℝ ℂ)).IsRoot μ → ‖μ‖ < 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro E _ _ _ T B hdim hreach hroots ε hε
    by_cases hE0 : Module.finrank ℝ E = 0
    · refine ⟨0, fun x => by simp; positivity, fun μ hμ => ?_⟩
      have hdeg : (T - B.comp (0 : E →ₗ[ℝ] (Fin m → ℝ))).charpoly.natDegree = 0 := by
        rw [LinearMap.charpoly_natDegree, hE0]
      have h1 : (T - B.comp (0 : E →ₗ[ℝ] (Fin m → ℝ))).charpoly = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) hdeg
      rw [h1, Polynomial.map_one] at hμ
      simp at hμ
    · have hEpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hE0
      have hB_ne : B ≠ 0 := by
        intro hB0
        have htop : (⊤ : Submodule ℝ E) = ⊥ := by
          rw [← hreach]
          simp [hB0]
        have h0 : Module.finrank ℝ E = 0 := by
          rw [← finrank_top ℝ E, htop, finrank_bot]
        exact hE0 h0
      have hu_exists : ∃ u : Fin m → ℝ, B u ≠ 0 := by
        by_contra h
        push_neg at h
        exact hB_ne (LinearMap.ext h)
      obtain ⟨u, hbu⟩ := hu_exists
      let b : E := B u
      let C₁ : Submodule ℝ E := Submodule.span ℝ (Set.range (fun k : ℕ => (T ^ k) b))
      have hbC₁ : b ∈ C₁ := Submodule.subset_span ⟨0, by simp⟩
      have hC₁_inv : ∀ w ∈ C₁, T w ∈ C₁ := by
        intro w hw
        refine Submodule.span_induction (p := fun y _ => T y ∈ C₁)
          (fun y hy => ?_) (by simp) (fun y z _ _ hy hz => by rw [map_add]; exact add_mem hy hz)
          (fun a y _ hy => by rw [map_smul]; exact Submodule.smul_mem _ a hy) hw
        obtain ⟨k, rfl⟩ := hy
        exact Submodule.subset_span ⟨k + 1, by simp [pow_succ']⟩
      have hC₁_pos : 0 < Module.finrank ℝ C₁ := by
        have hb0 : (⟨b, hbC₁⟩ : C₁) ≠ 0 := fun h => hbu (congrArg Subtype.val h)
        haveI : Nontrivial C₁ := ⟨⟨⟨b, hbC₁⟩, 0, hb0⟩⟩
        exact Module.finrank_pos
      obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl C₁
      let e : (C₁ × W') ≃ₗ[ℝ] E := Submodule.prodEquivOfIsCompl C₁ W' hcompl
      let p₁ : E →ₗ[ℝ] C₁ := (LinearMap.fst ℝ C₁ W').comp e.symm.toLinearMap
      let p₂ : E →ₗ[ℝ] W' := (LinearMap.snd ℝ C₁ W').comp e.symm.toLinearMap
      let T₁ : Module.End ℝ C₁ := T.restrict hC₁_inv
      let T₂ : Module.End ℝ W' := p₂.comp (T.comp W'.subtype)
      let B₂ : (Fin m → ℝ) →ₗ[ℝ] W' := p₂.comp B
      have hchar_split := charpoly_restrict_mul_comp T C₁ W' hcompl hC₁_inv
      have hT₁_roots : ∀ μ : ℂ, (T₁.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → ‖μ‖ ≤ 1 := by
        intro μ hμ
        refine hroots μ ?_
        rw [hchar_split, Polynomial.map_mul]
        simp only [Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero]
        exact Or.inl hμ.eq_zero
      have hT₂_roots : ∀ μ : ℂ, (T₂.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → ‖μ‖ ≤ 1 := by
        intro μ hμ
        refine hroots μ ?_
        rw [hchar_split, Polynomial.map_mul]
        simp only [Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero]
        exact Or.inr hμ.eq_zero
      have hC₁_span : Submodule.span ℝ (Set.range (fun k : ℕ => (T₁ ^ k) ⟨b, hbC₁⟩)) = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨w, hw⟩ _
        have hw' : w ∈ Submodule.span ℝ (Set.range (fun k : ℕ => (T ^ k) b)) := hw
        have hincl : ∀ y ∈ Submodule.span ℝ (Set.range (fun k : ℕ => (T ^ k) b)),
            ∃ z : C₁, (z : E) = y ∧ z ∈ Submodule.span ℝ (Set.range (fun k : ℕ => (T₁ ^ k) ⟨b, hbC₁⟩)) := by
          intro y hy
          refine Submodule.span_induction
            (p := fun y _ => ∃ z : C₁, (z : E) = y ∧
              z ∈ Submodule.span ℝ (Set.range (fun k : ℕ => (T₁ ^ k) ⟨b, hbC₁⟩)))
            (fun y hy => ?_) ⟨0, rfl, Submodule.zero_mem _⟩
            (fun y z _ _ ⟨y', hy1, hy2⟩ ⟨z', hz1, hz2⟩ =>
              ⟨y' + z', by simp [hy1, hz1], add_mem hy2 hz2⟩)
            (fun a y _ ⟨y', hy1, hy2⟩ => ⟨a • y', by simp [hy1], Submodule.smul_mem _ a hy2⟩) hy
          obtain ⟨k, rfl⟩ := hy
          refine ⟨(T₁ ^ k) ⟨b, hbC₁⟩, ?_, Submodule.subset_span ⟨k, rfl⟩⟩
          clear * - hC₁_inv
          induction k with
          | zero => rfl
          | succ k ih =>
            simp only [pow_succ', Module.End.mul_apply]
            change T ((T₁ ^ k) ⟨b, hbC₁⟩ : E) = T ((T ^ k) b)
            rw [ih]
        obtain ⟨z, hz1, hz2⟩ := hincl w hw'
        have heq : z = ⟨w, hw⟩ := Subtype.ext hz1
        rwa [← heq]
      have hW'_reach : ⨆ k : ℕ, LinearMap.range ((T₂ ^ k).comp B₂) = ⊤ := by
        have hp₂_surj : Function.Surjective p₂ := fun w' => ⟨(w' : E), by
          have : e.symm (w' : E) = (0, w') := e.symm_apply_eq.mpr (by simp [e])
          simp [p₂, this]⟩
        have hp₂_comm : ∀ k : ℕ, (T₂ ^ k).comp p₂ = p₂.comp (T ^ k) := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            apply LinearMap.ext
            intro x
            simp only [pow_succ', Module.End.mul_apply, LinearMap.comp_apply]
            have hdecomp : (T ^ k) x = (p₁ ((T ^ k) x) : E) + (p₂ ((T ^ k) x) : E) := by
              have h1 : e (e.symm ((T ^ k) x)) = (T ^ k) x := e.apply_symm_apply _
              simpa [e, p₁, p₂] using h1.symm
            have hT_c1 : p₂ (T (p₁ ((T ^ k) x) : E)) = 0 := by
              have hmem : T (p₁ ((T ^ k) x) : E) ∈ C₁ := hC₁_inv _ (p₁ ((T ^ k) x)).2
              have he : e.symm (T (p₁ ((T ^ k) x) : E)) = (⟨_, hmem⟩, 0) :=
                e.symm_apply_eq.mpr (by simp [e])
              simp [p₂, he]
            calc
              T₂ ((T₂ ^ k) (p₂ x)) = T₂ (p₂ ((T ^ k) x)) := by
                have := LinearMap.congr_fun ih x
                exact congrArg T₂ this
              _ = p₂ (T (p₂ ((T ^ k) x) : E)) := rfl
              _ = p₂ (T ((p₁ ((T ^ k) x) : E) + (p₂ ((T ^ k) x) : E))) := by
                rw [map_add, map_add, hT_c1, zero_add]
              _ = p₂ (T ((T ^ k) x)) := by rw [← hdecomp]
        rw [eq_top_iff]
        intro w' _
        obtain ⟨x, rfl⟩ := hp₂_surj w'
        have hx : x ∈ ⨆ k : ℕ, LinearMap.range ((T ^ k).comp B) := by rw [hreach]; trivial
        have hmap : p₂ x ∈ (⨆ k : ℕ, LinearMap.range ((T ^ k).comp B)).map p₂ :=
          Submodule.mem_map_of_mem hx
        rw [Submodule.map_iSup] at hmap
        have hle : (⨆ k : ℕ, (LinearMap.range ((T ^ k).comp B)).map p₂) ≤
            ⨆ k : ℕ, LinearMap.range ((T₂ ^ k).comp B₂) := by
          refine iSup_le fun k => ?_
          refine le_iSup_of_le k ?_
          rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
          refine ⟨v, ?_⟩
          simp only [LinearMap.comp_apply]
          exact LinearMap.congr_fun (hp₂_comm k) (B v)
        exact hle hmap
      have hdim_sum : Module.finrank ℝ C₁ + Module.finrank ℝ W' = Module.finrank ℝ E := by
        rw [← Module.finrank_prod, e.finrank_eq]
      have hdim_W' : Module.finrank ℝ W' < d := by omega
      let P₁ : E →L[ℝ] C₁ := ⟨p₁, LinearMap.continuous_of_finiteDimensional p₁⟩
      let P₂ : E →L[ℝ] W' := ⟨p₂, LinearMap.continuous_of_finiteDimensional p₂⟩
      let U_clm : ℝ →L[ℝ] (Fin m → ℝ) :=
        ⟨LinearMap.toSpanSingleton ℝ (Fin m → ℝ) u, LinearMap.continuous_of_finiteDimensional _⟩
      let δ : ℝ := ε / (2 * (‖U_clm‖ + 1) * (‖P₁‖ + ‖P₂‖ + 1))
      have hδ : 0 < δ := by positivity
      obtain ⟨k₁, hk₁_norm, hk₁_roots⟩ :=
        companion_perturb T₁ ⟨b, hbC₁⟩ (fun h => hbu (congrArg Subtype.val h)) hC₁_span hT₁_roots hδ
      obtain ⟨K₂, hK₂_norm, hK₂_roots⟩ :=
        ih (Module.finrank ℝ W') hdim_W' W' T₂ B₂ (le_refl _) hW'_reach hT₂_roots hδ
      let K : E →ₗ[ℝ] (Fin m → ℝ) :=
        ((LinearMap.toSpanSingleton ℝ (Fin m → ℝ) u).comp k₁).comp p₁ + K₂.comp p₂
      refine ⟨K, ?_, ?_⟩
      · intro x
        have hnorm1 : ‖((LinearMap.toSpanSingleton ℝ (Fin m → ℝ) u).comp k₁) (p₁ x)‖ ≤
            ‖U_clm‖ * (δ * (‖P₁‖ * ‖x‖)) := by
          have h1 : ‖U_clm (k₁ (p₁ x))‖ ≤ ‖U_clm‖ * ‖k₁ (p₁ x)‖ := U_clm.le_opNorm (k₁ (p₁ x))
          have h2 : ‖k₁ (p₁ x)‖ ≤ δ * ‖p₁ x‖ := hk₁_norm (p₁ x)
          have h3 : ‖p₁ x‖ ≤ ‖P₁‖ * ‖x‖ := P₁.le_opNorm x
          have h23 : ‖k₁ (p₁ x)‖ ≤ δ * (‖P₁‖ * ‖x‖) := h2.trans (mul_le_mul_of_nonneg_left h3 hδ.le)
          exact h1.trans (mul_le_mul_of_nonneg_left h23 (norm_nonneg U_clm))
        have hnorm2 : ‖K₂ (p₂ x)‖ ≤ δ * (‖P₂‖ * ‖x‖) := by
          have h1 : ‖K₂ (p₂ x)‖ ≤ δ * ‖p₂ x‖ := hK₂_norm (p₂ x)
          have h2 : ‖p₂ x‖ ≤ ‖P₂‖ * ‖x‖ := P₂.le_opNorm x
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hδ.le)
        refine (norm_add_le _ _).trans ?_
        have htot : ‖U_clm‖ * (δ * (‖P₁‖ * ‖x‖)) + δ * (‖P₂‖ * ‖x‖) ≤ ε * ‖x‖ := by
          have hbound : δ * (‖U_clm‖ * ‖P₁‖ + ‖P₂‖) ≤ ε := by
            have hle1 : ‖U_clm‖ * ‖P₁‖ + ‖P₂‖ ≤ (‖U_clm‖ + 1) * (‖P₁‖ + ‖P₂‖ + 1) := by
              nlinarith [norm_nonneg U_clm, norm_nonneg P₁, norm_nonneg P₂]
            have h2 : δ * ((‖U_clm‖ + 1) * (‖P₁‖ + ‖P₂‖ + 1)) = ε / 2 := by
              dsimp only [δ]
              have hne1 : ‖U_clm‖ + 1 ≠ 0 := by linarith [norm_nonneg U_clm]
              have hne2 : ‖P₁‖ + ‖P₂‖ + 1 ≠ 0 := by linarith [norm_nonneg P₁, norm_nonneg P₂]
              field_simp [hne1, hne2]
            nlinarith [hδ.le]
          calc
            ‖U_clm‖ * (δ * (‖P₁‖ * ‖x‖)) + δ * (‖P₂‖ * ‖x‖)
                = (δ * (‖U_clm‖ * ‖P₁‖ + ‖P₂‖)) * ‖x‖ := by ring
            _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg x)
        exact (add_le_add hnorm1 hnorm2).trans htot
      · intro μ hμ
        let L := T - B.comp K
        have he_left : ∀ w : C₁, e.symm (w : E) = (w, 0) := fun w =>
          e.symm_apply_eq.mpr (by simp [e])
        have hp₁_left : ∀ w : C₁, p₁ (w : E) = w := fun w => by simp [p₁, he_left w]
        have hp₂_left : ∀ w : C₁, p₂ (w : E) = 0 := fun w => by simp [p₂, he_left w]
        have hL_inv : ∀ w ∈ C₁, L w ∈ C₁ := by
          intro w hw
          have hKw : K w = k₁ ⟨w, hw⟩ • u := by
            simp [K, hp₁_left ⟨w, hw⟩, hp₂_left ⟨w, hw⟩]
          have hBK : B (K w) = k₁ ⟨w, hw⟩ • b := by
            rw [hKw, map_smul]
          change T w - B (K w) ∈ C₁
          rw [hBK]
          exact Submodule.sub_mem _ (hC₁_inv w hw) (Submodule.smul_mem _ _ hbC₁)
        have hL_char := charpoly_restrict_mul_comp L C₁ W' hcompl hL_inv
        have hL_res : L.restrict hL_inv = T₁ - (LinearMap.toSpanSingleton ℝ C₁ ⟨b, hbC₁⟩).comp k₁ := by
          ext ⟨w, hw⟩
          have hKw : K (⟨w, hw⟩ : C₁) = k₁ ⟨w, hw⟩ • u := by
            simp [K, hp₁_left ⟨w, hw⟩, hp₂_left ⟨w, hw⟩]
          simp [L, T₁, hKw, b]
        have hL_comp : (((LinearMap.snd ℝ C₁ W').comp e.symm.toLinearMap).comp (L.comp W'.subtype)) =
            T₂ - B₂.comp K₂ := by
          apply LinearMap.ext
          intro w'
          have he_right : e.symm (w' : E) = (0, w') := e.symm_apply_eq.mpr (by simp [e])
          have hp₁_right : p₁ (w' : E) = 0 := by simp [p₁, he_right]
          have hp₂_right : p₂ (w' : E) = w' := by simp [p₂, he_right]
          have hKw' : K (w' : E) = K₂ w' := by simp [K, hp₁_right, hp₂_right]
          dsimp only [T₂, B₂, p₂, L]
          simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.sub_apply, hKw', map_sub]
        rw [hL_char, hL_res, hL_comp, Polynomial.map_mul] at hμ
        simp only [Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero] at hμ
        rcases hμ with hμ | hμ
        · exact hk₁_roots μ hμ
        · exact hK₂_roots μ hμ

theorem main_proof :
    ∀ (n m : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ), N ≠ 0 →
      {X : Matrix (Fin m) (Fin n) ℝ | rho (M - N * X) < 1}.Nonempty →
      closure {X : Matrix (Fin m) (Fin n) ℝ | rho (M - N * X) < 1} =
        {X : Matrix (Fin m) (Fin n) ℝ | rho (M - N * X) ≤ 1} := by
  intro n m M N hN hE_ne
  apply Set.Subset.antisymm
  · refine closure_minimal (fun X (hX : rho (M - N * X) < 1) => le_of_lt hX)
      (isClosed_rho_le_one n m M N)
  · intro X₀ hX₀
    rw [mem_closure_iff_nhds]
    intro U hU
    have hU' : U ∈ @nhds (Fin m → Fin n → ℝ) inferInstance (X₀ : Fin m → Fin n → ℝ) := hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU'
    let T : Module.End ℝ (Fin n → ℝ) := Matrix.toLin' (M - N * X₀)
    let B : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' N
    obtain ⟨X₁, hX₁⟩ := hE_ne
    let K₁ : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.toLin' (X₁ - X₀)
    let W : Submodule ℝ (Fin n → ℝ) := ⨆ k : ℕ, LinearMap.range ((T ^ k).comp B)
    have hW_inv : ∀ w ∈ W, T w ∈ W := by
      intro w hw
      have hmap : T w ∈ W.map T := Submodule.mem_map_of_mem hw
      dsimp only [W] at hmap
      rw [Submodule.map_iSup] at hmap
      have hle : (⨆ k : ℕ, (LinearMap.range ((T ^ k).comp B)).map T) ≤ W := by
        refine iSup_le fun k => le_iSup_of_le (k + 1) ?_
        rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
        exact ⟨v, by simp [pow_succ']⟩
      exact hle hmap
    have hB_W : ∀ u, B u ∈ W := fun u =>
      Submodule.mem_iSup_of_mem 0 ⟨u, rfl⟩
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
    let e := Submodule.prodEquivOfIsCompl W W' hcompl
    let p_W : (Fin n → ℝ) →ₗ[ℝ] W := (LinearMap.fst ℝ W W').comp e.symm.toLinearMap
    let p_W' : (Fin n → ℝ) →ₗ[ℝ] W' := (LinearMap.snd ℝ W W').comp e.symm.toLinearMap
    let T_W : Module.End ℝ W := T.restrict hW_inv
    let B_W : (Fin m → ℝ) →ₗ[ℝ] W := B.codRestrict W hB_W
    let T_W' : Module.End ℝ W' := p_W'.comp (T.comp W'.subtype)
    have hT_char := charpoly_restrict_mul_comp T W W' hcompl hW_inv
    have hTK₁_inv : ∀ w ∈ W, (T - B.comp K₁) w ∈ W := fun w hw =>
      Submodule.sub_mem _ (hW_inv w hw) (hB_W _)
    have hTK₁_char := charpoly_restrict_mul_comp (T - B.comp K₁) W W' hcompl hTK₁_inv
    have hTK₁_comp : (((LinearMap.snd ℝ W W').comp e.symm.toLinearMap).comp ((T - B.comp K₁).comp W'.subtype)) =
        T_W' := by
      apply LinearMap.ext
      intro w'
      have hpB : ∀ u, p_W' (B u) = 0 := fun u => by
        have : e.symm (B u) = (⟨B u, hB_W u⟩, 0) := e.symm_apply_eq.mpr (by simp [e])
        simp [p_W', this]
      dsimp only [T_W', p_W']
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.sub_apply, map_sub]
      exact sub_eq_self.mpr (hpB _)
    have hT_roots : ∀ μ : ℂ, (T.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → ‖μ‖ ≤ 1 := by
      intro μ hμ
      rw [Matrix.charpoly_toLin'] at hμ
      exact (rho_le_one_iff _).mp hX₀ μ hμ
    have hTW_roots : ∀ μ : ℂ, (T_W.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → ‖μ‖ ≤ 1 := by
      intro μ hμ
      refine hT_roots μ ?_
      rw [hT_char, Polynomial.map_mul]
      simp only [Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero]
      exact Or.inl hμ.eq_zero
    have hTW'_roots : ∀ μ : ℂ, (T_W'.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → ‖μ‖ < 1 := by
      intro μ hμ
      have hroot1 : ((T - B.comp K₁).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ := by
        rw [hTK₁_char, hTK₁_comp, Polynomial.map_mul]
        simp only [Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero]
        exact Or.inr hμ.eq_zero
      have hmat_eq : T - B.comp K₁ = Matrix.toLin' (M - N * X₁) := by
        simp only [T, B, K₁, ← Matrix.toLin'_mul, ← map_sub]
        congr 1
        ext i j
        simp [Matrix.mul_sub]
      rw [hmat_eq, Matrix.charpoly_toLin'] at hroot1
      exact (rho_lt_one_iff (M - N * X₁)).mp hX₁ μ hroot1
    have hW_reach : ⨆ k : ℕ, LinearMap.range ((T_W ^ k).comp B_W) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨w, hw⟩ _
      have hw' : w ∈ ⨆ k : ℕ, LinearMap.range ((T ^ k).comp B) := hw
      have hle : W ≤ ⨆ k : ℕ, (LinearMap.range ((T_W ^ k).comp B_W)).map W.subtype := by
        refine iSup_le fun k => ?_
        rintro _ ⟨u, rfl⟩
        refine Submodule.mem_iSup_of_mem k ⟨((T_W ^ k) (B_W u)), ⟨u, rfl⟩, ?_⟩
        change (((T_W ^ k) (B_W u) : W) : Fin n → ℝ) = (T ^ k) (B u)
        clear * - hW_inv hB_W
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [pow_succ', Module.End.mul_apply]
          change T (((T_W ^ k) (B_W u) : W) : Fin n → ℝ) = T ((T ^ k) (B u))
          rw [ih]
      have hmem := hle hw'
      rw [← Submodule.map_iSup] at hmem
      obtain ⟨z, hz1, hz2⟩ := hmem
      have : z = ⟨w, hw⟩ := Subtype.ext hz2
      rwa [← this]
    let P_W : (Fin n → ℝ) →L[ℝ] W := ⟨p_W, LinearMap.continuous_of_finiteDimensional p_W⟩
    let δ : ℝ := ε / (2 * (‖P_W‖ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨K_W, hKW_norm, hKW_roots⟩ :=
      inductive_perturb m (Module.finrank ℝ W) W T_W B_W (le_refl _) hW_reach hTW_roots hδ
    let K : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := K_W.comp p_W
    let Y : Matrix (Fin m) (Fin n) ℝ := LinearMap.toMatrix' K
    let X₀' : Fin m → Fin n → ℝ := X₀
    let Y' : Fin m → Fin n → ℝ := Y
    have hball_mem : X₀' + Y' ∈ Metric.ball X₀' ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε / 2)).mpr fun i =>
        (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε / 2)).mpr fun j => ?_) (by linarith)
      have hYj : ‖Y' i j‖ ≤ ‖K (Pi.single j (1 : ℝ))‖ := by
        have hcol : Y' i j = (K (Pi.single j (1 : ℝ))) i := by
          simp [Y', Y, LinearMap.toMatrix'_apply]
        rw [hcol]
        exact norm_le_pi_norm (K (Pi.single j (1 : ℝ))) i
      have hnorm_K : ‖K (Pi.single j (1 : ℝ))‖ ≤ ε / 2 := by
        have h1 : ‖K_W (p_W (Pi.single j 1))‖ ≤ δ * ‖p_W (Pi.single j 1)‖ := hKW_norm _
        have h2 : ‖p_W (Pi.single j 1)‖ ≤ ‖P_W‖ * ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ := P_W.le_opNorm _
        have h3 : ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ = 1 := by simp [Pi.norm_single]
        have h4 : δ * (‖P_W‖ * 1) ≤ ε / 2 := by
          dsimp only [δ]
          have hne : ‖P_W‖ + 1 ≠ 0 := by linarith [norm_nonneg P_W]
          calc
            ε / (2 * (‖P_W‖ + 1)) * (‖P_W‖ * 1)
                ≤ ε / (2 * (‖P_W‖ + 1)) * (‖P_W‖ + 1) := by nlinarith [hε]
            _ = ε / 2 := by field_simp [hne]
        exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans_eq (by rw [h3])) hδ.le).trans h4)
      exact hYj.trans hnorm_K
    refine ⟨X₀ + Y, hball hball_mem, ?_⟩
    change rho (M - N * (X₀ + Y)) < 1
    rw [rho_lt_one_iff]
    have hmat_eq : Matrix.toLin' (M - N * (X₀ + Y)) = T - B.comp K := by
      dsimp only [T, B, Y]
      rw [Matrix.mul_add, sub_add_eq_sub_sub, map_sub, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    rw [← Matrix.charpoly_toLin', hmat_eq]
    have hTK_inv : ∀ w ∈ W, (T - B.comp K) w ∈ W := fun w hw =>
      Submodule.sub_mem _ (hW_inv w hw) (hB_W _)
    have hTK_res : (T - B.comp K).restrict hTK_inv = T_W - B_W.comp K_W := by
      ext ⟨w, hw⟩
      have he_left : e.symm (w : Fin n → ℝ) = (⟨w, hw⟩, 0) := e.symm_apply_eq.mpr (by simp [e])
      have hp_left : p_W (w : Fin n → ℝ) = ⟨w, hw⟩ := by simp [p_W, he_left]
      simp [K, hp_left, T_W, B_W]
    have hTK_comp : (((LinearMap.snd ℝ W W').comp e.symm.toLinearMap).comp ((T - B.comp K).comp W'.subtype)) =
        T_W' := by
      apply LinearMap.ext
      intro w'
      have hpB : ∀ u, p_W' (B u) = 0 := fun u => by
        have : e.symm (B u) = (⟨B u, hB_W u⟩, 0) := e.symm_apply_eq.mpr (by simp [e])
        simp [p_W', this]
      dsimp only [T_W', p_W']
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.sub_apply, map_sub]
      exact sub_eq_self.mpr (hpB _)
    rw [charpoly_restrict_mul_comp (T - B.comp K) W W' hcompl hTK_inv,
      hTK_res, hTK_comp, Polynomial.map_mul]
    intro μ hμ
    simp only [Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero] at hμ
    rcases hμ with hμ | hμ
    · exact hKW_roots μ hμ
    · exact hTW'_roots μ hμ

end Mo302001Proof

theorem OMA.solution : type_of% @OMA.S_mo_302001.main := Mo302001Proof.main_proof
