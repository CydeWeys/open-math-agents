import OMAStatements.S_mo_418785
import Mathlib

namespace OMA.S_mo_418785.Proof

open IsLocalRing

private lemma main_proof : type_of% @OMA.S_mo_418785.main := by
  intro R _ _ _ n L
  constructor
  · rintro ⟨b, μ, hb⟩
    rw [eq_top_iff]
    intro u _
    have hsurj : ∀ j : Fin n, ∃ r : R, residue R r = u j :=
      fun j => Ideal.Quotient.mk_surjective (u j)
    choose v hv using hsurj
    have hv_sum : ∑ i : Fin n, b.repr v i • b i = v := b.sum_repr v
    have hu_eq : u = ∑ i : Fin n, residue R (b.repr v i) • (fun j => residue R (b i j)) := by
      ext j
      have hj : v j = ∑ i : Fin n, b.repr v i * b i j := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hv_sum j |>.symm
      rw [← hv j, hj, map_sum]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [hu_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨μ i, b i, hb i, rfl⟩
  · intro hspan
    let k := ResidueField R
    let S := eigenvectorReductions L
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ :
        ∃ s : Set (Fin n → k), s ⊆ S ∧ Submodule.span k s = Submodule.span k S ∧
          LinearIndependent k ((↑) : s → Fin n → k) :=
      exists_linearIndependent k S
    rw [hspan] at hs_span
    have hs_fin : Finite s := hs_li.finite
    let _ : Fintype s := Fintype.ofFinite s
    have hspan_bk : Submodule.span k (Set.range ((↑) : s → Fin n → k)) = ⊤ := by
      simpa [Subtype.range_coe_subtype] using hs_span
    let bfull : Module.Basis s k (Fin n → k) :=
      Module.Basis.mk hs_li (le_of_eq hspan_bk.symm)
    have hcard : Fintype.card s = n := by
      have h1 := Module.finrank_eq_card_basis bfull
      have h2 := Module.finrank_fin_fun (R := k) (n := n)
      omega
    let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    let bw : Module.Basis (Fin n) k (Fin n → k) := bfull.reindex e.symm
    have hw_mem : ∀ i : Fin n, bw i ∈ S := fun i => by
      have hbw_eq : bw i = (e i).1 := by simp [bw, bfull]
      rw [hbw_eq]
      exact hs_sub (e i).2
    have hpick : ∀ i : Fin n, ∃ (μ : R) (v : Fin n → R),
        L v = μ • v ∧ (fun j => residue R (v j)) = bw i :=
      fun i => hw_mem i
    choose μ v hv_eig hv_red using hpick
    let M : Matrix (Fin n) (Fin n) R := Matrix.of (fun i j => v j i)
    let Mk : Matrix (Fin n) (Fin n) k := M.map (residue R)
    have hMk_mulVec : ∀ x : Fin n → k, Mk.mulVec x = bw.equivFun.symm x := by
      intro x
      ext i
      simp only [Mk, M, Matrix.mulVec, Matrix.of_apply, Matrix.map_apply, dotProduct,
        Module.Basis.equivFun_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hred_ij : residue R (v j i) = bw j i := congrFun (hv_red j) i
      rw [hred_ij, mul_comm]
    let Nk : Matrix (Fin n) (Fin n) k :=
      Matrix.of (fun i j => bw.equivFun (Pi.single j 1) i)
    have hMkNk : Mk * Nk = 1 := by
      have hcol : ∀ j : Fin n, (Mk * Nk).mulVec (Pi.single j 1) =
          (1 : Matrix (Fin n) (Fin n) k).mulVec (Pi.single j 1) := by
        intro j
        rw [← Matrix.mulVec_mulVec, hMk_mulVec]
        have hNk : Nk.mulVec (Pi.single j 1) = bw.equivFun (Pi.single j 1) := by
          ext i
          simp [Nk, Matrix.mulVec_single]
        rw [hNk, bw.equivFun.symm_apply_apply]
        ext i; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
      ext i j
      simpa [Matrix.mulVec_single, Matrix.one_mulVec] using congrFun (hcol j) i
    have hdet_k : Mk.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hMkNk
      rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
      exact zero_ne_one h1
    have hdet_res : residue R M.det ≠ 0 := by
      simpa [Mk, RingHom.map_det] using hdet_k
    have hdet_unit : IsUnit M.det := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      exact hdet_res ((IsLocalRing.residue_eq_zero_iff (R := R) M.det).mpr hmem)
    let uM : (Matrix (Fin n) (Fin n) R)ˣ := Matrix.nonsingInvUnit M hdet_unit
    let eR : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
      { toLinearMap := Matrix.mulVecLin M
        invFun := Matrix.mulVec ((uM⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)
        left_inv := fun x => by
          change Matrix.mulVec ((uM⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)
            (Matrix.mulVec (uM : Matrix (Fin n) (Fin n) R) x) = x
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
        right_inv := fun x => by
          change Matrix.mulVec (uM : Matrix (Fin n) (Fin n) R)
            (Matrix.mulVec ((uM⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) x) = x
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] }
    let b : Module.Basis (Fin n) R (Fin n → R) := (Pi.basisFun R (Fin n)).map eR
    refine ⟨b, μ, fun i => ?_⟩
    have hbi : b i = v i := by
      ext r
      simp [b, eR, M, Matrix.mulVec_single]
    rw [hbi]
    exact hv_eig i

end OMA.S_mo_418785.Proof

theorem OMA.solution : type_of% @OMA.S_mo_418785.main :=
  OMA.S_mo_418785.Proof.main_proof
