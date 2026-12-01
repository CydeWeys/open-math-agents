import OMAStatements.S_mo_285676

namespace OMA.S_mo_285676.Proof

open scoped RealInnerProductSpace

private lemma sum_bilinear_isometry {n : ℕ} (q : Base n ≃ₗᵢ[ℝ] Base n)
    (B : Base n →ₗ[ℝ] Base n →ₗ[ℝ] Spinors n) :
    (∑ j : Fin n, B (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))
      (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))) =
    (∑ i : Fin n, B (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hrep : ∀ j : Fin n, q.symm (b j) = ∑ i : Fin n, ⟪q (b i), b j⟫ • b i := by
    intro j
    calc
      q.symm (b j) = ∑ i : Fin n, ⟪b i, q.symm (b j)⟫ • b i := (b.sum_repr' (q.symm (b j))).symm
      _ = ∑ i : Fin n, ⟪q (b i), b j⟫ • b i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← q.inner_map_map (b i) (q.symm (b j)), q.apply_symm_apply]
  calc
    (∑ j : Fin n, B (q.symm (b j)) (q.symm (b j)))
        = ∑ j : Fin n, B (∑ i : Fin n, ⟪q (b i), b j⟫ • b i)
            (∑ k : Fin n, ⟪q (b k), b j⟫ • b k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hrep j]
    _ = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
          (⟪q (b i), b j⟫ * ⟪q (b k), b j⟫) • B (b i) (b k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [map_sum, map_smul, LinearMap.coe_sum, LinearMap.coe_smul,
            Finset.sum_apply, Pi.smul_apply, smul_smul, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [mul_comm]
    _ = ∑ i : Fin n, ∑ k : Fin n,
          (∑ j : Fin n, ⟪q (b i), b j⟫ * ⟪q (b k), b j⟫) • B (b i) (b k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_smul]
    _ = ∑ i : Fin n, ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) • B (b i) (b k) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          have hsum : (∑ j : Fin n, ⟪q (b i), b j⟫ * ⟪q (b k), b j⟫) = ⟪b i, b k⟫ := by
            calc
              (∑ j : Fin n, ⟪q (b i), b j⟫ * ⟪q (b k), b j⟫)
                  = ∑ j : Fin n, ⟪q (b i), b j⟫ * ⟪b j, q (b k)⟫ := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [real_inner_comm (q (b k)) (b j)]
              _ = ⟪q (b i), q (b k)⟫ := b.sum_inner_mul_inner (q (b i)) (q (b k))
              _ = ⟪b i, b k⟫ := q.inner_map_map (b i) (b k)
          have hinner : ⟪b i, b k⟫ = if i = k then (1 : ℝ) else 0 := by
            by_cases hik : i = k
            · subst hik
              simp [b.orthonormal.1]
            · simp [hik, b.orthonormal.2 hik]
          rw [hsum, hinner]
    _ = ∑ i : Fin n, B (b i) (b i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp

private lemma main_proof : type_of% @OMA.S_mo_285676.main := by
  intro n ρ g q hq f hf x
  let T : Spinors n →L[ℝ] Spinors n :=
    ((ρ (g : CliffordAlgebra _)).restrictScalars ℝ).toContinuousLinearMap
  let S : Base n →L[ℝ] Base n := q.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hf_diff : DifferentiableAt ℝ f (q.symm x) :=
    (hf.differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0)) (q.symm x)
  have hcomp_diff : DifferentiableAt ℝ (fun y => f (S y)) x :=
    hf_diff.comp x S.differentiableAt
  have hfderiv : ∀ j : Fin n,
      fderiv ℝ (fun y => ρ (g : CliffordAlgebra _) (f (q.symm y))) x
        (EuclideanSpace.basisFun (Fin n) ℝ j) =
      ρ (g : CliffordAlgebra _)
        (fderiv ℝ f (q.symm x) (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))) := by
    intro j
    have h1 : (fun y => ρ (g : CliffordAlgebra _) (f (q.symm y))) =
        (⇑T ∘ fun y => f (S y)) := rfl
    have h2 : (fun y => f (S y)) = f ∘ ⇑q.symm := rfl
    have hS : DifferentiableAt ℝ (⇑q.symm) x := S.differentiableAt
    have hSf : fderiv ℝ (⇑q.symm) x = S := S.fderiv
    rw [h1, fderiv_comp x T.differentiableAt hcomp_diff,
      h2, fderiv_comp x hf_diff hS, T.fderiv, hSf]
    rfl
  let B : Base n →ₗ[ℝ] Base n →ₗ[ℝ] Spinors n :=
    { toFun := fun u =>
        ((ρ (CliffordAlgebra.ι (euclideanQuadratic n) u)).restrictScalars ℝ).comp
          (fderiv ℝ f (q.symm x)).toLinearMap
      map_add' := fun u₁ u₂ => by
        ext w
        simp [map_add]
      map_smul' := fun c u => by
        ext w
        simp [map_smul] }
  have hdirac_lhs :
      dirac ρ (fun y => ρ (g : CliffordAlgebra _) (f (q.symm y))) x =
        ρ (g : CliffordAlgebra _)
          (∑ j : Fin n, B (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))
            (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))) := by
    simp only [dirac]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hfderiv j]
    have hι : CliffordAlgebra.ι (euclideanQuadratic n) (EuclideanSpace.basisFun (Fin n) ℝ j) *
        (g : CliffordAlgebra _) =
      (g : CliffordAlgebra _) *
        CliffordAlgebra.ι (euclideanQuadratic n) (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
      simpa only [q.apply_symm_apply] using
        hq (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))
    calc
      ρ (CliffordAlgebra.ι (euclideanQuadratic n) (EuclideanSpace.basisFun (Fin n) ℝ j))
          (ρ (g : CliffordAlgebra _)
            (fderiv ℝ f (q.symm x) (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))))
          = (ρ (CliffordAlgebra.ι (euclideanQuadratic n) (EuclideanSpace.basisFun (Fin n) ℝ j)) *
              ρ (g : CliffordAlgebra _))
            (fderiv ℝ f (q.symm x) (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))) := rfl
      _ = ρ (CliffordAlgebra.ι (euclideanQuadratic n) (EuclideanSpace.basisFun (Fin n) ℝ j) *
            (g : CliffordAlgebra _))
            (fderiv ℝ f (q.symm x) (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))) := by
          rw [← map_mul]
      _ = ρ ((g : CliffordAlgebra _) *
            CliffordAlgebra.ι (euclideanQuadratic n)
              (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)))
            (fderiv ℝ f (q.symm x) (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))) := by
          rw [hι]
      _ = ρ (g : CliffordAlgebra _)
            (B (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))
              (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))) := by
          rw [map_mul]
          rfl
  rw [hdirac_lhs, sum_bilinear_isometry q B]
  rfl

end OMA.S_mo_285676.Proof

theorem OMA.solution : type_of% @OMA.S_mo_285676.main :=
  OMA.S_mo_285676.Proof.main_proof
