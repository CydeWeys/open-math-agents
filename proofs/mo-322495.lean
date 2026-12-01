import OMAStatements.S_mo_322495

namespace OMA.P_mo_322495

open OMA.S_mo_322495
open scoped TensorProduct

lemma not_flat_example :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra ℂ A) (_ : Algebra.Smooth ℂ A),
      ringKrullDim A = 2 ∧
      ∃ (M M' : Type) (_ : AddCommGroup M) (_ : Module A M) (_ : AddCommGroup M')
          (_ : Module A M'),
        Module.Finite A M ∧
        ∃ (f : M →ₗ[A] M') (g : M' →ₗ[A] M),
          Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g ∧
          ¬ @Module.Flat (DualNumber ℂ) M' _ _ (Module.compHom M' (toA A)) := by
  refine ⟨MvPolynomial (Fin 2) ℂ, inferInstance, inferInstance, inferInstance,
    ⟨inferInstance, inferInstance⟩, ?_, MvPolynomial (Fin 2) ℂ,
    MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ,
    inferInstance, inferInstance, inferInstance, inferInstance,
    Module.Finite.self _, LinearMap.inl _ _ _, LinearMap.snd _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ), Nat.card_eq_fintype_card,
      Fintype.card_fin]
    norm_num
  · intro a b h
    exact (Prod.ext_iff.mp h).1
  · intro a
    exact ⟨(0, a), rfl⟩
  · intro ⟨a, b⟩
    simp only [Set.mem_range, LinearMap.inl_apply, LinearMap.snd_apply, Prod.mk.injEq]
    constructor
    · intro hb; exact ⟨a, rfl, hb.symm⟩
    · rintro ⟨x, _, hx⟩; exact hx.symm
  · intro hflat
    let A := MvPolynomial (Fin 2) ℂ
    letI : Module (DualNumber ℂ) (A × A) := Module.compHom (A × A) (toA A)
    have : Module.Flat (DualNumber ℂ) (A × A) := hflat
    let ε : DualNumber ℂ := DualNumber.eps
    let I : Ideal (DualNumber ℂ) := Ideal.span {ε}
    have hinj : Function.Injective (LinearMap.lTensor (A × A) I.subtype) :=
      Module.Flat.lTensor_preserves_injective_linearMap I.subtype Subtype.val_injective
    let y0 : I := ⟨ε, Ideal.subset_span rfl⟩
    let z : (A × A) ⊗[DualNumber ℂ] I := ((1 : A), (0 : A)) ⊗ₜ[DualNumber ℂ] y0
    have hz_map : LinearMap.lTensor (A × A) I.subtype z = 0 := by
      change ((1 : A), (0 : A)) ⊗ₜ[DualNumber ℂ] ε = 0
      have heps : ε = ε • (1 : DualNumber ℂ) := ((smul_eq_mul ε 1).trans (mul_one ε)).symm
      rw [heps, ← TensorProduct.smul_tmul]
      have hact : ε • ((1 : A), (0 : A)) = 0 := by
        change (toA A ε) • ((1 : A), (0 : A)) = 0
        have h0 : toA A ε = 0 := by
          dsimp [toA, ε, DualNumber.eps]
          rw [TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_inr, map_zero]
        rw [h0, zero_smul]
      rw [hact, TensorProduct.zero_tmul]
    have hz0 : z = 0 := hinj (hz_map.trans (LinearMap.map_zero _).symm)
    have hfst_zero : ∀ y : I, (y : DualNumber ℂ).fst = 0 := by
      intro ⟨y, hy⟩
      have hker : I ≤ RingHom.ker (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom := by
        rw [Ideal.span_le]
        intro x hx
        rw [Set.mem_singleton_iff.mp hx, SetLike.mem_coe, RingHom.mem_ker]
        dsimp [ε, DualNumber.eps]
        rw [TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_inr]
      exact hker hy
    let B : (A × A) →ₗ[DualNumber ℂ] I →ₗ[DualNumber ℂ] (A × A) :=
      { toFun := fun m =>
          { toFun := fun y => (algebraMap ℂ A y.1.snd) • m
            map_add' := fun y₁ y₂ => by
              simp only [Submodule.coe_add, TrivSqZeroExt.snd_add, map_add, add_smul]
            map_smul' := fun r y => by
              simp only [RingHom.id_apply, SetLike.val_smul, smul_eq_mul, TrivSqZeroExt.snd_mul,
                hfst_zero y]
              rw [show MulOpposite.op (0 : ℂ) • r.snd = 0 from by simp, add_zero, map_mul]
              change _ = (toA A r) • ((algebraMap ℂ A y.1.snd) • m)
              have hto : toA A r = algebraMap ℂ A r.fst := rfl
              rw [hto, smul_smul] }
        map_add' := fun m₁ m₂ => LinearMap.ext fun y => by simp [smul_add]
        map_smul' := fun r m => LinearMap.ext fun y => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          change (algebraMap ℂ A y.1.snd) • (toA A r • m) =
            (toA A r) • ((algebraMap ℂ A y.1.snd) • m)
          simp only [toA, RingHom.comp_apply, RingHom.coe_coe, TrivSqZeroExt.fstHom_apply,
            smul_smul, mul_comm] }
    let Φ : (A × A) ⊗[DualNumber ℂ] I →ₗ[DualNumber ℂ] (A × A) := TensorProduct.lift B
    have hΦz : Φ z = ((1 : A), (0 : A)) := by
      dsimp [Φ, z, B, y0, ε, DualNumber.eps]
      rw [map_one, mul_one, mul_zero]
    have hΦ0 : Φ z = 0 := by rw [hz0, map_zero]
    rw [hΦ0] at hΦz
    have h10 : (1 : A) = 0 := (Prod.ext_iff.mp hΦz.symm).1
    exact one_ne_zero h10

end OMA.P_mo_322495

theorem OMA.solution : type_of% @OMA.S_mo_322495.main := by
  intro H
  obtain ⟨A, _, _, _, _, hdim, M, M', _, _, _, _, hfin, f, g, hf, hg, hex, hnot⟩ :=
    OMA.P_mo_322495.not_flat_example
  exact hnot (H A hdim M M' hfin f g hf hg hex)
