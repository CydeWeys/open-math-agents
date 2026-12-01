import OMAStatements.S_mo_383061

open OMA.S_mo_383061
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

section Counterexample

private def cast42 : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

local instance : Algebra (ZMod 4) (ZMod 2) :=
  RingHom.toAlgebra cast42

private lemma smul_z2 (r : ZMod 4) (x : ZMod 2) : r • x = cast42 r * x := rfl

private abbrev cexA : ModuleCat.{0, 0} (ZMod 4) :=
  ModuleCat.of (ZMod 4) (ZMod 2)

private noncomputable def cexOne : 𝟙_ (ModuleCat.{0, 0} (ZMod 4)) ⟶ cexA :=
  ModuleCat.ofHom
    { toFun := fun r => cast42 r
      map_add' := map_add cast42
      map_smul' := fun r x => by
        simp only [smul_eq_mul, RingHom.id_apply, smul_z2, map_mul] }

private noncomputable def cexMul : cexA ⊗ cexA ⟶ cexA :=
  ModuleCat.ofHom (LinearMap.mul' (ZMod 4) (ZMod 2))

private noncomputable abbrev cexAlg : MonObj cexA where
  one := cexOne
  mul := cexMul
  one_mul := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun r x => ?_)
    let r' : ZMod 4 := r
    let x' : ZMod 2 := x
    change cast42 r' * x' = r' • x'
    exact (smul_z2 r' x').symm
  mul_one := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x r => ?_)
    let x' : ZMod 2 := x
    let r' : ZMod 4 := r
    change x' * cast42 r' = r' • x'
    rw [smul_z2, mul_comm]
  mul_assoc := by
    refine ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y z => ?_)
    change ((x : ZMod 2) * y) * z = x * (y * z)
    exact mul_assoc x y z

private noncomputable def cexP : cexA ⟶ 𝟙_ (ModuleCat.{0, 0} (ZMod 4)) :=
  ModuleCat.ofHom
    { toFun := fun x => if x = 0 then 0 else 2
      map_add' := fun x y => by fin_cases x <;> fin_cases y <;> decide
      map_smul' := fun r x => by
        fin_cases r <;> fin_cases x <;>
          simp only [smul_eq_mul] <;> decide }

private lemma cex_comm : (β_ cexA cexA).hom ≫ cexAlg.mul = cexAlg.mul := by
  change (β_ cexA cexA).hom ≫ cexMul = cexMul
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
  change (ConcreteCategory.hom cexMul) (y ⊗ₜ[ZMod 4] x) =
    (ConcreteCategory.hom cexMul) (x ⊗ₜ[ZMod 4] y)
  change y * x = x * y
  exact mul_comm y x

private lemma cex_isIso : IsIso (MonoidalClosed.curry (cexAlg.mul ≫ cexP)) := by
  change IsIso (MonoidalClosed.curry (cexMul ≫ cexP))
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y hxy
    have h1 := congrArg (fun f : ↑((ihom cexA).obj (𝟙_ (ModuleCat.{0, 0} (ZMod 4)))) =>
      (ConcreteCategory.hom f) (1 : ZMod 2)) hxy
    change ((MonoidalClosed.curry (cexMul ≫ cexP)).hom x).hom (1 : ZMod 2) =
      ((MonoidalClosed.curry (cexMul ≫ cexP)).hom y).hom (1 : ZMod 2) at h1
    rw [ModuleCat.monoidalClosed_curry, ModuleCat.monoidalClosed_curry] at h1
    change (if (1 : ZMod 2) * x = 0 then (0 : ZMod 4) else 2) =
      (if (1 : ZMod 2) * y = 0 then (0 : ZMod 4) else 2) at h1
    have hx : x = 0 ∨ x = 1 := by fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hy : y = 0 ∨ y = 1 := by fin_cases y <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exfalso; revert h1; decide
    · exfalso; revert h1; decide
    · rfl
  · intro φ
    have h2φ : (2 : ZMod 4) • (ConcreteCategory.hom φ) (1 : ZMod 2) = 0 := by
      rw [← map_smul]
      have h21 : (2 : ZMod 4) • (1 : ZMod 2) = 0 := by rw [smul_z2]; decide
      change (ConcreteCategory.hom φ) ((2 : ZMod 4) • (1 : ZMod 2)) = 0
      rw [h21, map_zero]
    obtain ⟨v, hv_eq⟩ : ∃ v : ZMod 4, (ConcreteCategory.hom φ) (1 : ZMod 2) = v := ⟨_, rfl⟩
    rw [hv_eq] at h2φ
    have hv2 : (2 : ZMod 4) * v = 0 := by simpa [smul_eq_mul] using h2φ
    have hvals : v = 0 ∨ v = 2 := by
      fin_cases v
      · left; rfl
      · exfalso; revert hv2; decide
      · right; rfl
      · exfalso; revert hv2; decide
    rcases hvals with h0 | h2
    · refine ⟨(0 : ZMod 2), ModuleCat.hom_ext (LinearMap.ext fun y => ?_)⟩
      change ((MonoidalClosed.curry (cexMul ≫ cexP)).hom 0).hom y = (ConcreteCategory.hom φ) y
      rw [ModuleCat.monoidalClosed_curry]
      change (if (y : ZMod 2) * 0 = 0 then (0 : ZMod 4) else 2) = (ConcreteCategory.hom φ) y
      rw [mul_zero, if_pos rfl]
      have hy : (y : ZMod 2) = 0 ∨ (y : ZMod 2) = 1 := by
        fin_cases y <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hy with hy0 | hy1
      · change (0 : ZMod 4) = (ConcreteCategory.hom φ) (y : ZMod 2)
        rw [hy0, map_zero]
      · change (0 : ZMod 4) = (ConcreteCategory.hom φ) (y : ZMod 2)
        rw [hy1, hv_eq, h0]
    · refine ⟨(1 : ZMod 2), ModuleCat.hom_ext (LinearMap.ext fun y => ?_)⟩
      change ((MonoidalClosed.curry (cexMul ≫ cexP)).hom 1).hom y = (ConcreteCategory.hom φ) y
      rw [ModuleCat.monoidalClosed_curry]
      change (if (y : ZMod 2) * 1 = 0 then (0 : ZMod 4) else 2) = (ConcreteCategory.hom φ) y
      rw [mul_one]
      have hy : (y : ZMod 2) = 0 ∨ (y : ZMod 2) = 1 := by
        fin_cases y <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hy with hy0 | hy1
      · change (if (y : ZMod 2) = 0 then (0 : ZMod 4) else 2) = (ConcreteCategory.hom φ) (y : ZMod 2)
        rw [hy0, if_pos rfl, map_zero]
      · change (if (y : ZMod 2) = 0 then (0 : ZMod 4) else 2) = (ConcreteCategory.hom φ) (y : ZMod 2)
        rw [hy1, if_neg one_ne_zero, hv_eq, h2]

private lemma cex_not_comon (d : ComonObj cexA) : False := by
  let ε : cexA ⟶ 𝟙_ (ModuleCat.{0, 0} (ZMod 4)) := @ComonObj.counit _ _ _ cexA d
  let δ : cexA ⟶ cexA ⊗ cexA := @ComonObj.comul _ _ _ cexA d
  have h2_cex : ∀ x : ZMod 2, (2 : ZMod 4) • x = 0 := fun x => by
    rw [smul_z2]
    fin_cases x <;> decide
  have hε0 : ε ▷ cexA = 0 := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
    have h2ε : (2 : ZMod 4) • (ConcreteCategory.hom ε) a = 0 := by
      rw [← map_smul, h2_cex a, map_zero]
    obtain ⟨v, hv_eq⟩ : ∃ v : ZMod 4, (ConcreteCategory.hom ε) a = v := ⟨_, rfl⟩
    rw [hv_eq] at h2ε
    have hv2 : (2 : ZMod 4) * v = 0 := by simpa [smul_eq_mul] using h2ε
    have hvc : v = 0 ∨ v = 2 := by
      fin_cases v
      · left; rfl
      · exfalso; revert hv2; decide
      · right; rfl
      · exfalso; revert hv2; decide
    have hex : ∃ c : ZMod 4, (ConcreteCategory.hom ε) a = (2 : ZMod 4) • c := by
      rw [hv_eq]
      rcases hvc with rfl | rfl
      · exact ⟨0, by rw [smul_zero]⟩
      · exact ⟨1, by rw [smul_eq_mul, mul_one]⟩
    obtain ⟨c, hc⟩ := hex
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
    change (ConcreteCategory.hom ε) a ⊗ₜ[ZMod 4] b = 0
    rw [hc, TensorProduct.smul_tmul, h2_cex b, TensorProduct.tmul_zero]
  have hcounit := d.counit_comul
  change δ ≫ (ε ▷ cexA) = (λ_ cexA).inv at hcounit
  rw [hε0, Limits.comp_zero] at hcounit
  have hid : (0 : cexA ⟶ cexA) = 𝟙 cexA := by
    calc (0 : cexA ⟶ cexA) = (0 : cexA ⟶ 𝟙_ (ModuleCat.{0, 0} (ZMod 4)) ⊗ cexA) ≫ (λ_ cexA).hom := by simp
      _ = (λ_ cexA).inv ≫ (λ_ cexA).hom := by rw [hcounit]
      _ = 𝟙 cexA := (λ_ cexA).inv_hom_id
  have h10 := congrArg (fun f : cexA ⟶ cexA => (ConcreteCategory.hom f) (1 : ZMod 2)) hid
  change (0 : ZMod 2) = 1 at h10
  revert h10
  decide

end Counterexample

theorem OMA.solution : type_of% @OMA.S_mo_383061.main := by
  intro hall
  obtain ⟨d, _⟩ := hall (ModuleCat.{0, 0} (ZMod 4)) cexA cexAlg cexP cex_comm cex_isIso
  exact cex_not_comon d
