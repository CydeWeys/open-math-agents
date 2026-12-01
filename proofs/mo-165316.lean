import OMAStatements.S_mo_165316
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Group.TypeTags.Basic

open scoped commutatorElement

private abbrev SL23 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · left; rfl
  · right; left; rfl
  · right; right; rfl

private def M0 : Subgroup SL23 where
  carrier := {A | A.1 1 0 = 0}
  mul_mem' {A B} hA hB := by
    change (A.1 * B.1) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
    ring
  one_mem' := by decide
  inv_mem' {A} hA := by
    change A.1 1 0 = 0 at hA
    change (A⁻¹).1 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [hA]

private lemma M0_comm : IsMulCommutative M0 := by
  refine ⟨⟨fun ⟨A, hA⟩ ⟨B, hB⟩ => ?_⟩⟩
  ext i j
  have hdiag : ∀ X : SL23, X.1 1 0 = 0 → X.1 0 0 = X.1 1 1 := by
    intro X hX
    have hd := X.2
    rw [Matrix.det_fin_two, hX, mul_zero, sub_zero] at hd
    rcases zmod3_cases (X.1 0 0) with h0 | h1 | h2 <;>
      rcases zmod3_cases (X.1 1 1) with k0 | k1 | k2 <;>
      simp_all
  change A.1 1 0 = 0 at hA
  change B.1 1 0 = 0 at hB
  have hA0 : A.1 0 0 = A.1 1 1 := hdiag A hA
  have hB0 : B.1 0 0 = B.1 1 1 := hdiag B hB
  change (A.1 * B.1) i j = (B.1 * A.1) i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB, hA0, hB0] <;> ring

private def S_mat : SL23 := ⟨!![0, 2; 1, 0], by decide⟩

private lemma exists_M0_conj_S (g : SL23) (hg : g ∉ M0) :
    ∃ u₁ ∈ M0, ∃ u₂ ∈ M0, u₁ * g * u₂ = S_mat := by
  have hc : g.1 1 0 ≠ 0 := hg
  have hc_sq : g.1 1 0 * g.1 1 0 = 1 := by
    rcases zmod3_cases (g.1 1 0) with h0 | h1 | h2
    · exact (hc h0).elim
    · rw [h1]; decide
    · rw [h2]; decide
  let c := g.1 1 0
  let u₁ : SL23 := ⟨!![c, -g.1 0 0; 0, c], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    exact hc_sq⟩
  let u₂ : SL23 := ⟨!![1, -c * g.1 1 1; 0, 1], by
    rw [Matrix.det_fin_two]
    simp⟩
  have hu₁ : u₁ ∈ M0 := rfl
  have hu₂ : u₂ ∈ M0 := rfl
  refine ⟨u₁, hu₁, u₂, hu₂, ?_⟩
  ext i j
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * c = 1 := by
    have hd := g.2
    rw [Matrix.det_fin_two] at hd
    exact hd
  fin_cases i <;> fin_cases j
  · change ((u₁.1 * g.1) * u₂.1) 0 0 = S_mat.1 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, u₁, u₂, S_mat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · change ((u₁.1 * g.1) * u₂.1) 0 1 = S_mat.1 0 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, u₁, u₂, S_mat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcalc : (c * g.1 0 0 + -g.1 0 0 * c) * (-c * g.1 1 1) +
        (c * g.1 0 1 + -g.1 0 0 * g.1 1 1) * 1 = -(g.1 0 0 * g.1 1 1 - g.1 0 1 * c) := by ring
    rw [hcalc, hdet]
    decide
  · change ((u₁.1 * g.1) * u₂.1) 1 0 = S_mat.1 1 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, u₁, u₂, S_mat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simpa [c, zero_mul, add_zero, mul_one, zero_add] using hc_sq
  · change ((u₁.1 * g.1) * u₂.1) 1 1 = S_mat.1 1 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, u₁, u₂, S_mat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcalc : (0 * g.1 0 0 + c * c) * (-c * g.1 1 1) + (0 * g.1 0 1 + c * g.1 1 1) * 1 =
        (1 - c * c) * (c * g.1 1 1) := by ring
    rw [hcalc, hc_sq]
    ring

private lemma M0_coatom : IsCoatom M0 := by
  refine ⟨?_, fun K hK => ?_⟩
  · intro htop
    have hS : S_mat ∈ M0 := htop ▸ Subgroup.mem_top S_mat
    change S_mat.1 1 0 = 0 at hS
    revert hS
    decide
  · rw [SetLike.lt_iff_le_and_exists] at hK
    rcases hK with ⟨hMK, g, hgK, hgM⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, hS_eq⟩ := exists_M0_conj_S g hgM
    have hSK : S_mat ∈ K := by
      rw [← hS_eq]
      exact K.mul_mem (K.mul_mem (hMK hu₁) hgK) (hMK hu₂)
    rw [eq_top_iff]
    intro h _
    by_cases hh : h ∈ M0
    · exact hMK hh
    · obtain ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩ := exists_M0_conj_S h hh
      have h' : h = v₁⁻¹ * S_mat * v₂⁻¹ := by
        rw [← hv_eq]
        group
      rw [h']
      exact K.mul_mem (K.mul_mem (K.inv_mem (hMK hv₁)) hSK) (K.inv_mem (hMK hv₂))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165316.main) := by
  intro hmain
  let G := ULift (SL23 × Multiplicative ℤ)
  let π : G →* SL23 := (MonoidHom.fst SL23 (Multiplicative ℤ)).comp MulEquiv.ulift.toMonoidHom
  have hπ_surj : Function.Surjective π := fun x => ⟨ULift.up (x, 1), rfl⟩
  let M : Subgroup G := M0.comap π
  have hM_coatom : IsCoatom M := by
    refine ⟨?_, fun K hK => ?_⟩
    · intro htop
      have hS : ULift.up (S_mat, (1 : Multiplicative ℤ)) ∈ M := htop ▸ Subgroup.mem_top _
      change S_mat.1 1 0 = 0 at hS
      revert hS
      decide
    · rw [SetLike.lt_iff_le_and_exists] at hK
      rcases hK with ⟨hMK, x, hxK, hxM⟩
      have hmap_gt : M0 < K.map π := by
        rw [SetLike.lt_iff_le_and_exists]
        refine ⟨?_, π x, ⟨x, hxK, rfl⟩, hxM⟩
        intro y hy
        rcases hπ_surj y with ⟨z, rfl⟩
        exact ⟨z, hMK hy, rfl⟩
      have hmap_top : K.map π = ⊤ := M0_coatom.2 (K.map π) hmap_gt
      rw [eq_top_iff]
      intro y _
      have hy_map : π y ∈ K.map π := hmap_top ▸ Subgroup.mem_top _
      rcases hy_map with ⟨z, hzK, hzy⟩
      have hdiff : z⁻¹ * y ∈ M := by
        change π (z⁻¹ * y) ∈ M0
        rw [map_mul, map_inv, hzy, inv_mul_cancel]
        exact M0.one_mem
      have hzy' : y = z * (z⁻¹ * y) := (mul_inv_cancel_left z y).symm
      rw [hzy']
      exact K.mul_mem hzK (hMK hdiff)
  have hM_comm : IsMulCommutative M := by
    refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩⟩
    have h1 : x.down.1 * y.down.1 = y.down.1 * x.down.1 := by
      have hcomm := M0_comm.is_comm.comm ⟨x.down.1, hx⟩ ⟨y.down.1, hy⟩
      exact congr_arg Subtype.val hcomm
    have h2 : x.down.2 * y.down.2 = y.down.2 * x.down.2 := mul_comm _ _
    exact Subtype.ext (ULift.ext _ _ (Prod.ext h1 h2))
  have hres := hmain G ⟨M, hM_coatom, hM_comm⟩
  rcases hres with ⟨_, hder2⟩
  let a₀ : SL23 := ⟨!![0, 1; 2, 0], by decide⟩
  let b₀ : SL23 := ⟨!![0, 1; 2, 1], by decide⟩
  let c₀ : SL23 := ⟨!![0, 1; 2, 0], by decide⟩
  let d₀ : SL23 := ⟨!![0, 1; 2, 2], by decide⟩
  let a : G := ULift.up (a₀, (1 : Multiplicative ℤ))
  let b : G := ULift.up (b₀, (1 : Multiplicative ℤ))
  let c : G := ULift.up (c₀, (1 : Multiplicative ℤ))
  let d : G := ULift.up (d₀, (1 : Multiplicative ℤ))
  have hab : ⁅a, b⁆ ∈ derivedSeries G 1 := by
    rw [derivedSeries_one]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  have hcd : ⁅c, d⁆ ∈ derivedSeries G 1 := by
    rw [derivedSeries_one]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top c) (Subgroup.mem_top d)
  have hnest : ⁅⁅a, b⁆, ⁅c, d⁆⁆ ∈ derivedSeries G 2 := by
    rw [derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator hab hcd
  rw [hder2, Subgroup.mem_bot] at hnest
  have hfirst : (π ⁅⁅a, b⁆, ⁅c, d⁆⁆) = 1 := by rw [hnest, map_one]
  have hne : (π ⁅⁅a, b⁆, ⁅c, d⁆⁆) ≠ 1 := by
    simp only [π, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_commutatorElement,
      MonoidHom.coe_fst, a, b, c, d]
    change ⁅⁅a₀, b₀⁆, ⁅c₀, d₀⁆⁆ ≠ 1
    decide
  exact hne hfirst
