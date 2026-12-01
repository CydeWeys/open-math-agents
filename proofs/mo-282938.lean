import OMAStatements.S_mo_282938
import Mathlib

open OMA.S_mo_282938

namespace OMA.P_mo_282938

abbrev G0 : Type := Multiplicative (ZMod 2)
abbrev V : Type := ℕ → ZMod 2 × ZMod 2
abbrev A0 : Type := Multiplicative V

private def swapV (c : ZMod 2) (v : V) : V :=
  if c = 0 then v else fun n => ((v n).2, (v n).1)

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

private lemma swapV_zero (v : V) : swapV 0 v = v := if_pos rfl

private lemma swapV_one (v : V) : swapV 1 v = fun n => ((v n).2, (v n).1) :=
  if_neg (by decide : (1 : ZMod 2) ≠ 0)

private lemma swapV_add (c₁ c₂ : ZMod 2) (v : V) :
    swapV (c₁ + c₂) v = swapV c₁ (swapV c₂ v) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl
  · simp [swapV_zero]
  · simp [swapV_zero, swapV_one]
  · simp [swapV_zero, swapV_one]
  · simp [h11, swapV_zero, swapV_one]

private lemma swapV_vadd (c : ZMod 2) (v₁ v₂ : V) :
    swapV c (v₁ + v₂) = swapV c v₁ + swapV c v₂ := by
  rcases zmod2_cases c with rfl | rfl
  · simp [swapV_zero]
  · simp [swapV_one]; rfl

private lemma swapV_zero_v (c : ZMod 2) : swapV c 0 = 0 := by
  rcases zmod2_cases c with rfl | rfl
  · exact swapV_zero 0
  · rw [swapV_one]; rfl

private lemma swapV_neg (c : ZMod 2) (v : V) : swapV c (-v) = -swapV c v := by
  rcases zmod2_cases c with rfl | rfl
  · simp [swapV_zero]
  · simp only [swapV_one]
    ext n <;> rfl

private structure B0 where
  fst : V
  snd : ZMod 2

private lemma B0.ext {x y : B0} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only at h1 h2
  rw [h1, h2]

private instance : One B0 where one := ⟨0, 0⟩
private instance : Mul B0 where
  mul x y := ⟨x.fst + swapV x.snd y.fst, x.snd + y.snd⟩
private instance : Inv B0 where
  inv x := ⟨swapV x.snd (-x.fst), -x.snd⟩

private lemma zmod2_neg (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private lemma v_add_self (v : V) : v + v = 0 := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  ext n
  · exact h2 (v n).1
  · exact h2 (v n).2

private lemma v_neg (v : V) : -v = v := by
  ext n
  · exact zmod2_neg (v n).1
  · exact zmod2_neg (v n).2

private instance : Group B0 where
  mul_assoc x y z := by
    apply B0.ext
    · change x.fst + swapV x.snd y.fst + swapV (x.snd + y.snd) z.fst =
        x.fst + swapV x.snd (y.fst + swapV y.snd z.fst)
      rw [swapV_vadd, swapV_add, add_assoc]
    · change x.snd + y.snd + z.snd = x.snd + (y.snd + z.snd)
      exact add_assoc _ _ _
  one_mul x := by
    apply B0.ext
    · change 0 + swapV 0 x.fst = x.fst
      rw [zero_add, swapV_zero]
    · change 0 + x.snd = x.snd
      exact zero_add _
  mul_one x := by
    apply B0.ext
    · change x.fst + swapV x.snd 0 = x.fst
      rw [swapV_zero_v, add_zero]
    · change x.snd + 0 = x.snd
      exact add_zero _
  inv_mul_cancel x := by
    apply B0.ext
    · change swapV x.snd (-x.fst) + swapV (-x.snd) x.fst = 0
      rw [zmod2_neg, ← swapV_vadd, neg_add_cancel, swapV_zero_v]
    · change -x.snd + x.snd = 0
      exact neg_add_cancel _

private instance instActA0 : MulDistribMulAction G0 A0 where
  smul g a := Multiplicative.ofAdd (swapV g.toAdd a.toAdd)
  one_smul a := by
    change Multiplicative.ofAdd (swapV 0 a.toAdd) = a
    rw [swapV_zero]
    rfl
  mul_smul g h a := by
    change Multiplicative.ofAdd (swapV (g.toAdd + h.toAdd) a.toAdd) =
      Multiplicative.ofAdd (swapV g.toAdd (swapV h.toAdd a.toAdd))
    rw [swapV_add]
  smul_mul g a₁ a₂ := by
    change Multiplicative.ofAdd (swapV g.toAdd (a₁.toAdd + a₂.toAdd)) =
      Multiplicative.ofAdd (swapV g.toAdd a₁.toAdd + swapV g.toAdd a₂.toAdd)
    rw [swapV_vadd]
  smul_one g := by
    change Multiplicative.ofAdd (swapV g.toAdd 0) = 1
    rw [swapV_zero_v]
    rfl

private instance instActB0 : MulDistribMulAction G0 B0 where
  smul g x := ⟨swapV g.toAdd x.fst, x.snd⟩
  one_smul x := by
    apply B0.ext
    · change swapV 0 x.fst = x.fst
      exact swapV_zero x.fst
    · rfl
  mul_smul g h x := by
    apply B0.ext
    · change swapV (g.toAdd + h.toAdd) x.fst = swapV g.toAdd (swapV h.toAdd x.fst)
      exact swapV_add g.toAdd h.toAdd x.fst
    · rfl
  smul_mul g x y := by
    apply B0.ext
    · change swapV g.toAdd (x.fst + swapV x.snd y.fst) =
        swapV g.toAdd x.fst + swapV x.snd (swapV g.toAdd y.fst)
      rw [swapV_vadd, ← swapV_add, add_comm g.toAdd x.snd, swapV_add]
    · rfl
  smul_one g := by
    apply B0.ext
    · change swapV g.toAdd 0 = 0
      exact swapV_zero_v g.toAdd
    · rfl

private lemma mulB0_eq (x y : B0) : x * y = ⟨x.fst + swapV x.snd y.fst, x.snd + y.snd⟩ := rfl
private lemma invB0_eq (x : B0) : x⁻¹ = ⟨swapV x.snd (-x.fst), -x.snd⟩ := rfl
private lemma smulB0_eq (g : G0) (x : B0) : g • x = ⟨swapV g.toAdd x.fst, x.snd⟩ := rfl

private instance instActC0 : MulDistribMulAction G0 G0 where
  smul _ c := c
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

private def inclAB : A0 →* B0 where
  toFun a := ⟨a.toAdd, 0⟩
  map_one' := rfl
  map_mul' a₁ a₂ := by
    apply B0.ext
    · change a₁.toAdd + a₂.toAdd = a₁.toAdd + swapV 0 a₂.toAdd
      rw [swapV_zero]
    · change (0 : ZMod 2) = 0 + 0
      simp

private def projBC : B0 →* G0 where
  toFun x := Multiplicative.ofAdd x.snd
  map_one' := rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (x.snd + y.snd) =
      Multiplicative.ofAdd x.snd * Multiplicative.ofAdd y.snd
    rw [ofAdd_add]

private lemma cohomologous_equiv {G A : Type} [Group G] [Group A] [MulDistribMulAction G A] :
    Equivalence (Cohomologous G A) where
  refl f := ⟨1, fun g => by simp⟩
  symm {f f'} := fun ⟨a, ha⟩ => ⟨a⁻¹, fun g => by
    have h := ha g
    calc f.1 g = a * (a⁻¹ * f.1 g * g • a) * (g • a)⁻¹ := by group
      _ = a * f'.1 g * (g • a)⁻¹ := by rw [h]
      _ = (a⁻¹)⁻¹ * f'.1 g * g • a⁻¹ := by rw [inv_inv, smul_inv']⟩
  trans {f₁ f₂ f₃} := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ => ⟨a₁ * a₂, fun g => by
    rw [h₂ g, h₁ g, mul_inv_rev, smul_mul']
    group⟩

private lemma h1_A0_finite : Finite (H1 G0 A0) := by
  have hsub : Subsingleton (H1 G0 A0) := by
    let htriv : Z1 G0 A0 := ⟨fun _ => 1, fun g h => by simp⟩
    have htriv_apply : ∀ g : G0, htriv.1 g = 1 := fun _ => rfl
    refine ⟨fun x y => ?_⟩
    obtain ⟨fx, rfl⟩ := Quot.exists_rep x
    obtain ⟨fy, rfl⟩ := Quot.exists_rep y
    have hconn : ∀ f : Z1 G0 A0, Cohomologous G0 A0 htriv f := by
      intro f
      have hf1 : f.1 1 = 1 := by
        have h := f.2 1 1
        simp only [mul_one, one_smul] at h
        exact mul_left_cancel (h.symm.trans (mul_one _).symm)
      let σ : G0 := Multiplicative.ofAdd 1
      have hσσ : σ * σ = 1 := by
        change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = 1
        have h2 : (1 : ZMod 2) + 1 = 0 := rfl
        rw [h2]
        rfl
      have hcoc := f.2 σ σ
      rw [hσσ, hf1] at hcoc
      let v : V := (f.1 σ).toAdd
      have hv_symm : ∀ n : ℕ, (v n).2 = (v n).1 := by
        intro n
        change (1 : A0) = f.1 σ * Multiplicative.ofAdd (swapV 1 v) at hcoc
        have hsum : v + swapV 1 v = 0 := (congrArg Multiplicative.toAdd hcoc).symm
        have hn := congrArg (fun w : V => (w n).1) hsum
        simp only [Pi.add_apply, Prod.fst_add, Pi.zero_apply, Prod.fst_zero, swapV] at hn
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp only [h10, ↓reduceIte] at hn
        have hsum2 : (v n).1 + (v n).2 = 0 := hn
        have hfin2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases hfin2 (v n).1 with h1 | h1 <;> rcases hfin2 (v n).2 with h2 | h2 <;> simp_all
      let a : A0 := Multiplicative.ofAdd (fun n => ((v n).1, 0))
      refine ⟨a, fun g => ?_⟩
      rcases zmod2_cases g.toAdd with hg | hg
      · have hg1 : g = 1 := Multiplicative.toAdd.injective hg
        rw [hg1, hf1, htriv_apply, one_smul, mul_one, inv_mul_cancel]
      · have hgσ : g = σ := Multiplicative.toAdd.injective hg
        rw [hgσ, htriv_apply, mul_one]
        apply Multiplicative.toAdd.injective
        change v = (-fun n => ((v n).1, 0)) + swapV 1 (fun n => ((v n).1, 0))
        rw [v_neg]
        ext n
        · simp [swapV_one]
        · simp [swapV_one, hv_symm n]
    exact (Quot.sound (hconn fx)).symm.trans (Quot.sound (hconn fy))
  infer_instance

private lemma h1_C0_finite : Finite (H1 G0 G0) := by
  have : Finite (Z1 G0 G0) := Subtype.finite
  exact Finite.of_surjective (Quot.mk (Cohomologous G0 G0)) Quot.exists_rep

private def cocycleB0 (k : ℕ) : Z1 G0 B0 where
  val g := if g.toAdd = 0 then ⟨0, 0⟩ else ⟨fun n => if n = k then (1, 1) else (0, 0), 1⟩
  property g h := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases zmod2_cases g.toAdd with hg | hg <;> rcases zmod2_cases h.toAdd with hh | hh
    · have hgh : (g * h).toAdd = 0 := by change g.toAdd + h.toAdd = 0; rw [hg, hh]; rfl
      rw [smulB0_eq, mulB0_eq]
      simp only [hgh, hg, hh, ↓reduceIte, swapV_zero, add_zero]
    · have hgh : (g * h).toAdd = 1 := by change g.toAdd + h.toAdd = 1; rw [hg, hh]; rfl
      rw [smulB0_eq, mulB0_eq]
      simp only [hgh, hg, hh, h10, ↓reduceIte, swapV_zero, zero_add]
    · have hgh : (g * h).toAdd = 1 := by change g.toAdd + h.toAdd = 1; rw [hg, hh]; rfl
      rw [smulB0_eq, mulB0_eq]
      simp only [hgh, hg, hh, h10, ↓reduceIte, swapV_zero_v, add_zero]
    · have hgh : (g * h).toAdd = 0 := by change g.toAdd + h.toAdd = 0; rw [hg, hh]; rfl
      rw [smulB0_eq, mulB0_eq]
      simp only [hgh, hg, hh, h10, ↓reduceIte]
      apply B0.ext
      · dsimp only
        rw [← swapV_add]
        have h20 : (1 : ZMod 2) + 1 = 0 := rfl
        rw [h20, swapV_zero, v_add_self]
      · rfl

private lemma cocycleB0_apply (k : ℕ) (g : G0) :
    (cocycleB0 k).1 g =
      if g.toAdd = 0 then ⟨0, 0⟩ else ⟨fun n => if n = k then (1, 1) else (0, 0), 1⟩ :=
  rfl

private lemma eqvGen_cohomologous {G A : Type} [Group G] [Group A] [MulDistribMulAction G A]
    {f₁ f₂ : Z1 G A} (h : Relation.EqvGen (Cohomologous G A) f₁ f₂) :
    Cohomologous G A f₁ f₂ := by
  induction h with
  | rel _ _ h => exact h
  | refl _ => exact cohomologous_equiv.refl _
  | symm _ _ _ ih => exact cohomologous_equiv.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact cohomologous_equiv.trans ih1 ih2

private lemma h1_B0_infinite : Infinite (H1 G0 B0) := by
  refine Infinite.of_injective (fun k => Quot.mk (Cohomologous G0 B0) (cocycleB0 k)) ?_
  intro j k hjk
  have hcoh : Cohomologous G0 B0 (cocycleB0 j) (cocycleB0 k) :=
    eqvGen_cohomologous (Quot.eq.mp hjk)
  obtain ⟨⟨u, c⟩, huc⟩ := hcoh
  let σ : G0 := Multiplicative.ofAdd 1
  have hσ := huc σ
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hf_k : (cocycleB0 k).1 σ = ⟨fun n => if n = k then (1, 1) else (0, 0), 1⟩ := by
    rw [cocycleB0_apply]
    exact if_neg h10
  have hf_j : (cocycleB0 j).1 σ = ⟨fun n => if n = j then (1, 1) else (0, 0), 1⟩ := by
    rw [cocycleB0_apply]
    exact if_neg h10
  rw [hf_k, hf_j, smulB0_eq, invB0_eq, mulB0_eq, mulB0_eq] at hσ
  have hfst := congrArg B0.fst hσ
  dsimp only at hfst
  have hσ_add : σ.toAdd = 1 := rfl
  rw [hσ_add, zmod2_neg, v_neg, ← swapV_add] at hfst
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have hcancel : ∀ x y : V, (x + y) + x = y := fun x y => by
    rw [add_comm x y, add_assoc, v_add_self, add_zero]
  rw [add_assoc c 1 1, h11, add_zero, hcancel] at hfst
  have hswap_j : swapV c (fun n => if n = j then (1, 1) else (0, 0)) =
      fun n => if n = j then (1, 1) else (0, 0) := by
    rcases zmod2_cases c with rfl | rfl
    · exact swapV_zero _
    · ext n <;> simp [swapV_one] <;> split_ifs <;> rfl
  rw [hswap_j] at hfst
  have hk := congrFun hfst k
  simp only [↓reduceIte] at hk
  by_contra hne
  simp only [Ne.symm hne, ↓reduceIte] at hk
  exact absurd (congrArg Prod.fst hk) (by decide)

end OMA.P_mo_282938

section
open OMA.S_mo_282938 OMA.P_mo_282938

theorem OMA.solution : type_of% @OMA.S_mo_282938.main := by
  refine ⟨G0, inferInstance, inferInstance, A0, B0, G0, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inclAB, projBC, ?_, ?_, ?_, ?_, ?_,
    h1_A0_finite, h1_C0_finite, h1_B0_infinite⟩
  · intro g a
    rfl
  · intro g x
    rfl
  · intro a₁ a₂ h
    apply Multiplicative.toAdd.injective
    exact congrArg B0.fst h
  · ext ⟨v, c⟩
    dsimp only [inclAB, projBC]
    constructor
    · rintro ⟨a, ha⟩
      have hc : c = 0 := (congrArg B0.snd ha).symm
      change Multiplicative.ofAdd c = 1
      rw [hc]
      rfl
    · intro hc
      have hc0 : c = 0 := by
        change Multiplicative.ofAdd c = 1 at hc
        exact Multiplicative.ofAdd.injective hc
      subst hc0
      exact ⟨Multiplicative.ofAdd v, rfl⟩
  · intro c
    exact ⟨⟨0, c.toAdd⟩, rfl⟩

end
