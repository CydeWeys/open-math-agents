import OMAStatements.S_mo_491958
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.Tactic.FinCases

namespace OMA.P_mo_491958

open OMA.S_mo_491958 TensorProduct

section CounterexampleRing

universe u

private abbrev exRing : Type u := ULift.{u} (ZMod 4)

private instance : Nontrivial exRing :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h => by
    have hd : (0 : ZMod 4) = 1 := congrArg ULift.down h
    revert hd; decide⟩⟩

private instance : IsNoetherianRing exRing := by
  classical
  refine ⟨fun I => ?_⟩
  let s : Finset exRing := Finset.univ.filter (· ∈ I)
  refine ⟨s, le_antisymm (Ideal.span_le.mpr fun x hx => ?_) fun x hx => ?_⟩
  · exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  · exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))

private instance : IsLocalRing exRing := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases a with ⟨d⟩
  fin_cases d
  · right
    exact isUnit_one
  · left
    exact isUnit_one
  · right
    refine ⟨⟨⟨3⟩, ⟨3⟩, by ext; decide, by ext; decide⟩, rfl⟩
  · left
    refine ⟨⟨⟨3⟩, ⟨3⟩, by ext; decide, by ext; decide⟩, rfl⟩

private def x0 : exRing.{u} := ULift.up 2

private lemma x0_ne_zero : (x0 : exRing.{u}) ≠ 0 := by
  intro h
  have hd : (2 : ZMod 4) = 0 := congrArg ULift.down h
  revert hd
  decide

private lemma x0_sq : (x0 : exRing.{u}) ^ 2 = 0 := by
  ext
  decide

private lemma maximalIdeal_exRing :
    IsLocalRing.maximalIdeal exRing.{u} = Ideal.span {x0} := by
  ext a
  rw [IsLocalRing.mem_maximalIdeal]
  rcases a with ⟨d⟩
  fin_cases d
  · constructor
    · intro _
      exact Submodule.zero_mem _
    · intro _ hunit
      rcases hunit with ⟨⟨val, inv, hv, _⟩, hval⟩
      have h1 : val.down * inv.down = 1 := congrArg ULift.down hv
      have h2 : val.down = 0 := congrArg ULift.down hval
      rw [h2, zero_mul] at h1
      revert h1; decide
  · constructor
    · intro hunit
      exact absurd isUnit_one hunit
    · intro hmem
      exfalso
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨⟨rd⟩, hr⟩
      have hd : (1 : ZMod 4) = 2 * rd := congrArg ULift.down hr
      fin_cases rd <;> revert hd <;> decide
  · constructor
    · intro _
      exact Ideal.subset_span rfl
    · intro _ hunit
      rcases hunit with ⟨⟨val, inv, hv, _⟩, hval⟩
      have h1 : val.down * inv.down = 1 := congrArg ULift.down hv
      have h2 : val.down = 2 := congrArg ULift.down hval
      rw [h2] at h1
      rcases inv with ⟨id⟩
      fin_cases id <;> revert h1 <;> decide
  · constructor
    · intro hunit
      exfalso
      apply hunit
      exact ⟨⟨⟨3⟩, ⟨3⟩, by ext; decide, by ext; decide⟩, rfl⟩
    · intro hmem
      exfalso
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨⟨rd⟩, hr⟩
      have hd : (3 : ZMod 4) = 2 * rd := congrArg ULift.down hr
      fin_cases rd <;> revert hd <;> decide

end CounterexampleRing

section FlatClosure

universe w

private lemma flat_of_subsingleton {S : Type w} [CommRing S]
    {Z : Type w} [AddCommGroup Z] [Module S Z] [Subsingleton Z] :
    Module.Flat S Z := by
  have e : Z ≃ₗ[S] (Fin 0 → S) :=
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => 0
      left_inv := fun z => Subsingleton.elim 0 z
      right_inv := fun _ => funext fun k => Fin.elim0 k
      map_add' := fun _ _ => funext fun k => Fin.elim0 k
      map_smul' := fun _ _ => funext fun k => Fin.elim0 k }
  exact Module.Flat.of_linearEquiv e

private lemma flat_of_shortExact {S : Type w} [CommRing S]
    {A B C : Type w} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module S A] [Module S B] [Module S C]
    (i : A →ₗ[S] B) (p : B →ₗ[S] C)
    (hi : Function.Injective i) (hex : Function.Exact i p) (hp : Function.Surjective p)
    [Module.Flat S B] [Module.Flat S C] :
    Module.Flat S A := by
  haveI : Module.Injective S (CharacterModule B) :=
    (Module.Flat.iff_characterModule_injective (R := S) (M := B)).mp inferInstance
  haveI : Module.Injective S (CharacterModule C) :=
    (Module.Flat.iff_characterModule_injective (R := S) (M := C)).mp inferInstance
  have hdi_surj : Function.Surjective (CharacterModule.dual (R := S) i) :=
    CharacterModule.dual_surjective_of_injective i hi
  have hdp_inj : Function.Injective (CharacterModule.dual (R := S) p) :=
    CharacterModule.dual_injective_of_surjective p hp
  have hdp_exact : Function.Exact (CharacterModule.dual (R := S) p)
      (CharacterModule.dual (R := S) i) := by
    rw [LinearMap.exact_iff]
    ext φ
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hφ
      let ψ₀ : C → AddCircle (1 : ℚ) := fun c => φ (Function.surjInv hp c)
      have hsub : ∀ b₁ b₂ : B, p b₁ = p b₂ → φ b₁ = φ b₂ := by
        intro b₁ b₂ hpb
        have hker : b₁ - b₂ ∈ LinearMap.ker p := by simp [hpb]
        rw [hex.linearMap_ker_eq] at hker
        rcases hker with ⟨a, ha⟩
        have hia : φ (b₁ - b₂) = 0 := by
          rw [← ha]
          exact congrArg (fun f : CharacterModule A => f a) hφ
        rw [map_sub, sub_eq_zero] at hia
        exact hia
      let ψ : CharacterModule C :=
        AddMonoidHom.mk' ψ₀ fun c₁ c₂ => by
          dsimp [ψ₀]
          have heq : p (Function.surjInv hp (c₁ + c₂)) =
              p (Function.surjInv hp c₁ + Function.surjInv hp c₂) := by
            rw [map_add, Function.surjInv_eq hp, Function.surjInv_eq hp, Function.surjInv_eq hp]
          rw [hsub _ _ heq, map_add]
      refine ⟨ψ, ?_⟩
      ext b
      exact hsub (Function.surjInv hp (p b)) b (Function.surjInv_eq hp (p b))
    · rintro ⟨ψ, rfl⟩
      ext a
      change ψ (p (i a)) = 0
      rw [hex.apply_apply_eq_zero, map_zero]
  obtain ⟨r, hr⟩ := Module.Injective.out (CharacterModule.dual (R := S) p) hdp_inj
    (LinearMap.id (R := S) (M := CharacterModule C))
  have hs_uniq : ∀ φ₁ φ₂ : CharacterModule B,
      CharacterModule.dual (R := S) i φ₁ = CharacterModule.dual (R := S) i φ₂ →
      φ₁ - CharacterModule.dual (R := S) p (r φ₁) =
        φ₂ - CharacterModule.dual (R := S) p (r φ₂) := by
    intro φ₁ φ₂ heq
    have hker : φ₁ - φ₂ ∈ LinearMap.ker (CharacterModule.dual (R := S) i) := by
      rw [LinearMap.mem_ker, map_sub, heq, sub_self]
    rw [hdp_exact.linearMap_ker_eq] at hker
    rcases hker with ⟨ψ, hψ⟩
    have hr_diff : r (φ₁ - φ₂) = ψ := by
      rw [← hψ]
      exact hr ψ
    have hdp_diff : CharacterModule.dual (R := S) p (r φ₁) - CharacterModule.dual (R := S) p (r φ₂) =
        φ₁ - φ₂ := by
      have hr_sub : r φ₁ - r φ₂ = ψ := by
        rw [← map_sub r, hr_diff]
      rw [← map_sub (CharacterModule.dual (R := S) p), hr_sub, hψ]
    rw [sub_eq_sub_iff_add_eq_add]
    calc
      φ₁ + CharacterModule.dual (R := S) p (r φ₂)
        = φ₂ + (φ₁ - φ₂) + CharacterModule.dual (R := S) p (r φ₂) := by abel
      _ = φ₂ + (CharacterModule.dual (R := S) p (r φ₁) - CharacterModule.dual (R := S) p (r φ₂)) +
          CharacterModule.dual (R := S) p (r φ₂) := by rw [hdp_diff]
      _ = φ₂ + CharacterModule.dual (R := S) p (r φ₁) := by abel
  let sFun : CharacterModule A → CharacterModule B := fun a =>
    let y := Function.surjInv hdi_surj a
    y - CharacterModule.dual (R := S) p (r y)
  have hs_prop : ∀ (a : CharacterModule A) (y : CharacterModule B),
      CharacterModule.dual (R := S) i y = a →
      sFun a = y - CharacterModule.dual (R := S) p (r y) := fun a y hy =>
    hs_uniq _ _ ((Function.surjInv_eq hdi_surj a).trans hy.symm)
  let s : CharacterModule A →ₗ[S] CharacterModule B :=
    { toFun := sFun
      map_add' := fun a₁ a₂ => by
        let y₁ := Function.surjInv hdi_surj a₁
        let y₂ := Function.surjInv hdi_surj a₂
        have hy : CharacterModule.dual (R := S) i (y₁ + y₂) = a₁ + a₂ := by
          rw [map_add, Function.surjInv_eq hdi_surj, Function.surjInv_eq hdi_surj]
        rw [hs_prop (a₁ + a₂) (y₁ + y₂) hy]
        dsimp [sFun]
        rw [map_add, map_add]
        abel
      map_smul' := fun c a => by
        let y := Function.surjInv hdi_surj a
        have hy : CharacterModule.dual (R := S) i (c • y) = c • a := by
          rw [map_smul, Function.surjInv_eq hdi_surj]
        rw [hs_prop (c • a) (c • y) hy]
        dsimp [sFun]
        rw [map_smul, map_smul, smul_sub] }
  have hcomp : (CharacterModule.dual (R := S) i).comp s = LinearMap.id := by
    apply LinearMap.ext
    intro a
    change (CharacterModule.dual (R := S) i)
        (Function.surjInv hdi_surj a -
          CharacterModule.dual (R := S) p (r (Function.surjInv hdi_surj a))) = a
    rw [map_sub, hdp_exact.apply_apply_eq_zero, sub_zero, Function.surjInv_eq hdi_surj]
  haveI : Module.Injective S (CharacterModule A) :=
    ⟨fun {X Y} _ _ _ _ f hf g => by
      obtain ⟨h, hh⟩ := Module.Injective.out f hf (s.comp g)
      refine ⟨(CharacterModule.dual (R := S) i).comp h, fun x => ?_⟩
      have hx := hh x
      dsimp at hx ⊢
      rw [hx]
      exact congrArg (fun k => k (g x)) hcomp⟩
  exact (Module.Flat.iff_characterModule_injective (R := S) (M := A)).mpr inferInstance

private def HasFlatRes (S : Type w) [CommRing S] :
    ∀ (n : ℕ) (M : Type w) [AddCommGroup M] [Module S M], Prop
  | 0, M, _, _ => Module.Flat S M
  | n + 1, M, _, _ =>
      ∃ (F : Type w) (_ : AddCommGroup F) (_ : Module S F)
        (K : Type w) (_ : AddCommGroup K) (_ : Module S K)
        (i : K →ₗ[S] F) (p : F →ₗ[S] M),
        Module.Flat S F ∧ Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p ∧
          HasFlatRes S n K

private lemma flat_prod {S A B : Type w} [CommRing S] [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] [Module.Flat S A] [Module.Flat S B] :
    Module.Flat S (A × B) := by
  haveI : Module.Injective S (CharacterModule A) :=
    (Module.Flat.iff_characterModule_injective (R := S) (M := A)).mp inferInstance
  haveI : Module.Injective S (CharacterModule B) :=
    (Module.Flat.iff_characterModule_injective (R := S) (M := B)).mp inferInstance
  let e : CharacterModule (A × B) ≃ₗ[S] CharacterModule A × CharacterModule B :=
    { toFun := fun φ =>
        (CharacterModule.dual (R := S) (LinearMap.inl S A B) φ,
         CharacterModule.dual (R := S) (LinearMap.inr S A B) φ)
      invFun := fun ⟨α, β⟩ =>
        CharacterModule.dual (R := S) (LinearMap.fst S A B) α +
          CharacterModule.dual (R := S) (LinearMap.snd S A B) β
      left_inv := fun φ => by
        ext ⟨a, b⟩
        change φ (a, 0) + φ (0, b) = φ (a, b)
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      right_inv := fun ⟨α, β⟩ => by
        ext a
        · change α a + β 0 = α a
          rw [map_zero, add_zero]
        · change α 0 + β a = β a
          rw [map_zero, zero_add]
      map_add' := fun _ _ => by ext <;> rfl
      map_smul' := fun _ _ => Prod.ext (by ext a; simp) (by ext b; simp) }
  haveI : Module.Injective S (CharacterModule A × CharacterModule B) :=
    ⟨fun {X Y} _ _ _ _ f hf g => by
      obtain ⟨h1, hh1⟩ := Module.Injective.out f hf ((LinearMap.fst S _ _).comp g)
      obtain ⟨h2, hh2⟩ := Module.Injective.out f hf ((LinearMap.snd S _ _).comp g)
      refine ⟨h1.prod h2, fun x => Prod.ext ?_ ?_⟩
      · exact hh1 x
      · exact hh2 x⟩
  haveI : Module.Injective S (CharacterModule (A × B)) :=
    ⟨fun {X Y} _ _ _ _ f hf g => by
      obtain ⟨h, hh⟩ := Module.Injective.out f hf (e.toLinearMap.comp g)
      refine ⟨e.symm.toLinearMap.comp h, fun x => e.injective ?_⟩
      simpa using hh x⟩
  exact (Module.Flat.iff_characterModule_injective (R := S) (M := A × B)).mpr inferInstance

private lemma hasFlatRes_prod_self {S : Type w} [CommRing S] :
    ∀ (n : ℕ) {K : Type w} [AddCommGroup K] [Module S K],
      HasFlatRes S n K → HasFlatRes S n (S × K)
  | 0, K, _, _, hK => by
    letI : Module.Flat S K := hK
    change Module.Flat S (S × K)
    exact flat_prod
  | n + 1, K, _, _, ⟨F, _, _, K', _, _, i, p, hF, hi, hex, hp, hK'⟩ => by
    letI : Module.Flat S F := hF
    refine ⟨S × F, inferInstance, inferInstance, K', inferInstance, inferInstance,
      (LinearMap.inr S S F).comp i, LinearMap.prodMap LinearMap.id p,
      flat_prod, (LinearMap.inr_injective (R := S) (M := S) (M₂ := F)).comp hi,
      ?_, Function.Surjective.prodMap Function.surjective_id hp, hK'⟩
    rw [LinearMap.exact_iff]
    ext ⟨s, y⟩
    simp only [LinearMap.mem_ker, LinearMap.prodMap_apply, LinearMap.id_apply, Prod.mk_eq_zero,
      LinearMap.mem_range, LinearMap.comp_apply, LinearMap.inr_apply]
    constructor
    · rintro ⟨rfl, hpy⟩
      have hky : y ∈ LinearMap.ker p := hpy
      rw [hex.linearMap_ker_eq] at hky
      rcases hky with ⟨k, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, hxy⟩
      have hs := congrArg Prod.fst hxy
      have hy := congrArg Prod.snd hxy
      dsimp at hs hy
      rw [← hs, ← hy]
      exact ⟨rfl, hex.apply_apply_eq_zero k⟩

private lemma hasFlatRes_kernel_of_flat_cokernel {S : Type w} [CommRing S] :
    ∀ (n : ℕ) {A B F : Type w} [AddCommGroup A] [Module S A]
      [AddCommGroup B] [Module S B] [AddCommGroup F] [Module S F]
      (α : A →ₗ[S] B) (g : B →ₗ[S] F),
      Module.Flat S F → Function.Injective α → Function.Exact α g → Function.Surjective g →
      HasFlatRes S n B → HasFlatRes S n A
  | 0, A, B, F, _, _, _, _, _, _, α, g, hF, hα, hex, hg, hB => by
    letI : Module.Flat S F := hF
    letI : Module.Flat S B := hB
    exact flat_of_shortExact α g hα hex hg
  | n + 1, A, B, F, _, _, _, _, _, _, α, g, hF, hα, hex, hg,
      ⟨G, _, _, K', _, _, d, q, hG, hd, hex_dq, hq, hK'⟩ => by
    letI : Module.Flat S F := hF
    letI : Module.Flat S G := hG
    let gq : G →ₗ[S] F := g.comp q
    have hgq_surj : Function.Surjective gq := hg.comp hq
    let P := LinearMap.ker gq
    have hP_flat : Module.Flat S P :=
      flat_of_shortExact P.subtype gq P.subtype_injective (LinearMap.exact_subtype_ker_map gq)
        hgq_surj
    let eα : A ≃ₗ[S] LinearMap.range α := LinearEquiv.ofInjective α hα
    let qP : P →ₗ[S] A :=
      eα.symm.toLinearMap.comp
        (LinearMap.codRestrict (LinearMap.range α) (q.comp P.subtype) fun x => by
          rw [← hex.linearMap_ker_eq]
          exact x.2)
    have hqP_surj : Function.Surjective qP := by
      intro a
      obtain ⟨x, hx⟩ := hq (α a)
      have hxP : x ∈ P := by
        show g (q x) = 0
        rw [hx]
        exact hex.apply_apply_eq_zero a
      refine ⟨⟨x, hxP⟩, ?_⟩
      apply eα.injective
      apply Subtype.ext
      simpa [qP, eα] using hx
    let dP : K' →ₗ[S] P :=
      LinearMap.codRestrict P d fun k => by
        show g (q (d k)) = 0
        rw [hex_dq.apply_apply_eq_zero, map_zero]
    have hdP_inj : Function.Injective dP := fun k₁ k₂ h => hd (congrArg Subtype.val h)
    have hex_dP : Function.Exact dP qP := by
      rw [LinearMap.exact_iff]
      ext x
      simp only [LinearMap.mem_ker, LinearMap.mem_range, qP, dP, LinearMap.comp_apply,
        LinearEquiv.coe_coe, map_eq_zero_iff _ eα.symm.injective, Subtype.ext_iff,
        LinearMap.codRestrict_apply, Submodule.coe_subtype, Submodule.coe_zero]
      constructor
      · intro hqx
        have hxker : x.1 ∈ LinearMap.ker q := hqx
        rw [hex_dq.linearMap_ker_eq] at hxker
        rcases hxker with ⟨k, hk⟩
        exact ⟨k, hk⟩
      · rintro ⟨k, hk⟩
        rw [← hk]
        exact hex_dq.apply_apply_eq_zero k
    exact ⟨P, inferInstance, inferInstance, K', inferInstance, inferInstance,
      dP, qP, hP_flat, hdP_inj, hex_dP, hqP_surj, hK'⟩

private lemma hasFlatRes_range {S : Type w} [CommRing S]
    (C : ChainComplex (ModuleCat.{w} S) ℕ)
    (hex : ∀ i : ℕ, Function.Exact (C.d (i + 2) (i + 1)).hom (C.d (i + 1) i).hom)
    (hflat : ∀ i : ℕ, Module.Flat S (C.X i))
    {n : ℕ} (hn : ∀ i : ℕ, n < i → CategoryTheory.Limits.IsZero (C.X i)) :
    ∀ (m k : ℕ), n < k + m + 1 → HasFlatRes S m (LinearMap.range (C.d (k + 1) k).hom) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hzero : CategoryTheory.Limits.IsZero (C.X (k + 1)) := hn (k + 1) hk
    haveI : Subsingleton (C.X (k + 1)) := by
      rw [CategoryTheory.Limits.IsZero.iff_id_eq_zero] at hzero
      refine ⟨fun x y => ?_⟩
      have hx : x = 0 := congrArg (fun f : C.X (k + 1) ⟶ C.X (k + 1) => f.hom x) hzero
      have hy : y = 0 := congrArg (fun f : C.X (k + 1) ⟶ C.X (k + 1) => f.hom y) hzero
      exact hx.trans hy.symm
    haveI : Subsingleton (LinearMap.range (C.d (k + 1) k).hom) :=
      ⟨fun ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ => by rw [Subsingleton.elim x y]⟩
    exact flat_of_subsingleton
  | succ m ih =>
    intro k hk
    have hK : HasFlatRes S m (LinearMap.range (C.d (k + 2) (k + 1)).hom) := ih (k + 1) (by omega)
    let K := LinearMap.range (C.d (k + 2) (k + 1)).hom
    let M := LinearMap.range (C.d (k + 1) k).hom
    let p : C.X (k + 1) →ₗ[S] M := (C.d (k + 1) k).hom.rangeRestrict
    have hp : Function.Surjective p := LinearMap.surjective_rangeRestrict _
    have hex_km : Function.Exact K.subtype p := by
      rw [LinearMap.exact_iff]
      ext x
      simp only [LinearMap.mem_ker, Submodule.range_subtype, p]
      constructor
      · intro hx
        have hx' : x ∈ LinearMap.ker (C.d (k + 1) k).hom := by
          simpa [Subtype.ext_iff] using hx
        rw [(hex k).linearMap_ker_eq] at hx'
        exact hx'
      · intro hx
        dsimp only [K] at hx
        have hx' : x ∈ LinearMap.ker (C.d (k + 1) k).hom := by
          rw [(hex k).linearMap_ker_eq]
          exact hx
        exact Subtype.ext hx'
    exact ⟨C.X (k + 1), inferInstance, inferInstance, K, inferInstance, inferInstance,
      K.subtype, p, hflat (k + 1), K.subtype_injective, hex_km, hp, hK⟩

private lemma hasFlatRes_of_hasFiniteFlatDimension {S : Type w} [CommRing S]
    {M : Type w} [AddCommGroup M] [Module S M] (hffd : HasFiniteFlatDimension S M) :
    ∃ n : ℕ, HasFlatRes S n M := by
  rcases hffd with ⟨C, ε, n, hε_surj, hε_ex, hex, hflat, hn⟩
  have hR0 : HasFlatRes S n (LinearMap.range (C.d 1 0).hom) :=
    hasFlatRes_range C hex hflat hn n 0 (by omega)
  refine ⟨n + 1, C.X 0, inferInstance, inferInstance,
    LinearMap.range (C.d 1 0).hom, inferInstance, inferInstance,
    (LinearMap.range (C.d 1 0).hom).subtype, ε,
    hflat 0, Submodule.subtype_injective _, ?_, hε_surj, hR0⟩
  rw [LinearMap.exact_iff]
  ext x
  simp only [LinearMap.mem_ker, Submodule.range_subtype]
  exact hε_ex.linearMap_ker_eq.symm ▸ Iff.rfl

private lemma no_hasFlatRes_of_ses_field {S : Type w} [CommRing S]
    {xS : S} (hxS_ne : xS ≠ 0) (hxS_sq : xS ^ 2 = 0)
    (h1_ne : (1 : S ⧸ Ideal.span {xS}) ≠ 0)
    (hinv : ∀ a : S ⧸ Ideal.span {xS}, a ≠ 0 → ∃ b : S ⧸ Ideal.span {xS}, b * a = 1) :
    ∀ n : ℕ, ¬ HasFlatRes S n (S ⧸ Ideal.span {xS}) := by
  let mS : Ideal S := Ideal.span {xS}
  let M := S ⧸ mS
  let π : S →ₗ[S] M := mS.mkQ
  have hπ_surj : Function.Surjective π := Submodule.mkQ_surjective mS
  let mulX : S →ₗ[S] S := LinearMap.mul S S xS
  have hvan : mS ≤ LinearMap.ker mulX := by
    intro s hs
    rw [Ideal.mem_span_singleton] at hs
    rcases hs with ⟨t, rfl⟩
    change xS * (xS * t) = 0
    calc
      xS * (xS * t) = xS ^ 2 * t := by ring
      _ = 0 := by rw [hxS_sq, zero_mul]
  let μ : M →ₗ[S] S := Submodule.liftQ mS mulX hvan
  have hμ_apply : ∀ s : S, μ (mS.mkQ s) = xS * s := fun _ => rfl
  have hμ_inj : Function.Injective μ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    obtain ⟨b, hba⟩ := hinv a hne
    obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective mS a
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective mS b
    have hdiff : t * s - 1 ∈ mS := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change mS.mkQ t * mS.mkQ s - 1 = 0
      rw [hba, sub_self]
    rw [Ideal.mem_span_singleton] at hdiff
    rcases hdiff with ⟨u, hu⟩
    have hmul : xS * (t * s - 1) = xS * (xS * u) := congrArg (xS * ·) hu
    have hxs0 : xS * s = 0 := ha
    have : xS = 0 := by
      calc
        xS = t * (xS * s) - xS * (t * s - 1) := by ring
        _ = t * 0 - xS * (xS * u) := by rw [hxs0, hmul]
        _ = - (xS ^ 2 * u) := by ring
        _ = 0 := by rw [hxS_sq]; ring
    exact hxS_ne this
  have hex_μπ : Function.Exact μ π := by
    rw [LinearMap.exact_iff]
    ext s
    change π s = 0 ↔ ∃ a : M, μ a = s
    change mS.mkQ s = 0 ↔ ∃ a : M, μ a = s
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hs
      rw [Ideal.mem_span_singleton] at hs
      rcases hs with ⟨t, rfl⟩
      exact ⟨mS.mkQ t, hμ_apply t⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective mS a
      rw [hμ_apply t]
      exact Ideal.mem_span_singleton.mpr ⟨t, rfl⟩
  intro n
  induction n with
  | zero =>
    intro hflat
    letI : Module.Flat S M := hflat
    have hten_inj := Module.Flat.lTensor_preserves_injective_linearMap (M := M) μ hμ_inj
    have hval : (μ.lTensor M) ((1 : M) ⊗ₜ[S] (1 : M)) = 0 := by
      rw [LinearMap.lTensor_tmul]
      have hμ1 : μ (1 : M) = xS := by
        change μ (mS.mkQ 1) = xS
        rw [hμ_apply, mul_one]
      have hmove : (1 : M) ⊗ₜ[S] (xS • (1 : S)) = (xS • (1 : M)) ⊗ₜ[S] (1 : S) := by
        simp [TensorProduct.smul_tmul]
      rw [hμ1, show xS = xS • (1 : S) from ((smul_eq_mul xS 1).trans (mul_one xS)).symm, hmove]
      have hsmul0 : xS • (1 : M) = 0 := by
        change mS.mkQ (xS * 1) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Ideal.mem_span_singleton.mpr ⟨1, by ring⟩
      rw [hsmul0, zero_tmul]
    have h11 : (1 : M) ⊗ₜ[S] (1 : M) = 0 := hten_inj (hval.trans (map_zero _).symm)
    let φ : M ⊗[S] M →ₗ[S] M := LinearMap.mul' S M
    have h10 : (1 : M) = 0 := by
      calc
        (1 : M) = φ ((1 : M) ⊗ₜ[S] (1 : M)) := by simp [φ]
        _ = φ 0 := by rw [h11]
        _ = 0 := map_zero φ
    exact h1_ne h10
  | succ n ih =>
    rintro ⟨F, _, _, K, _, _, i, p, hF, hi, hex_ip, hp, hK⟩
    letI : Module.Flat S F := hF
    obtain ⟨e0, he0⟩ := hp (π 1)
    let f : S →ₗ[S] F := LinearMap.toSpanSingleton S F e0
    have hpf : ∀ s : S, p (f s) = π s := by
      intro s
      simp [f, he0, ← map_smul]
    let ei : K ≃ₗ[S] LinearMap.range i := LinearEquiv.ofInjective i hi
    let β : M →ₗ[S] K :=
      - ei.symm.toLinearMap.comp
          (LinearMap.codRestrict (LinearMap.range i) (f.comp μ) fun m => by
            rw [← hex_ip.linearMap_ker_eq]
            show p (f (μ m)) = 0
            rw [hpf]
            exact hex_μπ.apply_apply_eq_zero m)
    have hiβ : ∀ m : M, i (β m) = - f (μ m) := by
      intro m
      simp only [β, LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_neg]
      congr 1
      exact congrArg Subtype.val (ei.apply_symm_apply _)
    let α : M →ₗ[S] S × K := μ.prod β
    let g : S × K →ₗ[S] F := f.coprod i
    have hα_inj : Function.Injective α := fun m₁ m₂ h => hμ_inj (congrArg Prod.fst h)
    have hg_surj : Function.Surjective g := by
      intro y
      obtain ⟨s, hs⟩ := hπ_surj (p y)
      have hyker : y - f s ∈ LinearMap.ker p := by
        simp [hpf, hs]
      rw [hex_ip.linearMap_ker_eq] at hyker
      rcases hyker with ⟨k, hk⟩
      refine ⟨(s, k), ?_⟩
      change f s + i k = y
      rw [hk]
      abel
    have hex_αg : Function.Exact α g := by
      rw [LinearMap.exact_iff]
      ext ⟨s, k⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range, g, α, LinearMap.coprod_apply,
        LinearMap.prod_apply]
      constructor
      · intro hsk
        have hps : π s = 0 := by
          have := congrArg p hsk
          rw [map_add, hpf, hex_ip.apply_apply_eq_zero, add_zero, map_zero] at this
          exact this
        have hsker : s ∈ LinearMap.ker π := hps
        rw [hex_μπ.linearMap_ker_eq] at hsker
        rcases hsker with ⟨m, hm⟩
        refine ⟨m, Prod.ext hm ?_⟩
        apply hi
        change i (β m) = i k
        rw [hiβ, hm]
        exact (eq_neg_of_add_eq_zero_right hsk).symm
      · rintro ⟨m, hmk⟩
        have hm1 := congrArg Prod.fst hmk
        have hm2 := congrArg Prod.snd hmk
        dsimp at hm1 hm2
        rw [← hm1, ← hm2, hiβ, add_neg_cancel]
    have hSK : HasFlatRes S n (S × K) := hasFlatRes_prod_self n hK
    have hM : HasFlatRes S n M := hasFlatRes_kernel_of_flat_cokernel n α g hF hα_inj hex_αg hg_surj hSK
    exact ih hM

end FlatClosure

private lemma not_main : ¬ (type_of% @OMA.S_mo_491958.main) := by
  intro hmain
  obtain ⟨S, _, _, hinj, hmS_ne, _, ⟨e⟩, hffd⟩ := hmain (exRing.{_})
  let xS : S := algebraMap (exRing.{_}) S x0
  have hxS_ne : xS ≠ 0 := fun h => x0_ne_zero (hinj (h.trans (map_zero _).symm))
  have hxS_sq : xS ^ 2 = 0 := by
    dsimp [xS]
    rw [← map_pow, x0_sq, map_zero]
  have hmS_eq : (IsLocalRing.maximalIdeal (exRing.{_})).map (algebraMap (exRing.{_}) S) =
      Ideal.span {xS} := by
    rw [maximalIdeal_exRing, Ideal.map_span]
    simp [xS]
  rw [hmS_eq] at e hffd
  have h1_ne : (1 : S ⧸ Ideal.span {xS}) ≠ 0 := by
    intro h
    have he := congrArg e h
    rw [map_one, map_zero] at he
    exact one_ne_zero he
  have hinv : ∀ a : S ⧸ Ideal.span {xS}, a ≠ 0 → ∃ b : S ⧸ Ideal.span {xS}, b * a = 1 := by
    intro a ha
    have hea : e a ≠ 0 := fun h => ha (e.injective (h.trans (map_zero e).symm))
    refine ⟨e.symm (e a)⁻¹, e.injective ?_⟩
    rw [map_mul, e.apply_symm_apply, inv_mul_cancel₀ hea, map_one]
  obtain ⟨n, hn⟩ := hasFlatRes_of_hasFiniteFlatDimension hffd
  exact no_hasFlatRes_of_ses_field hxS_ne hxS_sq h1_ne hinv n hn

end OMA.P_mo_491958

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491958.main) :=
  OMA.P_mo_491958.not_main
