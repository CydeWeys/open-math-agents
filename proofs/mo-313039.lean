import OMAStatements.S_mo_313039

open Coalgebra TensorProduct WithConv Cardinal

namespace Solution_mo_313039

section CoalgebraDef

structure X (k ι : Type) [Zero k] : Type where
  fst : k
  snd : ι →₀ k

lemma X.ext {k ι : Type} [Zero k] {x y : X k ι} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := by
  cases x; cases y; subst h1; subst h2; rfl

variable (k : Type) [Field k] (ι : Type)

instance : Zero (X k ι) := ⟨⟨0, 0⟩⟩
noncomputable instance : Add (X k ι) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
noncomputable instance : Neg (X k ι) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
noncomputable instance : SMul k (X k ι) := ⟨fun r x => ⟨r * x.fst, r • x.snd⟩⟩

@[simp] lemma zero_fst : (0 : X k ι).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : X k ι).snd = 0 := rfl
@[simp] lemma add_fst (x y : X k ι) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma add_snd (x y : X k ι) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma neg_fst (x : X k ι) : (-x).fst = -x.fst := rfl
@[simp] lemma neg_snd (x : X k ι) : (-x).snd = -x.snd := rfl
@[simp] lemma smul_fst (r : k) (x : X k ι) : (r • x).fst = r * x.fst := rfl
@[simp] lemma smul_snd (r : k) (x : X k ι) : (r • x).snd = r • x.snd := rfl

noncomputable instance : AddCommGroup (X k ι) where
  add_assoc x y z := by apply X.ext <;> simp [add_assoc]
  zero_add x := by apply X.ext <;> simp
  add_zero x := by apply X.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply X.ext <;> simp
  add_comm x y := by apply X.ext <;> simp [add_comm]

noncomputable instance : Module k (X k ι) where
  one_smul x := by apply X.ext <;> simp
  mul_smul r s x := by apply X.ext <;> simp [mul_assoc, mul_smul]
  smul_zero r := by apply X.ext <;> simp
  smul_add r x y := by apply X.ext <;> simp [mul_add, smul_add]
  add_smul r s x := by apply X.ext <;> simp [add_mul, add_smul]
  zero_smul x := by apply X.ext <;> simp

@[simp] lemma mk_zero_zero : (⟨0, 0⟩ : X k ι) = 0 := rfl
@[simp] lemma mk_add (a b : k) (v w : ι →₀ k) :
    (⟨a, v⟩ : X k ι) + ⟨b, w⟩ = ⟨a + b, v + w⟩ := rfl
@[simp] lemma smul_mk (r a : k) (v : ι →₀ k) :
    r • (⟨a, v⟩ : X k ι) = ⟨r * a, r • v⟩ := rfl

def toProd : X k ι ≃ₗ[k] k × (ι →₀ k) where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fstX : X k ι →ₗ[k] k where
  toFun x := x.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sndX : X k ι →ₗ[k] (ι →₀ k) where
  toFun x := x.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inlX : k →ₗ[k] X k ι where
  toFun a := ⟨a, 0⟩
  map_add' a b := by rw [mk_add, add_zero]
  map_smul' r a := by rw [smul_mk, smul_zero]; rfl

def inrX : (ι →₀ k) →ₗ[k] X k ι where
  toFun v := ⟨0, v⟩
  map_add' v w := by rw [mk_add, zero_add]
  map_smul' r v := by rw [smul_mk, mul_zero]; rfl

@[simp] lemma fstX_mk (a : k) (v : ι →₀ k) : fstX k ι ⟨a, v⟩ = a := rfl
@[simp] lemma sndX_mk (a : k) (v : ι →₀ k) : sndX k ι ⟨a, v⟩ = v := rfl
@[simp] lemma inlX_apply (a : k) : inlX k ι a = ⟨a, 0⟩ := rfl
@[simp] lemma inrX_apply (v : ι →₀ k) : inrX k ι v = ⟨0, v⟩ := rfl

noncomputable def comulX : X k ι →ₗ[k] X k ι ⊗[k] X k ι :=
  ((TensorProduct.mk k (X k ι) (X k ι)).flip ⟨1, 0⟩) ∘ₗ inlX k ι ∘ₗ fstX k ι +
    ((TensorProduct.mk k (X k ι) (X k ι)) ⟨1, 0⟩) ∘ₗ inrX k ι ∘ₗ sndX k ι +
    ((TensorProduct.mk k (X k ι) (X k ι)).flip ⟨1, 0⟩) ∘ₗ inrX k ι ∘ₗ sndX k ι

def counitX : X k ι →ₗ[k] k := fstX k ι

@[simp] lemma comulX_apply (a : k) (v : ι →₀ k) :
    comulX k ι ⟨a, v⟩ =
      (⟨a, 0⟩ : X k ι) ⊗ₜ[k] ⟨1, 0⟩ +
      (⟨1, 0⟩ : X k ι) ⊗ₜ[k] ⟨0, v⟩ +
      (⟨0, v⟩ : X k ι) ⊗ₜ[k] ⟨1, 0⟩ := by
  simp [comulX]

@[simp] lemma counitX_apply (a : k) (v : ι →₀ k) : counitX k ι ⟨a, v⟩ = a := rfl

noncomputable scoped instance coalgebraX : Coalgebra k (X k ι) where
  comul := comulX k ι
  counit := counitX k ι
  coassoc := by
    apply LinearMap.ext
    rintro ⟨a, v⟩
    change TensorProduct.assoc k (X k ι) (X k ι) (X k ι)
        ((comulX k ι).rTensor (X k ι) (comulX k ι ⟨a, v⟩)) =
      (comulX k ι).lTensor (X k ι) (comulX k ι ⟨a, v⟩)
    simp [TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
  rTensor_counit_comp_comul := by
    apply LinearMap.ext
    rintro ⟨a, v⟩
    change (counitX k ι).rTensor (X k ι) (comulX k ι ⟨a, v⟩) =
      1 ⊗ₜ[k] (⟨a, v⟩ : X k ι)
    simp only [comulX_apply, map_add, LinearMap.rTensor_tmul, counitX_apply, zero_tmul, add_zero]
    have ha : a ⊗ₜ[k] (⟨1, 0⟩ : X k ι) = (1 : k) ⊗ₜ[k] (⟨a, 0⟩ : X k ι) := by
      calc
        a ⊗ₜ[k] (⟨1, 0⟩ : X k ι) = (a • (1 : k)) ⊗ₜ[k] ⟨1, 0⟩ := by rw [smul_eq_mul, mul_one]
        _ = (1 : k) ⊗ₜ[k] (a • (⟨1, 0⟩ : X k ι)) := smul_tmul a 1 _
        _ = (1 : k) ⊗ₜ[k] ⟨a, 0⟩ := by rw [smul_mk, mul_one, smul_zero]
    rw [ha, ← TensorProduct.tmul_add, mk_add, add_zero, zero_add]
  lTensor_counit_comp_comul := by
    apply LinearMap.ext
    rintro ⟨a, v⟩
    change (counitX k ι).lTensor (X k ι) (comulX k ι ⟨a, v⟩) =
      (⟨a, v⟩ : X k ι) ⊗ₜ[k] 1
    simp only [comulX_apply, map_add, LinearMap.lTensor_tmul, counitX_apply, tmul_zero, add_zero]
    rw [← TensorProduct.add_tmul, mk_add, add_zero, zero_add]

end CoalgebraDef

section DualEquiv

variable {k : Type} [Field k] {ι κ : Type}

lemma linearMap_X_ext {f g : X k ι →ₗ[k] k}
    (h0 : f ⟨1, 0⟩ = g ⟨1, 0⟩)
    (h1 : ∀ i : ι, f ⟨0, Finsupp.single i 1⟩ = g ⟨0, Finsupp.single i 1⟩) :
    f = g := by
  apply LinearMap.ext
  rintro ⟨a, v⟩
  have hsplit : (⟨a, v⟩ : X k ι) = a • ⟨1, 0⟩ + ⟨0, v⟩ := by
    rw [smul_mk, mul_one, smul_zero, mk_add, add_zero, zero_add]
  rw [hsplit, map_add, map_add, map_smul, map_smul, h0]
  clear hsplit
  congr 1
  induction v using Finsupp.induction with
  | zero => rw [mk_zero_zero, map_zero, map_zero]
  | single_add i r w _ _ ih =>
    have hadd : (⟨0, Finsupp.single i r + w⟩ : X k ι) =
        r • ⟨0, Finsupp.single i 1⟩ + ⟨0, w⟩ := by
      rw [smul_mk, mul_zero, Finsupp.smul_single, smul_eq_mul, mul_one, mk_add, zero_add]
    rw [hadd, map_add, map_add, map_smul, map_smul, h1 i, ih]

noncomputable def buildDual (c : k) (g : ι → k) : Module.Dual k (X k ι) :=
  c • fstX k ι + (Finsupp.linearCombination k g) ∘ₗ sndX k ι

@[simp] lemma buildDual_one_zero (c : k) (g : ι → k) :
    buildDual c g ⟨1, 0⟩ = c := by
  simp [buildDual]

@[simp] lemma buildDual_zero_single (c : k) (g : ι → k) (i : ι) :
    buildDual c g ⟨0, Finsupp.single i 1⟩ = g i := by
  simp [buildDual]

lemma convOne_one_zero :
    (1 : WithConv (Module.Dual k (X k ι))) ⟨1, 0⟩ = 1 := by
  rw [LinearMap.convOne_apply]
  change algebraMap k k (counitX k ι ⟨1, 0⟩) = 1
  simp

lemma convOne_zero_single (i : ι) :
    (1 : WithConv (Module.Dual k (X k ι))) ⟨0, Finsupp.single i 1⟩ = 0 := by
  rw [LinearMap.convOne_apply]
  change algebraMap k k (counitX k ι ⟨0, Finsupp.single i 1⟩) = 0
  simp

lemma convAlg_one_zero (r : k) :
    (algebraMap k (WithConv (Module.Dual k (X k ι))) r) ⟨1, 0⟩ = r := by
  rw [LinearMap.convAlgebraMap_apply]
  change r • algebraMap k k (counitX k ι ⟨1, 0⟩) = r
  simp

lemma convAlg_zero_single (r : k) (i : ι) :
    (algebraMap k (WithConv (Module.Dual k (X k ι))) r) ⟨0, Finsupp.single i 1⟩ = 0 := by
  rw [LinearMap.convAlgebraMap_apply]
  change r • algebraMap k k (counitX k ι ⟨0, Finsupp.single i 1⟩) = 0
  simp

lemma convMul_one_zero (f g : WithConv (Module.Dual k (X k ι))) :
    (f * g) ⟨1, 0⟩ = f ⟨1, 0⟩ * g ⟨1, 0⟩ := by
  rw [LinearMap.convMul_apply]
  change LinearMap.mul' k k (TensorProduct.map f.ofConv g.ofConv (comulX k ι ⟨1, 0⟩)) =
    f ⟨1, 0⟩ * g ⟨1, 0⟩
  rw [comulX_apply]
  simp

lemma convMul_zero_single (f g : WithConv (Module.Dual k (X k ι))) (i : ι) :
    (f * g) ⟨0, Finsupp.single i 1⟩ =
      f ⟨1, 0⟩ * g ⟨0, Finsupp.single i 1⟩ + f ⟨0, Finsupp.single i 1⟩ * g ⟨1, 0⟩ := by
  rw [LinearMap.convMul_apply]
  change LinearMap.mul' k k
      (TensorProduct.map f.ofConv g.ofConv (comulX k ι ⟨0, Finsupp.single i 1⟩)) =
    f ⟨1, 0⟩ * g ⟨0, Finsupp.single i 1⟩ + f ⟨0, Finsupp.single i 1⟩ * g ⟨1, 0⟩
  rw [comulX_apply]
  simp

noncomputable def dualAlgHom (e : (ι → k) →ₗ[k] (κ → k)) :
    WithConv (Module.Dual k (X k ι)) →ₐ[k] WithConv (Module.Dual k (X k κ)) where
  toFun f := toConv (buildDual (f ⟨1, 0⟩) (e (fun i => f ⟨0, Finsupp.single i 1⟩)))
  map_one' := by
    apply WithConv.ext
    apply linearMap_X_ext
    · change buildDual ((1 : WithConv (Module.Dual k (X k ι))) ⟨1, 0⟩)
          (e (fun i => (1 : WithConv (Module.Dual k (X k ι))) ⟨0, Finsupp.single i 1⟩))
          ⟨1, 0⟩ = (1 : WithConv (Module.Dual k (X k κ))) ⟨1, 0⟩
      rw [buildDual_one_zero, convOne_one_zero, convOne_one_zero]
    · intro j
      have h0 : (fun i : ι =>
          (1 : WithConv (Module.Dual k (X k ι))) ⟨0, Finsupp.single i 1⟩) = 0 := by
        ext i; exact convOne_zero_single i
      change buildDual ((1 : WithConv (Module.Dual k (X k ι))) ⟨1, 0⟩)
          (e (fun i => (1 : WithConv (Module.Dual k (X k ι))) ⟨0, Finsupp.single i 1⟩))
          ⟨0, Finsupp.single j 1⟩ = (1 : WithConv (Module.Dual k (X k κ))) ⟨0, Finsupp.single j 1⟩
      rw [buildDual_zero_single, h0, map_zero, convOne_zero_single]
      rfl
  map_mul' f g := by
    apply WithConv.ext
    apply linearMap_X_ext
    · let df := buildDual (f ⟨1, 0⟩) (e (fun i => f ⟨0, Finsupp.single i 1⟩))
      let dg := buildDual (g ⟨1, 0⟩) (e (fun i => g ⟨0, Finsupp.single i 1⟩))
      change buildDual ((f * g) ⟨1, 0⟩) (e (fun i => (f * g) ⟨0, Finsupp.single i 1⟩)) ⟨1, 0⟩ =
        (toConv df * toConv dg) ⟨1, 0⟩
      rw [convMul_one_zero (toConv df) (toConv dg), buildDual_one_zero, convMul_one_zero]
      simp [df, dg]
    · intro j
      let df := buildDual (f ⟨1, 0⟩) (e (fun i => f ⟨0, Finsupp.single i 1⟩))
      let dg := buildDual (g ⟨1, 0⟩) (e (fun i => g ⟨0, Finsupp.single i 1⟩))
      change buildDual ((f * g) ⟨1, 0⟩) (e (fun i => (f * g) ⟨0, Finsupp.single i 1⟩))
          ⟨0, Finsupp.single j 1⟩ =
        (toConv df * toConv dg) ⟨0, Finsupp.single j 1⟩
      have hfun : (fun i : ι => (f * g) ⟨0, Finsupp.single i 1⟩) =
          f ⟨1, 0⟩ • (fun i => g ⟨0, Finsupp.single i 1⟩) +
            g ⟨1, 0⟩ • (fun i => f ⟨0, Finsupp.single i 1⟩) := by
        ext i
        rw [convMul_zero_single]
        simp [mul_comm]
      rw [buildDual_zero_single, hfun, map_add, map_smul, map_smul, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        convMul_zero_single (toConv df) (toConv dg)]
      simp only [df, dg, buildDual_one_zero, buildDual_zero_single]
      ring
  map_zero' := by
    apply WithConv.ext
    apply linearMap_X_ext <;> simp [show (fun _ : ι => (0 : k)) = 0 from rfl]
  map_add' f g := by
    apply WithConv.ext
    apply linearMap_X_ext
    · simp
    · intro j
      let df := buildDual (f ⟨1, 0⟩) (e (fun i => f ⟨0, Finsupp.single i 1⟩))
      let dg := buildDual (g ⟨1, 0⟩) (e (fun i => g ⟨0, Finsupp.single i 1⟩))
      change buildDual ((f + g) ⟨1, 0⟩) (e (fun i => (f + g) ⟨0, Finsupp.single i 1⟩))
          ⟨0, Finsupp.single j 1⟩ =
        (df + dg) ⟨0, Finsupp.single j 1⟩
      have hfun : (fun i : ι => (f + g) ⟨0, Finsupp.single i 1⟩) =
          (fun i => f ⟨0, Finsupp.single i 1⟩) + (fun i => g ⟨0, Finsupp.single i 1⟩) := rfl
      rw [buildDual_zero_single, hfun, map_add, Pi.add_apply, LinearMap.add_apply]
      simp [df, dg]
  commutes' r := by
    apply WithConv.ext
    apply linearMap_X_ext
    · change buildDual ((algebraMap k (WithConv (Module.Dual k (X k ι))) r) ⟨1, 0⟩)
          (e (fun i => (algebraMap k (WithConv (Module.Dual k (X k ι))) r)
            ⟨0, Finsupp.single i 1⟩)) ⟨1, 0⟩ =
        (algebraMap k (WithConv (Module.Dual k (X k κ))) r) ⟨1, 0⟩
      rw [buildDual_one_zero, convAlg_one_zero, convAlg_one_zero]
    · intro j
      have h0 : (fun i : ι =>
          (algebraMap k (WithConv (Module.Dual k (X k ι))) r) ⟨0, Finsupp.single i 1⟩) = 0 := by
        ext i; exact convAlg_zero_single r i
      change buildDual ((algebraMap k (WithConv (Module.Dual k (X k ι))) r) ⟨1, 0⟩)
          (e (fun i => (algebraMap k (WithConv (Module.Dual k (X k ι))) r)
            ⟨0, Finsupp.single i 1⟩)) ⟨0, Finsupp.single j 1⟩ =
        (algebraMap k (WithConv (Module.Dual k (X k κ))) r) ⟨0, Finsupp.single j 1⟩
      rw [buildDual_zero_single, h0, map_zero, convAlg_zero_single]
      rfl

noncomputable def dualAlgEquiv (e : (ι → k) ≃ₗ[k] (κ → k)) :
    WithConv (Module.Dual k (X k ι)) ≃ₐ[k] WithConv (Module.Dual k (X k κ)) :=
  AlgEquiv.ofAlgHom (dualAlgHom e.toLinearMap) (dualAlgHom e.symm.toLinearMap)
    (by
      ext f x
      have hlin : (dualAlgHom e.toLinearMap (dualAlgHom e.symm.toLinearMap f)).ofConv =
          f.ofConv := by
        apply linearMap_X_ext
        · simp [dualAlgHom]
        · intro j
          simp only [dualAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
            OneHom.coe_mk, WithConv.ofConv_toConv, buildDual_zero_single,
            LinearEquiv.coe_coe]
          exact congr_fun (e.apply_symm_apply (fun j => f ⟨0, Finsupp.single j 1⟩)) j
      exact LinearMap.congr_fun hlin x)
    (by
      ext f x
      have hlin : (dualAlgHom e.symm.toLinearMap (dualAlgHom e.toLinearMap f)).ofConv =
          f.ofConv := by
        apply linearMap_X_ext
        · simp [dualAlgHom]
        · intro i
          simp only [dualAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
            OneHom.coe_mk, WithConv.ofConv_toConv, buildDual_zero_single,
            LinearEquiv.coe_coe]
          exact congr_fun (e.symm_apply_apply (fun i => f ⟨0, Finsupp.single i 1⟩)) i
      exact LinearMap.congr_fun hlin x)

end DualEquiv

end Solution_mo_313039

open OMA.S_mo_313039 in
open scoped Solution_mo_313039 in
theorem OMA.solution : type_of% @OMA.S_mo_313039.main := by
  let k : Type := FractionRing (MvPolynomial (Set (Set ℕ)) (ZMod 2))
  refine ⟨k, inferInstance, ?_⟩
  let C : ModuleCat.{0} k := ModuleCat.of k (Solution_mo_313039.X k ℕ)
  let D : ModuleCat.{0} k := ModuleCat.of k (Solution_mo_313039.X k (Set ℕ))
  let c : Coalgebra k C := Solution_mo_313039.coalgebraX k ℕ
  let d : Coalgebra k D := Solution_mo_313039.coalgebraX k (Set ℕ)
  refine ⟨C, D, c, d, ?_, ?_⟩
  · have hk_card : #k = 2 ^ 𝔠 := by
      rw [Cardinal.mk_fractionRing, MvPolynomial.cardinalMk_eq_max]
      have hset : #(Set (Set ℕ)) = 2 ^ 𝔠 := by
        rw [Cardinal.mk_set, Cardinal.mk_set, Cardinal.mk_denumerable, Cardinal.two_power_aleph0]
      rw [hset]
      have hz : #(ZMod 2) = 2 := by simp
      rw [hz]
      have h1 : (2 : Cardinal.{0}) ≤ 2 ^ Cardinal.continuum.{0} := by
        calc
          (2 : Cardinal.{0}) ≤ Cardinal.continuum.{0} := (Cardinal.nat_lt_continuum 2).le
          _ ≤ 2 ^ Cardinal.continuum.{0} := (Cardinal.cantor Cardinal.continuum.{0}).le
      have h2 : Cardinal.aleph0.{0} ≤ 2 ^ Cardinal.continuum.{0} :=
        Cardinal.aleph0_le_continuum.trans (Cardinal.cantor Cardinal.continuum.{0}).le
      simp [max_eq_right h1, max_eq_left h2]
    have hrank : Module.rank k (ℕ → k) = Module.rank k (Set ℕ → k) := by
      rw [rank_fun_infinite, rank_fun_infinite, Cardinal.mk_pi, Cardinal.mk_pi,
        Cardinal.prod_const, Cardinal.prod_const, hk_card, Cardinal.mk_denumerable,
        Cardinal.mk_set, Cardinal.mk_denumerable, Cardinal.two_power_aleph0]
      simp only [Cardinal.lift_id]
      rw [← Cardinal.power_mul, ← Cardinal.power_mul,
        Cardinal.mul_aleph0_eq Cardinal.aleph0_le_continuum,
        Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]
    exact ⟨Solution_mo_313039.dualAlgEquiv
      (Classical.choice (Module.nonempty_linearEquiv_iff_rank_eq.mpr hrank))⟩
  · refine ⟨fun f => ?_⟩
    have hrank := f.toLinearEquiv.rank_eq
    have hC : Module.rank k C = ℵ₀ := by
      rw [(Solution_mo_313039.toProd k ℕ).rank_eq, rank_prod', Module.rank_self, rank_finsupp_self,
        Cardinal.mk_denumerable]
      simp only [Cardinal.lift_id]
      rw [add_comm, Cardinal.add_eq_max le_rfl]
      simp
    have hD : Module.rank k D = 𝔠 := by
      rw [(Solution_mo_313039.toProd k (Set ℕ)).rank_eq, rank_prod', Module.rank_self,
        rank_finsupp_self, Cardinal.mk_set, Cardinal.mk_denumerable, Cardinal.two_power_aleph0]
      simp only [Cardinal.lift_id]
      rw [add_comm, Cardinal.add_eq_max Cardinal.aleph0_le_continuum]
      simp [max_eq_left (Cardinal.one_lt_aleph0.le.trans Cardinal.aleph0_le_continuum)]
    rw [hC, hD] at hrank
    exact Cardinal.aleph0_lt_continuum.ne hrank
