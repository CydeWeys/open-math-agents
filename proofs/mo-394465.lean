import OMAStatements.S_mo_394465

namespace OMA.D_mo_394465

open TensorProduct Coalgebra Bialgebra

abbrev C₂ : Type := Multiplicative (ZMod 2)
abbrev S₃ : Type := Equiv.Perm (Fin 3)

noncomputable def σ : C₂ := Multiplicative.ofAdd (1 : ZMod 2)

lemma σ_ne_one : σ ≠ 1 := by decide
lemma σ_mul_σ : σ * σ = 1 := by decide

lemma c₂_eq_one_or_σ (c : C₂) : c = 1 ∨ c = σ := by
  fin_cases c
  · left; rfl
  · right; rfl

lemma ma_ext {w₁ w₂ : MonoidAlgebra ℚ C₂} (h : ∀ c, w₁.coeff c = w₂.coeff c) : w₁ = w₂ :=
  MonoidAlgebra.coeff_injective (Finsupp.ext h)

structure FunAlg : Type where
  val : S₃ → ℚ

lemma FunAlg.ext {f g : FunAlg} (h : ∀ x, f.val x = g.val x) : f = g := by
  cases f; cases g; congr 1; exact funext h

lemma FunAlg.val_injective : Function.Injective FunAlg.val := by
  intro ⟨f⟩ ⟨g⟩ h; congr 1

instance : Zero FunAlg := ⟨⟨0⟩⟩
instance : One FunAlg := ⟨⟨1⟩⟩
instance : Add FunAlg := ⟨fun f g => ⟨f.val + g.val⟩⟩
instance : Neg FunAlg := ⟨fun f => ⟨-f.val⟩⟩
instance : Sub FunAlg := ⟨fun f g => ⟨f.val - g.val⟩⟩
instance : Mul FunAlg := ⟨fun f g => ⟨f.val * g.val⟩⟩
instance : SMul ℕ FunAlg := ⟨fun n f => ⟨n • f.val⟩⟩
instance : SMul ℤ FunAlg := ⟨fun n f => ⟨n • f.val⟩⟩
instance : SMul ℚ FunAlg := ⟨fun r f => ⟨r • f.val⟩⟩
instance : Pow FunAlg ℕ := ⟨fun f n => ⟨f.val ^ n⟩⟩
instance : NatCast FunAlg := ⟨fun n => ⟨n⟩⟩
instance : IntCast FunAlg := ⟨fun n => ⟨n⟩⟩

noncomputable instance : CommRing FunAlg where
  add_assoc _ _ _ := FunAlg.ext fun _ => add_assoc _ _ _
  zero_add _ := FunAlg.ext fun _ => zero_add _
  add_zero _ := FunAlg.ext fun _ => add_zero _
  add_comm _ _ := FunAlg.ext fun _ => add_comm _ _
  neg_add_cancel _ := FunAlg.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := FunAlg.ext fun _ => sub_eq_add_neg _ _
  mul_assoc _ _ _ := FunAlg.ext fun _ => mul_assoc _ _ _
  one_mul _ := FunAlg.ext fun _ => one_mul _
  mul_one _ := FunAlg.ext fun _ => mul_one _
  zero_mul _ := FunAlg.ext fun _ => zero_mul _
  mul_zero _ := FunAlg.ext fun _ => mul_zero _
  left_distrib _ _ _ := FunAlg.ext fun _ => left_distrib _ _ _
  right_distrib _ _ _ := FunAlg.ext fun _ => right_distrib _ _ _
  mul_comm _ _ := FunAlg.ext fun _ => mul_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  natCast n := ⟨fun _ => n⟩
  natCast_zero := FunAlg.ext fun _ => Nat.cast_zero
  natCast_succ n := FunAlg.ext fun _ => Nat.cast_succ n
  intCast n := ⟨fun _ => n⟩
  intCast_ofNat n := FunAlg.ext fun _ => Int.cast_natCast n
  intCast_negSucc n := FunAlg.ext fun _ => Int.cast_negSucc n

noncomputable instance : Module ℚ FunAlg where
  one_smul _ := FunAlg.ext fun _ => one_mul _
  mul_smul _ _ _ := FunAlg.ext fun _ => mul_assoc _ _ _
  smul_zero _ := FunAlg.ext fun _ => mul_zero _
  smul_add _ _ _ := FunAlg.ext fun _ => left_distrib _ _ _
  add_smul _ _ _ := FunAlg.ext fun _ => right_distrib _ _ _
  zero_smul _ := FunAlg.ext fun _ => zero_mul _

noncomputable instance : Algebra ℚ FunAlg where
  algebraMap :=
    { toFun := fun r => ⟨fun _ => r⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  commutes' _ _ := FunAlg.ext fun _ => mul_comm _ _
  smul_def' _ _ := FunAlg.ext fun _ => rfl

@[simp] lemma FunAlg.val_add (f g : FunAlg) (x : S₃) : (f + g).val x = f.val x + g.val x := rfl
@[simp] lemma FunAlg.val_mul (f g : FunAlg) (x : S₃) : (f * g).val x = f.val x * g.val x := rfl
@[simp] lemma FunAlg.val_one (x : S₃) : (1 : FunAlg).val x = 1 := rfl
@[simp] lemma FunAlg.val_zero (x : S₃) : (0 : FunAlg).val x = 0 := rfl
@[simp] lemma FunAlg.val_smul (r : ℚ) (f : FunAlg) (x : S₃) : (r • f).val x = r * f.val x := rfl

lemma FunAlg.val_sum {ι : Type*} (s : Finset ι) (f : ι → FunAlg) (x : S₃) :
    (∑ i ∈ s, f i).val x = ∑ i ∈ s, (f i).val x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

noncomputable def δ (g : S₃) : FunAlg := ⟨fun z => if z = g then 1 else 0⟩

@[simp]
lemma δ_val (g z : S₃) : (δ g).val z = if z = g then 1 else 0 := rfl

lemma δ_mul_δ (g₁ g₂ : S₃) : δ g₁ * δ g₂ = if g₁ = g₂ then δ g₁ else 0 := by
  apply FunAlg.ext; intro z
  by_cases h12 : g₁ = g₂ <;> by_cases h1 : z = g₁ <;> by_cases h2 : z = g₂ <;>
    simp [h12, h1, h2]
  exact Ne.symm h12

lemma sum_δ : (∑ g : S₃, δ g) = 1 := by
  apply FunAlg.ext; intro z
  simp [FunAlg.val_sum]

lemma eq_sum_δ (f : FunAlg) : f = ∑ g : S₃, f.val g • δ g := by
  apply FunAlg.ext; intro z
  simp [FunAlg.val_sum]

noncomputable def comulFun : FunAlg →ₗ[ℚ] FunAlg ⊗[ℚ] FunAlg where
  toFun f := ∑ a : S₃, ∑ b : S₃, f.val (a * b) • (δ a ⊗ₜ[ℚ] δ b)
  map_add' f g := by
    simp only [FunAlg.val_add, add_smul, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [FunAlg.val_smul, smul_smul, Finset.smul_sum, RingHom.id_apply]

@[simp]
lemma comulFun_apply (f : FunAlg) :
    comulFun f = ∑ a : S₃, ∑ b : S₃, f.val (a * b) • (δ a ⊗ₜ[ℚ] δ b) := rfl

noncomputable def counitFun : FunAlg →ₗ[ℚ] ℚ where
  toFun f := f.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma counitFun_apply (f : FunAlg) : counitFun f = f.val 1 := rfl

noncomputable instance : Coalgebra ℚ FunAlg where
  comul := comulFun
  counit := counitFun
  coassoc := by
    ext f
    simp only [LinearMap.coe_comp, Function.comp_apply, comulFun_apply, map_sum, map_smul,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
    have hL : (∑ a : S₃, ∑ b : S₃, f.val (a * b) •
        (TensorProduct.assoc ℚ FunAlg FunAlg FunAlg)
          ((∑ c : S₃, ∑ d : S₃, (δ a).val (c * d) • (δ c ⊗ₜ[ℚ] δ d)) ⊗ₜ[ℚ] δ b)) =
        ∑ c : S₃, ∑ d : S₃, ∑ b : S₃, f.val (c * d * b) • (δ c ⊗ₜ[ℚ] (δ d ⊗ₜ[ℚ] δ b)) := by
      simp only [TensorProduct.sum_tmul, map_sum, δ_val, Finset.smul_sum]
      rw [Finset.sum_comm]
      have hL1 : ∀ b : S₃, (∑ a : S₃, ∑ c : S₃, ∑ d : S₃,
          f.val (a * b) • (TensorProduct.assoc ℚ FunAlg FunAlg FunAlg)
            (((if c * d = a then (1 : ℚ) else 0) • (δ c ⊗ₜ[ℚ] δ d)) ⊗ₜ[ℚ] δ b)) =
          ∑ c : S₃, ∑ d : S₃, f.val (c * d * b) • (δ c ⊗ₜ[ℚ] (δ d ⊗ₜ[ℚ] δ b)) := by
        intro b
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [ite_smul, zero_smul, one_smul, ite_tmul, TensorProduct.zero_tmul,
          apply_ite (TensorProduct.assoc ℚ FunAlg FunAlg FunAlg), map_zero,
          TensorProduct.assoc_tmul, smul_ite, smul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp_rw [hL1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
    have hR : (∑ c : S₃, ∑ a : S₃, f.val (c * a) •
        (δ c ⊗ₜ[ℚ] ∑ d : S₃, ∑ b : S₃, (δ a).val (d * b) • (δ d ⊗ₜ[ℚ] δ b))) =
        ∑ c : S₃, ∑ d : S₃, ∑ b : S₃, f.val (c * d * b) • (δ c ⊗ₜ[ℚ] (δ d ⊗ₜ[ℚ] δ b)) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [TensorProduct.tmul_sum, δ_val, ite_smul, zero_smul, one_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [TensorProduct.tmul_ite, TensorProduct.tmul_zero,
        smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc]
    change (∑ a : S₃, ∑ b : S₃, f.val (a * b) •
        (TensorProduct.assoc ℚ FunAlg FunAlg FunAlg)
          ((∑ c : S₃, ∑ d : S₃, (δ a).val (c * d) • (δ c ⊗ₜ[ℚ] δ d)) ⊗ₜ[ℚ] δ b)) =
        (∑ c : S₃, ∑ a : S₃, f.val (c * a) •
          (δ c ⊗ₜ[ℚ] ∑ d : S₃, ∑ b : S₃, (δ a).val (d * b) • (δ d ⊗ₜ[ℚ] δ b)))
    rw [hL, hR]
  rTensor_counit_comp_comul := by
    ext f
    simp only [LinearMap.coe_comp, Function.comp_apply, comulFun_apply, counitFun_apply,
      map_sum, map_smul, LinearMap.rTensor_tmul, TensorProduct.mk_apply, δ_val]
    rw [Finset.sum_comm]
    have h1 : ∀ b : S₃, (∑ a : S₃, f.val (a * b) • ((if (1 : S₃) = a then (1 : ℚ) else 0) ⊗ₜ[ℚ] δ b)) =
        f.val b • ((1 : ℚ) ⊗ₜ[ℚ] δ b) := by
      intro b
      simp only [ite_tmul, zero_tmul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, one_mul]
    simp only [h1, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    conv_rhs => rw [eq_sum_δ f]
    simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  lTensor_counit_comp_comul := by
    ext f
    simp only [LinearMap.coe_comp, Function.comp_apply, comulFun_apply, counitFun_apply,
      map_sum, map_smul, LinearMap.lTensor_tmul, LinearMap.flip_apply,
      TensorProduct.mk_apply, δ_val]
    have h1 : ∀ a : S₃, (∑ b : S₃, f.val (a * b) • (δ a ⊗ₜ[ℚ] (if (1 : S₃) = b then (1 : ℚ) else 0))) =
        f.val a • (δ a ⊗ₜ[ℚ] (1 : ℚ)) := by
      intro a
      simp only [tmul_ite, tmul_zero, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, mul_one]
    simp only [h1]
    conv_rhs => rw [eq_sum_δ f]
    simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul]

noncomputable instance : Bialgebra ℚ FunAlg :=
  Bialgebra.mk' ℚ FunAlg
    (counit_one := rfl)
    (counit_mul := fun {a b} => rfl)
    (comul_one := by
      change comulFun 1 = 1
      simp only [comulFun_apply, FunAlg.val_one, one_smul]
      rw [Algebra.TensorProduct.one_def, ← sum_δ]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
      rw [Finset.sum_comm])
    (comul_mul := by
      intro f g
      change comulFun (f * g) = comulFun f * comulFun g
      simp only [comulFun_apply, FunAlg.val_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Finset.mul_sum, smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
        δ_mul_δ]
      have hsub : ∀ a' : S₃, (∑ b' : S₃,
          (f.val (a * b) * g.val (a' * b')) •
            ((if a = a' then δ a else 0) ⊗ₜ[ℚ] (if b = b' then δ b else 0))) =
          if a = a' then (f.val (a * b) * g.val (a * b)) • (δ a ⊗ₜ[ℚ] δ b) else 0 := by
        intro a'
        by_cases ha : a = a'
        · subst ha
          simp only [↓reduceIte]
          have hb : ∀ b' : S₃, (f.val (a * b) * g.val (a * b')) •
              (δ a ⊗ₜ[ℚ] (if b = b' then δ b else 0)) =
              if b = b' then (f.val (a * b) * g.val (a * b)) • (δ a ⊗ₜ[ℚ] δ b) else 0 := by
            intro b'
            split_ifs with h
            · subst h; rfl
            · simp
          simp [hb]
        · simp [ha]
      simp [hsub])

noncomputable def antipodeFun : FunAlg →ₗ[ℚ] FunAlg where
  toFun f := ⟨fun z => f.val z⁻¹⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma antipodeFun_val (f : FunAlg) (z : S₃) : (antipodeFun f).val z = f.val z⁻¹ := rfl

lemma antipodeFun_δ (a : S₃) : antipodeFun (δ a) = δ a⁻¹ := by
  apply FunAlg.ext; intro z
  simp only [antipodeFun_val, δ_val]
  by_cases h : z⁻¹ = a
  · have h' : z = a⁻¹ := by rw [← h, inv_inv]
    simp [h, h']
  · have h' : z ≠ a⁻¹ := fun hz => h (by rw [hz, inv_inv])
    simp [h, h']

noncomputable instance : HopfAlgebra ℚ FunAlg where
  antipode := antipodeFun
  mul_antipode_rTensor_comul := by
    ext f
    simp only [LinearMap.coe_comp, Function.comp_apply, Coalgebra.comul, comulFun_apply,
      map_sum, map_smul, LinearMap.rTensor_tmul, LinearMap.mul'_apply, antipodeFun_δ,
      δ_mul_δ, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, counitFun_apply]
    change (∑ a : S₃, ∑ b : S₃, f.val (a * b) • (if a⁻¹ = b then δ a⁻¹ else 0)) =
      f.val 1 • 1
    rw [Finset.sum_comm]
    have hterm : ∀ b a : S₃, f.val (a * b) • (if a⁻¹ = b then δ a⁻¹ else 0) =
        if a = b⁻¹ then f.val 1 • δ b else 0 := by
      intro b a
      by_cases ha : a = b⁻¹
      · subst ha; simp
      · have hne : a⁻¹ ≠ b := fun h => ha (by rw [← h, inv_inv])
        simp [ha, hne]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.smul_sum,
      sum_δ]
  mul_antipode_lTensor_comul := by
    ext f
    simp only [LinearMap.coe_comp, Function.comp_apply, Coalgebra.comul, comulFun_apply,
      map_sum, map_smul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipodeFun_δ,
      δ_mul_δ, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, counitFun_apply]
    change (∑ a : S₃, ∑ b : S₃, f.val (a * b) • (if a = b⁻¹ then δ a else 0)) =
      f.val 1 • 1
    have hterm : ∀ a b : S₃, f.val (a * b) • (if a = b⁻¹ then δ a else 0) =
        if b = a⁻¹ then f.val 1 • δ a else 0 := by
      intro a b
      by_cases hb : b = a⁻¹
      · subst hb; simp
      · have hne : a ≠ b⁻¹ := fun h => hb (by rw [h, inv_inv])
        simp [hb, hne]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.smul_sum,
      sum_δ]

noncomputable def mkAlgHom (x : S₃) (hx_sq : x * x = 1) :
    FunAlg →ₐ[ℚ] MonoidAlgebra ℚ C₂ where
  toFun u := MonoidAlgebra.single (1 : C₂) ((u.val 1 + u.val x) / 2) +
    MonoidAlgebra.single σ ((u.val 1 - u.val x) / 2)
  map_one' := by
    simp only [FunAlg.val_one]
    norm_num
    rfl
  map_mul' u v := by
    simp only [FunAlg.val_mul, add_mul, mul_add, MonoidAlgebra.single_mul_single,
      one_mul, mul_one, σ_mul_σ]
    apply ma_ext; intro c
    rcases c₂_eq_one_or_σ c with rfl | rfl <;>
      simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        MonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte,
        σ_ne_one, σ_ne_one.symm, add_zero, zero_add] <;> ring
  map_zero' := by simp
  map_add' u v := by
    simp only [FunAlg.val_add]
    apply ma_ext; intro c
    rcases c₂_eq_one_or_σ c with rfl | rfl <;>
      simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        MonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte,
        σ_ne_one, σ_ne_one.symm] <;> ring
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, FunAlg.val_smul, FunAlg.val_one, mul_one]
    apply ma_ext; intro c
    rcases c₂_eq_one_or_σ c with rfl | rfl <;>
      simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, Finsupp.coe_add,
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, MonoidAlgebra.one_def,
        MonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte,
        σ_ne_one, σ_ne_one.symm, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] <;> ring

@[simp]
lemma mkAlgHom_apply (x : S₃) (hx_sq : x * x = 1) (u : FunAlg) :
    mkAlgHom x hx_sq u =
      MonoidAlgebra.single (1 : C₂) ((u.val 1 + u.val x) / 2) +
        MonoidAlgebra.single σ ((u.val 1 - u.val x) / 2) := rfl

lemma mkAlgHom_δ (x : S₃) (hx_sq : x * x = 1) (a : S₃) :
    mkAlgHom x hx_sq (δ a) =
      (if a = 1 then (1 / 2 : ℚ) else 0) •
        (MonoidAlgebra.single (1 : C₂) 1 + MonoidAlgebra.single σ 1) +
      (if a = x then (1 / 2 : ℚ) else 0) •
        (MonoidAlgebra.single (1 : C₂) 1 - MonoidAlgebra.single σ 1) := by
  apply ma_ext; intro c
  rcases c₂_eq_one_or_σ c with rfl | rfl <;>
    simp only [mkAlgHom_apply, δ_val, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul,
      MonoidAlgebra.coeff_sub, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, ↓reduceIte, σ_ne_one, σ_ne_one.symm, smul_eq_mul,
      mul_one, add_zero, zero_add, sub_zero, zero_sub] <;>
    by_cases h1 : a = 1 <;> by_cases hx : a = x <;> by_cases hx1 : x = 1 <;>
    simp [h1, hx, hx1, Ne.symm, show (1 : S₃) = a ↔ a = 1 from eq_comm,
      show x = a ↔ a = x from eq_comm, show (1 : S₃) = x ↔ x = 1 from eq_comm] <;>
    ring

lemma comul_single_rat {M : Type*} [Monoid M] (g : M) (r : ℚ) :
    Coalgebra.comul (R := ℚ) (MonoidAlgebra.single g r) =
      r • (MonoidAlgebra.single g (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single g (1 : ℚ)) := by
  rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul,
    MonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply]
  simp

noncomputable def mkBialgHom (x : S₃) (hx_sq : x * x = 1) :
    FunAlg →ₐc[ℚ] MonoidAlgebra ℚ C₂ :=
  BialgHom.ofAlgHom (mkAlgHom x hx_sq)
    (by
      ext u
      simp only [AlgHom.coe_comp, Function.comp_apply, counitAlgHom_apply, mkAlgHom_apply,
        map_add, MonoidAlgebra.counit_single]
      change (u.val 1 + u.val x) / 2 + (u.val 1 - u.val x) / 2 = u.val 1
      ring)
    (by
      ext u
      simp only [AlgHom.coe_comp, Function.comp_apply, comulAlgHom_apply]
      change (Algebra.TensorProduct.map (mkAlgHom x hx_sq) (mkAlgHom x hx_sq))
          (comulFun u) = Coalgebra.comul (mkAlgHom x hx_sq u)
      simp only [comulFun_apply, map_sum, map_smul, Algebra.TensorProduct.map_tmul,
        mkAlgHom_δ]
      simp only [add_tmul, tmul_add, smul_add, Finset.sum_add_distrib]
      have hite_sum : ∀ (P : Prop) [Decidable P]
          (g : S₃ → MonoidAlgebra ℚ C₂ ⊗[ℚ] MonoidAlgebra ℚ C₂),
          (∑ b : S₃, if P then g b else 0) = if P then ∑ b : S₃, g b else 0 := by
        intro P _ g; split_ifs <;> simp
      simp only [ite_smul, zero_smul, ite_tmul, zero_tmul, tmul_ite, tmul_zero,
        smul_ite, smul_zero, hite_sum, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, one_mul, mul_one, hx_sq]
      simp only [mkAlgHom_apply, map_add, comul_single_rat]
      simp only [sub_tmul, tmul_sub, add_tmul, tmul_add, smul_add, smul_sub, smul_smul,
        smul_tmul, tmul_smul]
      module)

def x₀ : S₃ := Equiv.swap 0 1
def y₀ : S₃ := Equiv.swap 1 2

lemma x₀_sq : x₀ * x₀ = 1 := by decide
lemma y₀_sq : y₀ * y₀ = 1 := by decide
lemma xy_ne_yx : x₀ * y₀ ≠ y₀ * x₀ := by decide

noncomputable def evF (a : C₂) : MonoidAlgebra ℚ C₂ →ₗ[ℚ] ℚ where
  toFun w := w.coeff a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma evF_apply (a : C₂) (w : MonoidAlgebra ℚ C₂) : evF a w = w.coeff a := rfl

noncomputable def evFF (a b : C₂) :
    MonoidAlgebra ℚ C₂ ⊗[ℚ] MonoidAlgebra ℚ C₂ →ₗ[ℚ] ℚ :=
  LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (evF a) (evF b)

@[simp]
lemma evFF_tmul (a b : C₂) (u v : MonoidAlgebra ℚ C₂) :
    evFF a b (u ⊗ₜ[ℚ] v) = u.coeff a * v.coeff b := rfl

noncomputable def evP (p : OMA.S_mo_394465.fiberGroup (1 : C₂ →* Unit) (1 : C₂ →* Unit)) :
    MonoidAlgebra ℚ (OMA.S_mo_394465.fiberGroup (1 : C₂ →* Unit) (1 : C₂ →* Unit)) →ₗ[ℚ] ℚ where
  toFun w := w.coeff p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma evP_apply (p : OMA.S_mo_394465.fiberGroup (1 : C₂ →* Unit) (1 : C₂ →* Unit))
    (w : MonoidAlgebra ℚ (OMA.S_mo_394465.fiberGroup (1 : C₂ →* Unit) (1 : C₂ →* Unit))) :
    evP p w = w.coeff p := rfl

noncomputable def evPP_one :
    MonoidAlgebra ℚ (OMA.S_mo_394465.fiberGroup (1 : C₂ →* Unit) (1 : C₂ →* Unit)) ⊗[ℚ]
      MonoidAlgebra ℚ (OMA.S_mo_394465.fiberGroup (1 : C₂ →* Unit) (1 : C₂ →* Unit)) →ₗ[ℚ] ℚ :=
  LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (evP 1) (evP 1)

@[simp]
lemma evPP_one_tmul
    (u v : MonoidAlgebra ℚ (OMA.S_mo_394465.fiberGroup (1 : C₂ →* Unit) (1 : C₂ →* Unit))) :
    evPP_one (u ⊗ₜ[ℚ] v) = u.coeff 1 * v.coeff 1 := rfl

lemma evFF_pi_comul
    (w : MonoidAlgebra ℚ (OMA.S_mo_394465.fiberGroup (1 : C₂ →* Unit) (1 : C₂ →* Unit)))
    (p : OMA.S_mo_394465.fiberGroup (1 : C₂ →* Unit) (1 : C₂ →* Unit)) :
    evFF p.1.1 p.1.2
      (TensorProduct.map
        (MonoidAlgebra.mapDomainBialgHom ℚ ((MonoidHom.fst C₂ C₂).comp
          (OMA.S_mo_394465.fiberGroup (1 : C₂ →* Unit) (1 : C₂ →* Unit)).subtype)).toLinearMap
        (MonoidAlgebra.mapDomainBialgHom ℚ ((MonoidHom.snd C₂ C₂).comp
          (OMA.S_mo_394465.fiberGroup (1 : C₂ →* Unit) (1 : C₂ →* Unit)).subtype)).toLinearMap
        (Coalgebra.comul w)) = w.coeff p := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w₁ w₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  | single q r =>
    have hfst :
        (MonoidAlgebra.mapDomainBialgHom ℚ ((MonoidHom.fst C₂ C₂).comp
          (OMA.S_mo_394465.fiberGroup (1 : C₂ →* Unit) (1 : C₂ →* Unit)).subtype)).toLinearMap
          (MonoidAlgebra.single q (1 : ℚ)) = MonoidAlgebra.single q.1.1 (1 : ℚ) :=
      MonoidAlgebra.mapDomainBialgHom_single _ q 1
    have hsnd :
        (MonoidAlgebra.mapDomainBialgHom ℚ ((MonoidHom.snd C₂ C₂).comp
          (OMA.S_mo_394465.fiberGroup (1 : C₂ →* Unit) (1 : C₂ →* Unit)).subtype)).toLinearMap
          (MonoidAlgebra.single q (1 : ℚ)) = MonoidAlgebra.single q.1.2 (1 : ℚ) :=
      MonoidAlgebra.mapDomainBialgHom_single _ q 1
    rw [comul_single_rat, map_smul, TensorProduct.map_tmul, hfst, hsnd]
    simp only [evFF_tmul, MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul]
    by_cases hq : q = p
    · subst hq; simp
    · have hneq : q.1.1 ≠ p.1.1 ∨ q.1.2 ≠ p.1.2 := by
        by_contra h
        rw [not_or] at h
        push Not at h
        exact hq (Subtype.ext (Prod.ext h.1 h.2))
      rcases hneq with h1 | h2
      · simp [h1, hq]
      · simp [h2, hq]

end OMA.D_mo_394465

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394465.main) := by
  intro hmain
  let s := OMA.D_mo_394465.mkBialgHom OMA.D_mo_394465.x₀ OMA.D_mo_394465.x₀_sq
  let t := OMA.D_mo_394465.mkBialgHom OMA.D_mo_394465.y₀ OMA.D_mo_394465.y₀_sq
  have hcompat :
      (MonoidAlgebra.mapDomainBialgHom ℚ (1 : OMA.D_mo_394465.C₂ →* Unit)).comp s =
        (MonoidAlgebra.mapDomainBialgHom ℚ (1 : OMA.D_mo_394465.C₂ →* Unit)).comp t := by
    let e := (MonoidAlgebra.bialgEquivOfSubsingleton Unit (R := ℚ)).toBialgHom
    have heq : e.comp ((MonoidAlgebra.mapDomainBialgHom ℚ (1 : OMA.D_mo_394465.C₂ →* Unit)).comp s) =
        e.comp ((MonoidAlgebra.mapDomainBialgHom ℚ (1 : OMA.D_mo_394465.C₂ →* Unit)).comp t) :=
      Subsingleton.elim _ _
    apply BialgHom.ext
    intro u
    exact (MonoidAlgebra.bialgEquivOfSubsingleton Unit (R := ℚ)).injective
      (BialgHom.congr_fun heq u)
  obtain ⟨l, ⟨hl1, hl2⟩, _⟩ :=
    hmain ℚ OMA.D_mo_394465.C₂ OMA.D_mo_394465.C₂ Unit
      (1 : OMA.D_mo_394465.C₂ →* Unit) (1 : OMA.D_mo_394465.C₂ →* Unit)
      OMA.D_mo_394465.FunAlg s t hcompat
  have hl_comul : ∀ u : OMA.D_mo_394465.FunAlg,
      TensorProduct.map l.toLinearMap l.toLinearMap (Coalgebra.comul u) =
        Coalgebra.comul (l u) := by
    intro u
    exact LinearMap.congr_fun (CoalgHomClass.map_comp_comul l) u
  have hl_ev : ∀ (u : OMA.D_mo_394465.FunAlg)
      (p : OMA.S_mo_394465.fiberGroup (1 : OMA.D_mo_394465.C₂ →* Unit)
        (1 : OMA.D_mo_394465.C₂ →* Unit)),
      (l u).coeff p = OMA.D_mo_394465.evFF p.1.1 p.1.2
        (TensorProduct.map s.toLinearMap t.toLinearMap (Coalgebra.comul u)) := by
    intro u p
    rw [← OMA.D_mo_394465.evFF_pi_comul (l u) p, ← hl_comul u]
    have hmap :
        TensorProduct.map
          (MonoidAlgebra.mapDomainBialgHom ℚ ((MonoidHom.fst OMA.D_mo_394465.C₂ OMA.D_mo_394465.C₂).comp
            (OMA.S_mo_394465.fiberGroup (1 : OMA.D_mo_394465.C₂ →* Unit)
              (1 : OMA.D_mo_394465.C₂ →* Unit)).subtype)).toLinearMap
          (MonoidAlgebra.mapDomainBialgHom ℚ ((MonoidHom.snd OMA.D_mo_394465.C₂ OMA.D_mo_394465.C₂).comp
            (OMA.S_mo_394465.fiberGroup (1 : OMA.D_mo_394465.C₂ →* Unit)
              (1 : OMA.D_mo_394465.C₂ →* Unit)).subtype)).toLinearMap
          (TensorProduct.map l.toLinearMap l.toLinearMap (Coalgebra.comul u)) =
        TensorProduct.map s.toLinearMap t.toLinearMap (Coalgebra.comul u) := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      congr 2
      · apply LinearMap.ext; intro v
        simp only [LinearMap.coe_comp, Function.comp_apply, BialgHom.coe_toLinearMap]
        exact BialgHom.congr_fun hl1 v
      · apply LinearMap.ext; intro v
        simp only [LinearMap.coe_comp, Function.comp_apply, BialgHom.coe_toLinearMap]
        exact BialgHom.congr_fun hl2 v
    rw [hmap]
  have h_delta_yx :
      TensorProduct.map s.toLinearMap t.toLinearMap
        (Coalgebra.comul (OMA.D_mo_394465.δ (OMA.D_mo_394465.y₀ * OMA.D_mo_394465.x₀))) = 0 := by
    change TensorProduct.map s.toLinearMap t.toLinearMap
      (OMA.D_mo_394465.comulFun (OMA.D_mo_394465.δ (OMA.D_mo_394465.y₀ * OMA.D_mo_394465.x₀))) = 0
    simp only [OMA.D_mo_394465.comulFun_apply, map_sum, map_smul, TensorProduct.map_tmul]
    refine Finset.sum_eq_zero fun g₁ _ => Finset.sum_eq_zero fun g₂ _ => ?_
    by_cases h1 : g₁ = 1 ∨ g₁ = OMA.D_mo_394465.x₀
    · by_cases h2 : g₂ = 1 ∨ g₂ = OMA.D_mo_394465.y₀
      · have hne : g₁ * g₂ ≠ OMA.D_mo_394465.y₀ * OMA.D_mo_394465.x₀ := by
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide
        simp [OMA.D_mo_394465.δ_val, hne]
      · rw [not_or] at h2
        have ht0 : t.toLinearMap (OMA.D_mo_394465.δ g₂) = 0 := by
          change OMA.D_mo_394465.mkAlgHom OMA.D_mo_394465.y₀ OMA.D_mo_394465.y₀_sq
            (OMA.D_mo_394465.δ g₂) = 0
          simp [OMA.D_mo_394465.mkAlgHom_δ, h2.1, h2.2, Ne.symm h2.1, Ne.symm h2.2]
        rw [ht0, TensorProduct.tmul_zero, smul_zero]
    · rw [not_or] at h1
      have hs0 : s.toLinearMap (OMA.D_mo_394465.δ g₁) = 0 := by
        change OMA.D_mo_394465.mkAlgHom OMA.D_mo_394465.x₀ OMA.D_mo_394465.x₀_sq
          (OMA.D_mo_394465.δ g₁) = 0
        simp [OMA.D_mo_394465.mkAlgHom_δ, h1.1, h1.2, Ne.symm h1.1, Ne.symm h1.2]
      rw [hs0, TensorProduct.zero_tmul, smul_zero]
  have hl_yx : l (OMA.D_mo_394465.δ (OMA.D_mo_394465.y₀ * OMA.D_mo_394465.x₀)) = 0 := by
    apply MonoidAlgebra.coeff_injective; ext p
    rw [hl_ev _ p, h_delta_yx, map_zero, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply]
  have hzero : OMA.D_mo_394465.evPP_one
      (TensorProduct.map l.toLinearMap l.toLinearMap
        (Coalgebra.comul (OMA.D_mo_394465.δ (OMA.D_mo_394465.y₀ * OMA.D_mo_394465.x₀)))) = 0 := by
    rw [hl_comul, hl_yx, map_zero, map_zero]
  have h_s_nonneg : ∀ g : OMA.D_mo_394465.S₃, 0 ≤ (s (OMA.D_mo_394465.δ g)).coeff 1 := by
    intro g
    change 0 ≤ ((OMA.D_mo_394465.mkAlgHom OMA.D_mo_394465.x₀ OMA.D_mo_394465.x₀_sq)
      (OMA.D_mo_394465.δ g)).coeff 1
    simp only [OMA.D_mo_394465.mkAlgHom_δ, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul,
      MonoidAlgebra.coeff_sub, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, ↓reduceIte, OMA.D_mo_394465.σ_ne_one.symm, smul_eq_mul,
      add_zero, sub_zero, mul_one]
    split_ifs <;> norm_num
  have h_t_nonneg : ∀ g : OMA.D_mo_394465.S₃, 0 ≤ (t (OMA.D_mo_394465.δ g)).coeff 1 := by
    intro g
    change 0 ≤ ((OMA.D_mo_394465.mkAlgHom OMA.D_mo_394465.y₀ OMA.D_mo_394465.y₀_sq)
      (OMA.D_mo_394465.δ g)).coeff 1
    simp only [OMA.D_mo_394465.mkAlgHom_δ, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul,
      MonoidAlgebra.coeff_sub, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, ↓reduceIte, OMA.D_mo_394465.σ_ne_one.symm, smul_eq_mul,
      add_zero, sub_zero, mul_one]
    split_ifs <;> norm_num
  have hl_one_eq : ∀ g : OMA.D_mo_394465.S₃,
      (l (OMA.D_mo_394465.δ g)).coeff 1 =
        ∑ a : OMA.D_mo_394465.S₃, ∑ b : OMA.D_mo_394465.S₃,
          (if a * b = g then (1 : ℚ) else 0) *
            ((s (OMA.D_mo_394465.δ a)).coeff 1 * (t (OMA.D_mo_394465.δ b)).coeff 1) := by
    intro g
    rw [hl_ev (OMA.D_mo_394465.δ g) 1]
    change OMA.D_mo_394465.evFF 1 1 (TensorProduct.map s.toLinearMap t.toLinearMap
      (OMA.D_mo_394465.comulFun (OMA.D_mo_394465.δ g))) = _
    simp only [OMA.D_mo_394465.comulFun_apply, map_sum, map_smul, TensorProduct.map_tmul,
      BialgHom.coe_toLinearMap, OMA.D_mo_394465.δ_val, OMA.D_mo_394465.evFF_tmul, smul_eq_mul]
    rfl
  have hl_nonneg : ∀ g : OMA.D_mo_394465.S₃, 0 ≤ (l (OMA.D_mo_394465.δ g)).coeff 1 := by
    intro g
    rw [hl_one_eq g]
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg ?_
      (mul_nonneg (h_s_nonneg a) (h_t_nonneg b))
    split_ifs <;> norm_num
  have hterm_nonneg : ∀ a b g : OMA.D_mo_394465.S₃,
      0 ≤ (if a * b = g then (1 : ℚ) else 0) *
        ((s (OMA.D_mo_394465.δ a)).coeff 1 * (t (OMA.D_mo_394465.δ b)).coeff 1) := by
    intro a b g
    refine mul_nonneg ?_ (mul_nonneg (h_s_nonneg a) (h_t_nonneg b))
    split_ifs <;> norm_num
  have hl_y₀ : (1 / 4 : ℚ) ≤ (l (OMA.D_mo_394465.δ OMA.D_mo_394465.y₀)).coeff 1 := by
    rw [hl_one_eq OMA.D_mo_394465.y₀]
    have h1 : (1 / 4 : ℚ) ≤ ∑ b : OMA.D_mo_394465.S₃,
        (if 1 * b = OMA.D_mo_394465.y₀ then (1 : ℚ) else 0) *
          ((s (OMA.D_mo_394465.δ 1)).coeff 1 * (t (OMA.D_mo_394465.δ b)).coeff 1) := by
      have hy : (1 / 4 : ℚ) ≤
          (if 1 * OMA.D_mo_394465.y₀ = OMA.D_mo_394465.y₀ then (1 : ℚ) else 0) *
            ((s (OMA.D_mo_394465.δ 1)).coeff 1 *
             (t (OMA.D_mo_394465.δ OMA.D_mo_394465.y₀)).coeff 1) := by
        have hs1 : (s (OMA.D_mo_394465.δ 1)).coeff 1 = 1 / 2 := by
          change ((OMA.D_mo_394465.mkAlgHom OMA.D_mo_394465.x₀ OMA.D_mo_394465.x₀_sq)
            (OMA.D_mo_394465.δ 1)).coeff 1 = 1 / 2
          have hne : (1 : OMA.D_mo_394465.S₃) ≠ OMA.D_mo_394465.x₀ := by decide
          simp [OMA.D_mo_394465.σ_ne_one.symm, hne.symm]
        have hty : (t (OMA.D_mo_394465.δ OMA.D_mo_394465.y₀)).coeff 1 = 1 / 2 := by
          change ((OMA.D_mo_394465.mkAlgHom OMA.D_mo_394465.y₀ OMA.D_mo_394465.y₀_sq)
            (OMA.D_mo_394465.δ OMA.D_mo_394465.y₀)).coeff 1 = 1 / 2
          have hne : OMA.D_mo_394465.y₀ ≠ 1 := by decide
          simp [OMA.D_mo_394465.σ_ne_one.symm, hne.symm]
        rw [hs1, hty]; simp; norm_num
      exact hy.trans (Finset.single_le_sum (fun b _ => hterm_nonneg 1 b OMA.D_mo_394465.y₀)
        (Finset.mem_univ _))
    exact h1.trans (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ =>
      hterm_nonneg a b OMA.D_mo_394465.y₀) (Finset.mem_univ _))
  have hl_x₀ : (1 / 4 : ℚ) ≤ (l (OMA.D_mo_394465.δ OMA.D_mo_394465.x₀)).coeff 1 := by
    rw [hl_one_eq OMA.D_mo_394465.x₀]
    have h1 : (1 / 4 : ℚ) ≤ ∑ b : OMA.D_mo_394465.S₃,
        (if OMA.D_mo_394465.x₀ * b = OMA.D_mo_394465.x₀ then (1 : ℚ) else 0) *
          ((s (OMA.D_mo_394465.δ OMA.D_mo_394465.x₀)).coeff 1 *
           (t (OMA.D_mo_394465.δ b)).coeff 1) := by
      have hx : (1 / 4 : ℚ) ≤
          (if OMA.D_mo_394465.x₀ * 1 = OMA.D_mo_394465.x₀ then (1 : ℚ) else 0) *
            ((s (OMA.D_mo_394465.δ OMA.D_mo_394465.x₀)).coeff 1 *
             (t (OMA.D_mo_394465.δ 1)).coeff 1) := by
        have hsx : (s (OMA.D_mo_394465.δ OMA.D_mo_394465.x₀)).coeff 1 = 1 / 2 := by
          change ((OMA.D_mo_394465.mkAlgHom OMA.D_mo_394465.x₀ OMA.D_mo_394465.x₀_sq)
            (OMA.D_mo_394465.δ OMA.D_mo_394465.x₀)).coeff 1 = 1 / 2
          have hne : OMA.D_mo_394465.x₀ ≠ 1 := by decide
          simp [OMA.D_mo_394465.σ_ne_one.symm, hne.symm]
        have ht1 : (t (OMA.D_mo_394465.δ 1)).coeff 1 = 1 / 2 := by
          change ((OMA.D_mo_394465.mkAlgHom OMA.D_mo_394465.y₀ OMA.D_mo_394465.y₀_sq)
            (OMA.D_mo_394465.δ 1)).coeff 1 = 1 / 2
          have hne : (1 : OMA.D_mo_394465.S₃) ≠ OMA.D_mo_394465.y₀ := by decide
          simp [OMA.D_mo_394465.σ_ne_one.symm, hne.symm]
        rw [hsx, ht1]; simp; norm_num
      exact hx.trans (Finset.single_le_sum (fun b _ => hterm_nonneg OMA.D_mo_394465.x₀ b OMA.D_mo_394465.x₀)
        (Finset.mem_univ _))
    exact h1.trans (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ =>
      hterm_nonneg a b OMA.D_mo_394465.x₀) (Finset.mem_univ _))
  have hpos : (1 / 16 : ℚ) ≤ OMA.D_mo_394465.evPP_one
      (TensorProduct.map l.toLinearMap l.toLinearMap
        (Coalgebra.comul (OMA.D_mo_394465.δ (OMA.D_mo_394465.y₀ * OMA.D_mo_394465.x₀)))) := by
    change (1 / 16 : ℚ) ≤ OMA.D_mo_394465.evPP_one
      (TensorProduct.map l.toLinearMap l.toLinearMap
        (OMA.D_mo_394465.comulFun (OMA.D_mo_394465.δ (OMA.D_mo_394465.y₀ * OMA.D_mo_394465.x₀))))
    simp only [OMA.D_mo_394465.comulFun_apply, map_sum, map_smul, TensorProduct.map_tmul,
      OMA.D_mo_394465.δ_val, OMA.D_mo_394465.evPP_one_tmul, smul_eq_mul]
    have hnonneg : ∀ a b : OMA.D_mo_394465.S₃,
        0 ≤ (if a * b = OMA.D_mo_394465.y₀ * OMA.D_mo_394465.x₀ then (1 : ℚ) else 0) *
          ((l (OMA.D_mo_394465.δ a)).coeff 1 * (l (OMA.D_mo_394465.δ b)).coeff 1) := by
      intro a b
      refine mul_nonneg ?_ (mul_nonneg (hl_nonneg a) (hl_nonneg b))
      split_ifs <;> norm_num
    have h1 : (1 / 16 : ℚ) ≤ ∑ b : OMA.D_mo_394465.S₃,
        (if OMA.D_mo_394465.y₀ * b = OMA.D_mo_394465.y₀ * OMA.D_mo_394465.x₀ then (1 : ℚ) else 0) *
          ((l (OMA.D_mo_394465.δ OMA.D_mo_394465.y₀)).coeff 1 * (l (OMA.D_mo_394465.δ b)).coeff 1) := by
      have hyx : (1 / 16 : ℚ) ≤
          (if OMA.D_mo_394465.y₀ * OMA.D_mo_394465.x₀ = OMA.D_mo_394465.y₀ * OMA.D_mo_394465.x₀
            then (1 : ℚ) else 0) *
            ((l (OMA.D_mo_394465.δ OMA.D_mo_394465.y₀)).coeff 1 *
             (l (OMA.D_mo_394465.δ OMA.D_mo_394465.x₀)).coeff 1) := by
        simp only [↓reduceIte, one_mul]
        have hprod := mul_le_mul hl_y₀ hl_x₀ (by norm_num) (by linarith)
        linarith
      exact hyx.trans (Finset.single_le_sum (fun b _ => hnonneg OMA.D_mo_394465.y₀ b)
        (Finset.mem_univ _))
    exact h1.trans (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hnonneg a b)
      (Finset.mem_univ _))
  linarith
