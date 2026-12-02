import OMAStatements.S_mo_311436

-- Problem: Is DGA^- a monoidal model category? (MathOverflow 311436)
-- Disproof: Over every field k, the pushout-product axiom fails for i : k → k[X] in degree 0.

namespace OMA.P_mo_311436

open OMA.S_mo_311436
open scoped TensorProduct

noncomputable section Helpers

variable {k : Type} [Field k]

lemma dgaHom_ext {A B : NonPosDGA k} {f g : DGAHom A B}
    (h : ∀ x, f.toAlgHom x = g.toAlgHom x) : f = g := by
  cases f; cases g; congr 1; exact AlgHom.ext h

lemma dgaTensor_ext {A B : NonPosDGA k} {x y : DGATensor A B}
    (h : x.toTensor = y.toTensor) : x = y := by
  cases x; cases y; exact congrArg DGATensor.mk h

def polyDGA (k : Type) [Field k] : NonPosDGA k where
  carrier := Polynomial k
  proj n := if n = 0 then LinearMap.id else 0
  proj_idem n x := by split_ifs <;> simp
  proj_orth m n x h := by split_ifs with hm hn; exact (h (hm.trans hn.symm)).elim; all_goals simp
  proj_sum x := ⟨1, fun n hn => by simp [Nat.ne_of_gt hn], by simp⟩
  one_graded := by simp
  mul_graded m n x y hx hy := by
    cases m with
    | zero => cases n with | zero => simp | succ n => simp at hy; subst hy; simp
    | succ m => simp at hx; subst hx; simp
  d := 0
  d_zero _ _ := rfl
  d_graded _ _ _ := by simp
  d_comp_d _ := rfl
  d_mul _ _ _ _ := by simp

def toK (c : (unitDGA k).carrier) : k := c
def toP (f : (polyDGA k).carrier) : Polynomial k := f
def ofP (f : Polynomial k) : (polyDGA k).carrier := f

lemma toFinsupp_deg0 {A : NonPosDGA k} {x : A.carrier} (hx : A.proj 0 x = x) :
    toFinsupp A x = Finsupp.single 0 x := by
  ext m; change A.proj m x = _; rw [Finsupp.single_apply]
  split_ifs with h
  · subst h; exact hx
  · rw [← hx]; exact A.proj_orth m 0 x (Ne.symm h)

lemma koszulMul_deg0 {A B : NonPosDGA k} {a₁ a₂ : A.carrier} {b₁ b₂ : B.carrier}
    (hb₁ : B.proj 0 b₁ = b₁) (ha₂ : A.proj 0 a₂ = a₂) :
    koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) (a₂ ⊗ₜ[k] b₂) = (a₁ * a₂) ⊗ₜ[k] (b₁ * b₂) := by
  simp only [koszulMulBilin, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    toFinsupp_deg0 hb₁, toFinsupp_deg0 ha₂]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]; simp

abbrev tmk {A B : NonPosDGA k} (t : A.carrier ⊗[k] B.carrier) : (tensor A B).carrier := ⟨t⟩

lemma tensorProj_deg0_zero {A B : NonPosDGA k}
    (hA : ∀ x : A.carrier, A.proj 0 x = x) (hB : ∀ y : B.carrier, B.proj 0 y = y)
    (x : (tensor A B).carrier) : (tensor A B).proj 0 x = x := by
  apply dgaTensor_ext
  change (∑ p ∈ Finset.range 1, TensorProduct.map (A.proj p) (B.proj (0 - p)) x.toTensor) = x.toTensor
  rw [Finset.sum_range_one]
  refine TensorProduct.induction_on x.toTensor (by simp)
    (fun a b => by rw [TensorProduct.map_tmul, hA, hB]) (fun u v hu hv => by rw [map_add, hu, hv])

lemma tensorProj_deg0_succ {A B : NonPosDGA k}
    (hA : ∀ x : A.carrier, A.proj 0 x = x) (hB : ∀ y : B.carrier, B.proj 0 y = y)
    (n : ℕ) (x : (tensor A B).carrier) : (tensor A B).proj (n + 1) x = 0 := by
  rw [← tensorProj_deg0_zero hA hB x]
  exact (tensor A B).proj_orth (n + 1) 0 x (Nat.succ_ne_zero n)

lemma tensorD_deg0 {A B : NonPosDGA k}
    (hA : ∀ x : A.carrier, A.proj 0 x = x) (hB : ∀ y : B.carrier, B.proj 0 y = y)
    (x : (tensor A B).carrier) : (tensor A B).d x = 0 :=
  (tensor A B).d_zero x (tensorProj_deg0_zero hA hB x)

lemma acyclicFibration_surj_zero {E F : NonPosDGA k} {p : DGAHom E F}
    (hp : IsAcyclicFibration p) :
    ∀ y : F.carrier, F.proj 0 y = y → ∃ x : E.carrier, E.proj 0 x = x ∧ p x = y := by
  intro y hy
  obtain ⟨x₀, hx₀, -, b, hb, hdiff⟩ := (hp.2 0).2 y hy (F.d_zero y hy)
  obtain ⟨w, hw, hpw⟩ := hp.1 0 b hb
  refine ⟨x₀ - E.d w, by rw [map_sub, hx₀, E.d_graded 0 w hw], ?_⟩
  rw [map_sub, p.map_d, hpw]; change p x₀ - F.d b = y; rw [← hdiff]; abel

lemma proj_zero_aeval {E : NonPosDGA k} {e : E.carrier} (he : E.proj 0 e = e)
    (f : Polynomial k) : E.proj 0 (Polynomial.aeval e f) = Polynomial.aeval e f := by
  refine Polynomial.induction_on' f (fun p q hp hq => by rw [map_add, map_add, hp, hq]) ?_
  intro m a
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul]
  congr 1
  induction m with
  | zero => simpa using E.one_graded
  | succ m ih => rw [pow_succ]; exact E.mul_graded 0 0 (e ^ m) e ih he

lemma initHom_polyDGA_cofibration (k : Type) [Field k] :
    IsCofibration (initHom (polyDGA k)) := by
  intro E F p hp u v _
  have hvX : F.proj 0 (v Polynomial.X) = v Polynomial.X := by rw [← v.map_proj 0 Polynomial.X]; rfl
  obtain ⟨e, he0, hpe⟩ := acyclicFibration_surj_zero hp (v Polynomial.X) hvX
  let h : DGAHom (polyDGA k) E :=
    { toAlgHom := Polynomial.aeval e
      map_proj := fun n f => by
        cases n with
        | zero => exact (proj_zero_aeval he0 f).symm
        | succ n =>
          change Polynomial.aeval e 0 = E.proj (n + 1) (Polynomial.aeval e f)
          rw [map_zero, ← proj_zero_aeval he0 f]
          exact (E.proj_orth (n + 1) 0 _ (Nat.succ_ne_zero n)).symm
      map_d := fun f => by
        change Polynomial.aeval e 0 = E.d (Polynomial.aeval e f)
        rw [map_zero, E.d_zero _ (proj_zero_aeval he0 f)] }
  refine ⟨h, ?_, ?_⟩
  · apply dgaHom_ext; intro (c : k)
    change Polynomial.aeval e (algebraMap k (Polynomial k) c) = u.toAlgHom c
    rw [AlgHom.commutes]; exact (u.toAlgHom.commutes c).symm
  · apply dgaHom_ext
    have hEq : (p.comp h).toAlgHom = v.toAlgHom := by
      apply Polynomial.algHom_ext
      change p.toAlgHom (Polynomial.aeval e Polynomial.X) = v.toAlgHom Polynomial.X
      simpa using hpe
    exact fun x => congrArg (fun φ => φ x) hEq

def evalLinear (k : Type) [Field k] (r : k) : (polyDGA k).carrier →ₗ[k] k where
  toFun f := Polynomial.eval r (toP f)
  map_add' f g := Polynomial.eval_add (p := toP f) (q := toP g)
  map_smul' c f := by
    change Polynomial.eval r (c • toP f) = c * Polynomial.eval r (toP f)
    simp

def evalTensorLinear (k : Type) [Field k] (r s : k) :
    ((polyDGA k).carrier ⊗[k] (polyDGA k).carrier) →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map (evalLinear k r) (evalLinear k s))

lemma evalTensorLinear_tmul (k : Type) [Field k] (r s : k) (f g : (polyDGA k).carrier) :
    evalTensorLinear k r s (f ⊗ₜ[k] g) = Polynomial.eval r (toP f) * Polynomial.eval s (toP g) := rfl

def evalTensorHom (k : Type) [Field k] (r s : k) :
    (tensor (polyDGA k) (polyDGA k)).carrier →ₐ[k] k where
  toFun x := evalTensorLinear k r s x.toTensor
  map_one' := by
    change evalTensorLinear k r s ((1 : (polyDGA k).carrier) ⊗ₜ[k] (1 : (polyDGA k).carrier)) = 1
    rw [evalTensorLinear_tmul]
    change Polynomial.eval r (1 : Polynomial k) * Polynomial.eval s (1 : Polynomial k) = 1
    simp
  map_mul' x y := by
    change evalTensorLinear k r s (koszulMulBilin (polyDGA k) (polyDGA k) x.toTensor y.toTensor) =
      evalTensorLinear k r s x.toTensor * evalTensorLinear k r s y.toTensor
    refine TensorProduct.induction_on x.toTensor (by simp) (fun f₁ g₁ => ?_)
      (fun u v hu hv => by simp [hu, hv, add_mul])
    refine TensorProduct.induction_on y.toTensor (by simp) (fun f₂ g₂ => ?_)
      (fun u v hu hv => by simp [hu, hv, mul_add])
    rw [koszulMul_deg0 (A := polyDGA k) (B := polyDGA k) rfl rfl,
      evalTensorLinear_tmul, evalTensorLinear_tmul, evalTensorLinear_tmul]
    change Polynomial.eval r (toP f₁ * toP f₂) * Polynomial.eval s (toP g₁ * toP g₂) = _
    rw [Polynomial.eval_mul, Polynomial.eval_mul]; ring
  map_zero' := by change evalTensorLinear k r s 0 = 0; exact map_zero _
  map_add' x y := by change evalTensorLinear k r s (x.toTensor + y.toTensor) = _; exact map_add _ _ _
  commutes' c := by
    change evalTensorLinear k r s (c • ((1 : (polyDGA k).carrier) ⊗ₜ[k] (1 : (polyDGA k).carrier))) = c
    rw [map_smul, evalTensorLinear_tmul]
    change c * (Polynomial.eval r (1 : Polynomial k) * Polynomial.eval s (1 : Polynomial k)) = c
    simp

structure CounterCarrier (k : Type) [Field k] where
  f : (tensor (polyDGA k) (polyDGA k)).carrier
  m : k
  z : k

lemma cc_ext {a b : CounterCarrier k} (hf : a.f = b.f) (hm : a.m = b.m) (hz : a.z = b.z) :
    a = b := by
  cases a; cases b; cases hf; cases hm; cases hz; rfl

namespace CounterCarrier

variable {k : Type} [Field k]

instance : Zero (CounterCarrier k) := ⟨⟨0, 0, 0⟩⟩
instance : Add (CounterCarrier k) := ⟨fun a b => ⟨a.f + b.f, a.m + b.m, a.z + b.z⟩⟩
instance : Neg (CounterCarrier k) := ⟨fun a => ⟨-a.f, -a.m, -a.z⟩⟩
instance : Sub (CounterCarrier k) := ⟨fun a b => ⟨a.f - b.f, a.m - b.m, a.z - b.z⟩⟩
instance : One (CounterCarrier k) := ⟨⟨1, 0, 0⟩⟩
instance : Mul (CounterCarrier k) :=
  ⟨fun a b =>
    ⟨a.f * b.f,
     evalTensorHom k 1 0 a.f * b.m + a.m * evalTensorHom k 0 0 b.f,
     evalTensorHom k 1 0 a.f * b.z + a.z * evalTensorHom k 0 0 b.f⟩⟩

@[simp] lemma zero_f : (0 : CounterCarrier k).f = 0 := rfl
@[simp] lemma zero_m : (0 : CounterCarrier k).m = 0 := rfl
@[simp] lemma zero_z : (0 : CounterCarrier k).z = 0 := rfl
@[simp] lemma one_f : (1 : CounterCarrier k).f = 1 := rfl
@[simp] lemma one_m : (1 : CounterCarrier k).m = 0 := rfl
@[simp] lemma one_z : (1 : CounterCarrier k).z = 0 := rfl
@[simp] lemma add_f (a b : CounterCarrier k) : (a + b).f = a.f + b.f := rfl
@[simp] lemma add_m (a b : CounterCarrier k) : (a + b).m = a.m + b.m := rfl
@[simp] lemma add_z (a b : CounterCarrier k) : (a + b).z = a.z + b.z := rfl
@[simp] lemma neg_f (a : CounterCarrier k) : (-a).f = -a.f := rfl
@[simp] lemma neg_m (a : CounterCarrier k) : (-a).m = -a.m := rfl
@[simp] lemma neg_z (a : CounterCarrier k) : (-a).z = -a.z := rfl
@[simp] lemma mul_f (a b : CounterCarrier k) : (a * b).f = a.f * b.f := rfl
@[simp] lemma mul_m (a b : CounterCarrier k) :
    (a * b).m = evalTensorHom k 1 0 a.f * b.m + a.m * evalTensorHom k 0 0 b.f := rfl
@[simp] lemma mul_z (a b : CounterCarrier k) :
    (a * b).z = evalTensorHom k 1 0 a.f * b.z + a.z * evalTensorHom k 0 0 b.f := rfl

instance : AddCommGroup (CounterCarrier k) where
  add_assoc a b c := cc_ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := cc_ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := cc_ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := cc_ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := cc_ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := cc_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Ring (CounterCarrier k) where
  mul_assoc a b c := by refine cc_ext ?_ ?_ ?_ <;> simp [mul_assoc, map_mul] <;> ring
  one_mul a := by refine cc_ext ?_ ?_ ?_ <;> simp
  mul_one a := by refine cc_ext ?_ ?_ ?_ <;> simp
  left_distrib a b c := by refine cc_ext ?_ ?_ ?_ <;> simp [left_distrib, map_add] <;> ring
  right_distrib a b c := by refine cc_ext ?_ ?_ ?_ <;> simp [right_distrib, map_add] <;> ring
  zero_mul a := by refine cc_ext ?_ ?_ ?_ <;> simp
  mul_zero a := by refine cc_ext ?_ ?_ ?_ <;> simp

instance : Algebra k (CounterCarrier k) where
  smul c a := ⟨c • a.f, c * a.m, c * a.z⟩
  algebraMap :=
    { toFun := fun c => ⟨algebraMap k _ c, 0, 0⟩
      map_one' := by refine cc_ext ?_ ?_ ?_ <;> simp
      map_mul' := fun c d => by refine cc_ext ?_ ?_ ?_ <;> simp [map_mul]
      map_zero' := by refine cc_ext ?_ ?_ ?_ <;> simp
      map_add' := fun c d => by refine cc_ext ?_ ?_ ?_ <;> simp }
  commutes' c a := by
    refine cc_ext (Algebra.commutes c a.f) ?_ ?_
    · change evalTensorHom k 1 0 (algebraMap k _ c) * a.m + 0 * evalTensorHom k 0 0 a.f =
        evalTensorHom k 1 0 a.f * 0 + a.m * evalTensorHom k 0 0 (algebraMap k _ c)
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]; ring
    · change evalTensorHom k 1 0 (algebraMap k _ c) * a.z + 0 * evalTensorHom k 0 0 a.f =
        evalTensorHom k 1 0 a.f * 0 + a.z * evalTensorHom k 0 0 (algebraMap k _ c)
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]; ring
  smul_def' c a := by
    refine cc_ext (Algebra.smul_def c a.f) ?_ ?_
    · change c * a.m = evalTensorHom k 1 0 (algebraMap k _ c) * a.m + 0 * evalTensorHom k 0 0 a.f
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]; ring
    · change c * a.z = evalTensorHom k 1 0 (algebraMap k _ c) * a.z + 0 * evalTensorHom k 0 0 a.f
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]; ring

@[simp] lemma smul_f (c : k) (a : CounterCarrier k) : (c • a).f = c • a.f := rfl
@[simp] lemma smul_m (c : k) (a : CounterCarrier k) : (c • a).m = c * a.m := rfl
@[simp] lemma smul_z (c : k) (a : CounterCarrier k) : (c • a).z = c * a.z := rfl

end CounterCarrier

def counterD (k : Type) [Field k] : CounterCarrier k →ₗ[k] CounterCarrier k where
  toFun a := ⟨0, a.z, 0⟩
  map_add' _ _ := cc_ext (by simp) rfl (by simp)
  map_smul' _ _ := cc_ext (by simp) rfl (by simp)

@[simp] lemma counterD_f (a : CounterCarrier k) : (counterD k a).f = 0 := rfl
@[simp] lemma counterD_m (a : CounterCarrier k) : (counterD k a).m = a.z := rfl
@[simp] lemma counterD_z (a : CounterCarrier k) : (counterD k a).z = 0 := rfl

def counterE (k : Type) [Field k] : NonPosDGA k where
  carrier := CounterCarrier k
  proj
    | 0 => { toFun := fun a => ⟨a.f, a.m, 0⟩, map_add' := fun _ _ => cc_ext rfl rfl (by simp),
             map_smul' := fun _ _ => cc_ext rfl rfl (by simp) }
    | 1 => { toFun := fun a => ⟨0, 0, a.z⟩, map_add' := fun _ _ => cc_ext (by simp) (by simp) rfl,
             map_smul' := fun _ _ => cc_ext (by simp) (by simp) rfl }
    | _ + 2 => 0
  proj_idem n _ := by match n with | 0 => rfl | 1 => rfl | _ + 2 => rfl
  proj_orth m n _ h := by
    match m, n with
    | 0, 0 | 1, 1 => exact (h rfl).elim
    | 0, 1 | 0, _ + 2 | 1, 0 | 1, _ + 2 | _ + 2, _ => rfl
  proj_sum a := ⟨2, fun n hn => by match n with | 0 => omega | 1 => omega | _ + 2 => rfl, by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; refine cc_ext ?_ ?_ ?_ <;> simp⟩
  one_graded := rfl
  mul_graded m n a b ha hb := by
    match m, n with
    | 0, 0 =>
      have haz : a.z = 0 := (congrArg CounterCarrier.z ha).symm
      have hbz : b.z = 0 := (congrArg CounterCarrier.z hb).symm
      refine cc_ext rfl rfl (by simp [haz, hbz])
    | 0, 1 =>
      have hbf : b.f = 0 := (congrArg CounterCarrier.f hb).symm
      have hbm : b.m = 0 := (congrArg CounterCarrier.m hb).symm
      refine cc_ext (by simp [hbf]) (by simp [hbf, hbm]) rfl
    | 1, 0 =>
      have haf : a.f = 0 := (congrArg CounterCarrier.f ha).symm
      have ham : a.m = 0 := (congrArg CounterCarrier.m ha).symm
      refine cc_ext (by simp [haf]) (by simp [haf, ham]) rfl
    | 1, 1 =>
      have haf : a.f = 0 := (congrArg CounterCarrier.f ha).symm
      have ham : a.m = 0 := (congrArg CounterCarrier.m ha).symm
      have hbf : b.f = 0 := (congrArg CounterCarrier.f hb).symm
      refine cc_ext (by simp [haf]) (by simp [haf, ham]) (by simp [haf, hbf])
    | _ + 2, _ => have ha0 : a = 0 := ha.symm; subst ha0; simp
    | _, _ + 2 => have hb0 : b = 0 := hb.symm; subst hb0; simp
  d := counterD k
  d_zero a ha := by
    have haz : a.z = 0 := (congrArg CounterCarrier.z ha).symm
    exact cc_ext rfl haz rfl
  d_graded n a ha := by
    match n with
    | 0 => rfl
    | m + 1 =>
      have ha0 : a = 0 := ha.symm; subst ha0
      cases m <;> rfl
  d_comp_d _ := rfl
  d_mul n a b ha := by
    match n with
    | 0 =>
      have haz : a.z = 0 := (congrArg CounterCarrier.z ha).symm
      refine cc_ext ?_ ?_ ?_ <;> simp [haz]
    | 1 =>
      have haf : a.f = 0 := (congrArg CounterCarrier.f ha).symm
      refine cc_ext ?_ ?_ ?_ <;> simp [haf]
    | _ + 2 =>
      have ha0 : a = 0 := ha.symm; subst ha0
      refine cc_ext ?_ ?_ ?_ <;> simp

def counterP (k : Type) [Field k] :
    DGAHom (counterE k) (tensor (polyDGA k) (polyDGA k)) where
  toAlgHom :=
    { toFun := CounterCarrier.f, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  map_proj n a := by
    match n with
    | 0 => exact (tensorProj_deg0_zero (fun _ => rfl) (fun _ => rfl) a.f).symm
    | 1 => exact (tensorProj_deg0_succ (fun _ => rfl) (fun _ => rfl) 0 a.f).symm
    | m + 2 => exact (tensorProj_deg0_succ (fun _ => rfl) (fun _ => rfl) (m + 1) a.f).symm
  map_d a := (tensorD_deg0 (fun _ => rfl) (fun _ => rfl) a.f).symm

lemma counterP_acyclicFibration (k : Type) [Field k] : IsAcyclicFibration (counterP k) := by
  refine ⟨?_, fun n => ⟨?_, ?_⟩⟩
  · intro n y hy
    have hy0 : y = 0 := hy.symm.trans (tensorProj_deg0_succ (fun _ => rfl) (fun _ => rfl) n y)
    exact ⟨0, map_zero _, by simp [hy0]⟩
  · rintro x hx hdx ⟨b, -, hdb⟩
    have hfx : x.f = 0 := hdb.symm.trans
      (tensorD_deg0 (A := polyDGA k) (B := polyDGA k) (fun _ => rfl) (fun _ => rfl) b)
    match n with
    | 0 =>
      have hxz : x.z = 0 := (congrArg CounterCarrier.z hx).symm
      exact ⟨⟨0, 0, x.m⟩, rfl, cc_ext hfx.symm rfl hxz.symm⟩
    | 1 =>
      have hxm : x.m = 0 := (congrArg CounterCarrier.m hx).symm
      have hxz : x.z = 0 := congrArg CounterCarrier.m hdx
      exact ⟨0, map_zero _, cc_ext hfx.symm hxm.symm hxz.symm⟩
    | _ + 2 =>
      have hx0 : x = 0 := hx.symm
      exact ⟨0, map_zero _, by rw [hx0, map_zero]⟩
  · intro y hy _
    match n with
    | 0 => exact ⟨⟨y, 0, 0⟩, rfl, rfl, 0, map_zero _, by change y - y = _; simp⟩
    | m + 1 =>
      have hy0 : y = 0 := hy.symm.trans (tensorProj_deg0_succ (fun _ => rfl) (fun _ => rfl) m y)
      exact ⟨0, map_zero _, map_zero _, 0, map_zero _, by simp [hy0]⟩

def leftLeg (k : Type) [Field k] :
    DGAHom (tensor (polyDGA k) (unitDGA k)) (counterE k) where
  toAlgHom :=
    { toFun := fun x =>
        (⟨(tensorHom (DGAHom.id (polyDGA k)) (initHom (polyDGA k))) x, 0, 0⟩ : CounterCarrier k)
      map_one' := cc_ext (map_one _) rfl rfl
      map_mul' := fun x y =>
        cc_ext (map_mul (tensorHom (DGAHom.id (polyDGA k)) (initHom (polyDGA k))).toAlgHom x y)
          (by change 0 = evalTensorHom k 1 0 _ * 0 + 0 * evalTensorHom k 0 0 _; simp)
          (by change 0 = evalTensorHom k 1 0 _ * 0 + 0 * evalTensorHom k 0 0 _; simp)
      map_zero' := cc_ext (map_zero _) rfl rfl
      map_add' := fun x y =>
        cc_ext (map_add (tensorHom (DGAHom.id (polyDGA k)) (initHom (polyDGA k))).toAlgHom x y)
          (by change (0 : k) = 0 + 0; simp) (by change (0 : k) = 0 + 0; simp)
      commutes' := fun c =>
        cc_ext (AlgHom.commutes (tensorHom (DGAHom.id (polyDGA k)) (initHom (polyDGA k))).toAlgHom c)
          rfl rfl }
  map_proj n x := by
    match n with
    | 0 =>
      rw [tensorProj_deg0_zero (A := polyDGA k) (B := unitDGA k) (fun _ => rfl) (fun _ => rfl) x]
      rfl
    | 1 =>
      rw [tensorProj_deg0_succ (A := polyDGA k) (B := unitDGA k) (fun _ => rfl) (fun _ => rfl) 0 x]
      exact cc_ext (map_zero _) rfl rfl
    | m + 2 =>
      rw [tensorProj_deg0_succ (A := polyDGA k) (B := unitDGA k)
        (fun _ => rfl) (fun _ => rfl) (m + 1) x]
      exact cc_ext (map_zero _) rfl rfl
  map_d x := by
    rw [tensorD_deg0 (A := polyDGA k) (B := unitDGA k) (fun _ => rfl) (fun _ => rfl) x]
    exact cc_ext (map_zero _) rfl rfl

def eY (k : Type) [Field k] : (counterE k).carrier :=
  ⟨⟨(1 : (polyDGA k).carrier) ⊗ₜ[k] ofP Polynomial.X⟩, 1, 0⟩

def rightLegMap (k : Type) [Field k] :
    ((unitDGA k).carrier ⊗[k] (polyDGA k).carrier) →ₗ[k] (counterE k).carrier :=
  let uMap : (unitDGA k).carrier →ₗ[k] k :=
    { toFun := toK, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let pMap : (polyDGA k).carrier →ₗ[k] (counterE k).carrier :=
    { toFun := fun g => Polynomial.aeval (eY k) (toP g)
      map_add' := fun g₁ g₂ => map_add (Polynomial.aeval (eY k)) (toP g₁) (toP g₂)
      map_smul' := fun c g => map_smul (Polynomial.aeval (eY k)) c (toP g) }
  (TensorProduct.lid k (counterE k).carrier).toLinearMap.comp (TensorProduct.map uMap pMap)

lemma rightLegMap_tmul (k : Type) [Field k] (c : (unitDGA k).carrier) (g : (polyDGA k).carrier) :
    rightLegMap k (c ⊗ₜ[k] g) = toK c • Polynomial.aeval (eY k) (toP g) := rfl

def rightLeg (k : Type) [Field k] :
    DGAHom (tensor (unitDGA k) (polyDGA k)) (counterE k) where
  toAlgHom :=
    { toFun := fun x => rightLegMap k x.toTensor
      map_one' := by
        change rightLegMap k ((1 : (unitDGA k).carrier) ⊗ₜ[k] (1 : (polyDGA k).carrier)) = 1
        rw [rightLegMap_tmul]
        change (1 : k) • Polynomial.aeval (eY k) (1 : Polynomial k) = 1
        simp
      map_mul' := fun x y => by
        change rightLegMap k (koszulMulBilin (unitDGA k) (polyDGA k) x.toTensor y.toTensor) =
          rightLegMap k x.toTensor * rightLegMap k y.toTensor
        refine TensorProduct.induction_on x.toTensor (by simp) (fun c₁ g₁ => ?_)
          (fun u v hu hv => by simp [hu, hv, add_mul])
        refine TensorProduct.induction_on y.toTensor (by simp) (fun c₂ g₂ => ?_)
          (fun u v hu hv => by simp [hu, hv, mul_add])
        rw [koszulMul_deg0 (A := unitDGA k) (B := polyDGA k) rfl rfl,
          rightLegMap_tmul, rightLegMap_tmul, rightLegMap_tmul]
        change (toK c₁ * toK c₂) • Polynomial.aeval (eY k) (toP g₁ * toP g₂) = _
        rw [map_mul, smul_mul_smul_comm]
      map_zero' := by change rightLegMap k 0 = 0; exact map_zero _
      map_add' := fun x y => by change rightLegMap k (x.toTensor + y.toTensor) = _; exact map_add _ _ _
      commutes' := fun c => by
        change rightLegMap k (c • ((1 : (unitDGA k).carrier) ⊗ₜ[k] (1 : (polyDGA k).carrier))) =
          algebraMap k _ c
        rw [map_smul, rightLegMap_tmul]
        change c • ((1 : k) • Polynomial.aeval (eY k) (1 : Polynomial k)) = algebraMap k _ c
        simp [Algebra.algebraMap_eq_smul_one] }
  map_proj n x := by
    have h0 : ∀ t, (counterE k).proj 0 (rightLegMap k t) = rightLegMap k t := fun t => by
      refine TensorProduct.induction_on t (by simp) (fun c g => ?_)
        (fun u v hu hv => by simp [hu, hv])
      rw [rightLegMap_tmul, map_smul, proj_zero_aeval (E := counterE k) rfl (toP g)]
    cases n with
    | zero =>
      rw [tensorProj_deg0_zero (A := unitDGA k) (B := polyDGA k) (fun _ => rfl) (fun _ => rfl) x]
      exact (h0 x.toTensor).symm
    | succ m =>
      rw [tensorProj_deg0_succ (A := unitDGA k) (B := polyDGA k) (fun _ => rfl) (fun _ => rfl) m x]
      change rightLegMap k 0 = (counterE k).proj (m + 1) (rightLegMap k x.toTensor)
      rw [map_zero, ← h0 x.toTensor]
      exact ((counterE k).proj_orth (m + 1) 0 _ (Nat.succ_ne_zero m)).symm
  map_d x := by
    rw [tensorD_deg0 (A := unitDGA k) (B := polyDGA k) (fun _ => rfl) (fun _ => rfl) x]
    change rightLegMap k 0 = (counterE k).d (rightLegMap k x.toTensor)
    rw [map_zero]; symm
    refine TensorProduct.induction_on x.toTensor (by simp) (fun c g => ?_)
      (fun u v hu hv => by simp [hu, hv])
    rw [rightLegMap_tmul, map_smul, (counterE k).d_zero _ (proj_zero_aeval (E := counterE k) rfl (toP g)),
      smul_zero]

theorem not_monoidalModelCategory (k : Type) [Field k] : ¬ IsMonoidalModelCategory k := by
  intro hMMC
  have hcof : IsCofibration (initHom (polyDGA k)) := initHom_polyDGA_cofibration k
  obtain ⟨P, j₁, j₂, q, hpo, hqj₁, hqj₂, hqcof, -⟩ :=
    hMMC.1 (initHom (polyDGA k)) (initHom (polyDGA k)) hcof hcof
  have hcompat :
      (leftLeg k).comp (tensorHom (initHom (polyDGA k)) (DGAHom.id (unitDGA k))) =
      (rightLeg k).comp (tensorHom (DGAHom.id (unitDGA k)) (initHom (polyDGA k))) := by
    apply dgaHom_ext; intro x
    let φL := ((leftLeg k).comp (tensorHom (initHom (polyDGA k)) (DGAHom.id (unitDGA k)))).toAlgHom
    let φR := ((rightLeg k).comp (tensorHom (DGAHom.id (unitDGA k)) (initHom (polyDGA k)))).toAlgHom
    change φL x = φR x
    cases x with | mk xt =>
    refine TensorProduct.induction_on xt
      (by change φL 0 = φR 0; simp)
      (fun (c₁ c₂ : (unitDGA k).carrier) => ?_)
      (fun u v hu hv => by
        change φL (tmk u + tmk v) = φR (tmk u + tmk v)
        rw [map_add, map_add]; exact congrArg₂ (· + ·) hu hv)
    have htmul : (tmk (c₁ ⊗ₜ[k] c₂) : (tensor (unitDGA k) (unitDGA k)).carrier) =
        algebraMap k (tensor (unitDGA k) (unitDGA k)).carrier (toK c₁ * toK c₂) := by
      apply dgaTensor_ext
      change c₁ ⊗ₜ[k] c₂ = (toK c₁ * toK c₂) •
        ((1 : (unitDGA k).carrier) ⊗ₜ[k] (1 : (unitDGA k).carrier))
      rw [mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      congr 1
      · exact (mul_one (toK c₁)).symm
      · exact (mul_one (toK c₂)).symm
    change φL (tmk (c₁ ⊗ₜ[k] c₂)) = φR (tmk (c₁ ⊗ₜ[k] c₂))
    rw [htmul, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨u, ⟨huj₁, huj₂⟩, _⟩ := hpo.2 (counterE k) (leftLeg k) (rightLeg k) hcompat
  have hpu_j₁ : ((counterP k).comp u).comp j₁ = q.comp j₁ := by
    have : ((counterP k).comp u).comp j₁ = (counterP k).comp (u.comp j₁) := by
      apply dgaHom_ext; intro _; rfl
    rw [this, huj₁, hqj₁]; apply dgaHom_ext; intro _; rfl
  have hpu_j₂ : ((counterP k).comp u).comp j₂ = q.comp j₂ := by
    have : ((counterP k).comp u).comp j₂ = (counterP k).comp (u.comp j₂) := by
      apply dgaHom_ext; intro _; rfl
    rw [this, huj₂, hqj₂]
    apply dgaHom_ext; intro x
    let ψL := ((counterP k).comp (rightLeg k)).toAlgHom
    let ψR := (tensorHom (initHom (polyDGA k)) (DGAHom.id (polyDGA k))).toAlgHom
    change ψL x = ψR x
    cases x with | mk xt =>
    refine TensorProduct.induction_on xt
      (by change ψL 0 = ψR 0; simp)
      (fun (c : (unitDGA k).carrier) (g : (polyDGA k).carrier) => ?_)
      (fun v w hv hw => by
        change ψL (tmk v + tmk w) = ψR (tmk v + tmk w)
        rw [map_add, map_add]; exact congrArg₂ (· + ·) hv hw)
    have haeval : ∀ p : Polynomial k, (Polynomial.aeval (eY k) p).f =
        DGATensor.mk ((1 : (polyDGA k).carrier) ⊗ₜ[k] ofP p) := by
      intro p
      refine Polynomial.induction_on' p (fun p₁ p₂ hp₁ hp₂ => by
        rw [map_add]; change (Polynomial.aeval (eY k) p₁).f + (Polynomial.aeval (eY k) p₂).f = _
        rw [hp₁, hp₂]; apply dgaTensor_ext
        exact (TensorProduct.tmul_add (1 : (polyDGA k).carrier) (ofP p₁) (ofP p₂)).symm) ?_
      intro m a
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      change a • ((eY k) ^ m).f = DGATensor.mk ((1 : (polyDGA k).carrier) ⊗ₜ[k]
        ofP (Polynomial.monomial m a))
      have hpow : ∀ n : ℕ, ((eY k) ^ n).f =
          DGATensor.mk ((1 : (polyDGA k).carrier) ⊗ₜ[k] ofP (Polynomial.X ^ n)) := by
        intro n; induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ, pow_succ]
          change ((eY k) ^ n).f * (eY k).f = _
          rw [ih]; apply dgaTensor_ext
          change koszulMulBilin (polyDGA k) (polyDGA k)
              ((1 : (polyDGA k).carrier) ⊗ₜ[k] ofP (Polynomial.X ^ n))
              ((1 : (polyDGA k).carrier) ⊗ₜ[k] ofP Polynomial.X) = _
          rw [koszulMul_deg0 (A := polyDGA k) (B := polyDGA k) rfl rfl, mul_one]; rfl
      rw [hpow m]; apply dgaTensor_ext
      change a • ((1 : (polyDGA k).carrier) ⊗ₜ[k] ofP (Polynomial.X ^ m)) =
        (1 : (polyDGA k).carrier) ⊗ₜ[k] ofP (Polynomial.monomial m a)
      rw [← TensorProduct.tmul_smul]
      congr 1
      change a • (Polynomial.X ^ m : Polynomial k) = Polynomial.monomial m a
      exact Polynomial.smul_X_eq_monomial
    change (rightLegMap k (c ⊗ₜ[k] g)).f =
      DGATensor.mk (TensorProduct.map (initHom (polyDGA k)).toAlgHom.toLinearMap
        (DGAHom.id (polyDGA k)).toAlgHom.toLinearMap (c ⊗ₜ[k] g))
    rw [rightLegMap_tmul, TensorProduct.map_tmul]
    change toK c • (Polynomial.aeval (eY k) (toP g)).f = _
    rw [haeval (toP g)]
    apply dgaTensor_ext
    change toK c • ((1 : (polyDGA k).carrier) ⊗ₜ[k] ofP (toP g)) =
      (ofP (Polynomial.C (toK c))) ⊗ₜ[k] g
    rw [TensorProduct.smul_tmul']
    congr 1
    change toK c • (1 : Polynomial k) = Polynomial.C (toK c)
    rw [Algebra.smul_def, mul_one]; rfl
  have hpu : (counterP k).comp u = q := by
    have hcomp_q : (q.comp j₁).comp (tensorHom (initHom (polyDGA k)) (DGAHom.id (unitDGA k))) =
        (q.comp j₂).comp (tensorHom (DGAHom.id (unitDGA k)) (initHom (polyDGA k))) := by
      have hA : ∀ {A B C D : NonPosDGA k} (f : DGAHom C D) (g : DGAHom B C) (h : DGAHom A B),
          (f.comp g).comp h = f.comp (g.comp h) := fun _ _ _ => by apply dgaHom_ext; intro _; rfl
      rw [hA, hA, hpo.1]
    obtain ⟨w, -, huniq⟩ :=
      hpo.2 (tensor (polyDGA k) (polyDGA k)) (q.comp j₁) (q.comp j₂) hcomp_q
    exact (huniq ((counterP k).comp u) ⟨hpu_j₁, hpu_j₂⟩).trans (huniq q ⟨rfl, rfl⟩).symm
  obtain ⟨h, hhq, -⟩ := hqcof (counterP k) (counterP_acyclicFibration k) u
    (DGAHom.id (tensor (polyDGA k) (polyDGA k)))
    (hpu.trans (by apply dgaHom_ext; intro _; rfl))
  let xL : (tensor (polyDGA k) (unitDGA k)).carrier :=
    DGATensor.mk (ofP Polynomial.X ⊗ₜ[k] (1 : (unitDGA k).carrier))
  let yR_in : (tensor (unitDGA k) (polyDGA k)).carrier :=
    DGATensor.mk ((1 : (unitDGA k).carrier) ⊗ₜ[k] ofP Polynomial.X)
  let xR : (tensor (polyDGA k) (polyDGA k)).carrier :=
    DGATensor.mk (ofP Polynomial.X ⊗ₜ[k] (1 : (polyDGA k).carrier))
  let yR : (tensor (polyDGA k) (polyDGA k)).carrier :=
    DGATensor.mk ((1 : (polyDGA k).carrier) ⊗ₜ[k] ofP Polynomial.X)
  have hxR_eq : (tensorHom (DGAHom.id (polyDGA k)) (initHom (polyDGA k))) xL = xR := by
    apply dgaTensor_ext
    dsimp only [xL, xR]
    change TensorProduct.map _ _ (ofP Polynomial.X ⊗ₜ[k] (1 : (unitDGA k).carrier)) = _
    rw [TensorProduct.map_tmul]
    congr 1
  have hyR_eq : (tensorHom (initHom (polyDGA k)) (DGAHom.id (polyDGA k))) yR_in = yR := by
    apply dgaTensor_ext
    dsimp only [yR_in, yR]
    change TensorProduct.map _ _ ((1 : (unitDGA k).carrier) ⊗ₜ[k] ofP Polynomial.X) = _
    rw [TensorProduct.map_tmul]
    congr 1
  have hhx : h xR = ⟨xR, 0, 0⟩ := by
    have h1 := congrArg (fun f : DGAHom P (counterE k) => f (j₁ xL)) hhq
    have h2 := congrArg (fun f : DGAHom _ _ => f xL) hqj₁
    have h3 := congrArg (fun f : DGAHom _ _ => f xL) huj₁
    change h (q (j₁ xL)) = u (j₁ xL) at h1
    change q (j₁ xL) = _ at h2
    change u (j₁ xL) = leftLeg k xL at h3
    rw [h2, hxR_eq, h3] at h1; rw [h1]; exact cc_ext hxR_eq rfl rfl
  have hhy : h yR = ⟨yR, 1, 0⟩ := by
    have h1 := congrArg (fun f : DGAHom P (counterE k) => f (j₂ yR_in)) hhq
    have h2 := congrArg (fun f : DGAHom _ _ => f yR_in) hqj₂
    have h3 := congrArg (fun f : DGAHom _ _ => f yR_in) huj₂
    change h (q (j₂ yR_in)) = u (j₂ yR_in) at h1
    change q (j₂ yR_in) = _ at h2
    change u (j₂ yR_in) = rightLeg k yR_in at h3
    rw [h2, hyR_eq, h3] at h1; rw [h1]
    change rightLegMap k ((1 : (unitDGA k).carrier) ⊗ₜ[k] ofP Polynomial.X) = ⟨yR, 1, 0⟩
    rw [rightLegMap_tmul]
    change (1 : k) • Polynomial.aeval (eY k) Polynomial.X = ⟨yR, 1, 0⟩
    rw [one_smul, Polynomial.aeval_X]; rfl
  have hcomm_xy : xR * yR = yR * xR := by
    apply dgaTensor_ext
    dsimp only [xR, yR]
    change koszulMulBilin (polyDGA k) (polyDGA k)
        (ofP Polynomial.X ⊗ₜ[k] (1 : (polyDGA k).carrier))
        ((1 : (polyDGA k).carrier) ⊗ₜ[k] ofP Polynomial.X) =
      koszulMulBilin (polyDGA k) (polyDGA k)
        ((1 : (polyDGA k).carrier) ⊗ₜ[k] ofP Polynomial.X)
        (ofP Polynomial.X ⊗ₜ[k] (1 : (polyDGA k).carrier))
    rw [koszulMul_deg0 (A := polyDGA k) (B := polyDGA k) rfl rfl,
      koszulMul_deg0 (A := polyDGA k) (B := polyDGA k) rfl rfl, mul_one, one_mul]
  have hcomm_h : h xR * h yR = h yR * h xR := by
    change h.toAlgHom xR * h.toAlgHom yR = h.toAlgHom yR * h.toAlgHom xR
    rw [← map_mul, ← map_mul, hcomm_xy]
  rw [hhx, hhy] at hcomm_h
  have hm := congrArg CounterCarrier.m hcomm_h
  change evalTensorHom k 1 0 xR * 1 + 0 * evalTensorHom k 0 0 yR =
    evalTensorHom k 1 0 yR * 0 + 1 * evalTensorHom k 0 0 xR at hm
  have hev1 : evalTensorHom k 1 0 xR = 1 := by
    change evalTensorLinear k 1 0 (ofP Polynomial.X ⊗ₜ[k] (1 : (polyDGA k).carrier)) = 1
    rw [evalTensorLinear_tmul]
    change Polynomial.eval (1 : k) Polynomial.X * Polynomial.eval (0 : k) 1 = 1
    simp
  have hev0 : evalTensorHom k 0 0 xR = 0 := by
    change evalTensorLinear k 0 0 (ofP Polynomial.X ⊗ₜ[k] (1 : (polyDGA k).carrier)) = 0
    rw [evalTensorLinear_tmul]
    change Polynomial.eval (0 : k) Polynomial.X * Polynomial.eval (0 : k) 1 = 0
    simp
  rw [hev1, hev0] at hm
  simp at hm

end Helpers

end OMA.P_mo_311436

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311436.main) := by
  intro h
  exact OMA.P_mo_311436.not_monoidalModelCategory ℚ (h ℚ)
