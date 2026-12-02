import Mathlib

/-!
# Is DGA^- a monoidal model category?

Source: https://mathoverflow.net/questions/311436

Let `DGA^-` denote the category of non-positively graded differential graded algebras over a field
`k` with differentials of cohomological degree `+1`. We index non-positive cohomological degree
`-n` by `n : ℕ`, so `proj n` projects onto cohomological degree `-n`, multiplication sends
`(m, n)` to `m + n`, and the differential `d` sends degree `-(n + 1)` to `-n` and vanishes on
degree `0`.

The standard projective model structure on `DGA^-` has:
* Weak equivalences: quasi-isomorphisms (morphisms inducing isomorphisms on cohomology in every
  degree `-n`, `n : ℕ`).
* Fibrations: morphisms that are surjective in every negative degree `-(n + 1)`.
* Cofibrations: morphisms having the left-lifting property with respect to all acyclic fibrations.

The monoidal product is the Koszul-signed tensor product `A ⊗ B` of differential graded algebras.
The question asks whether `DGA^-` with this model structure and tensor product is a monoidal model
category (in particular, whether it satisfies the pushout-product axiom and the unit axiom of
Hovey, Model Categories, Definition 4.2.6).
-/

namespace OMA.S_mo_311436

open scoped TensorProduct

/-- A non-positively graded associative unital differential graded algebra over a field `k`
with differential of cohomological degree `+1`. The index `n : ℕ` represents cohomological
degree `-n`. -/
structure NonPosDGA (k : Type) [Field k] where
  carrier : Type
  [ring : Ring carrier]
  [algebra : Algebra k carrier]
  proj : ℕ → (carrier →ₗ[k] carrier)
  proj_idem : ∀ n x, proj n (proj n x) = proj n x
  proj_orth : ∀ m n x, m ≠ n → proj m (proj n x) = 0
  proj_sum : ∀ x, ∃ N : ℕ, (∀ n, N ≤ n → proj n x = 0) ∧
    (∑ n ∈ Finset.range N, proj n x) = x
  one_graded : proj 0 1 = 1
  mul_graded : ∀ m n x y, proj m x = x → proj n y = y → proj (m + n) (x * y) = x * y
  d : carrier →ₗ[k] carrier
  d_zero : ∀ x, proj 0 x = x → d x = 0
  d_graded : ∀ n x, proj (n + 1) x = x → proj n (d x) = d x
  d_comp_d : ∀ x, d (d x) = 0
  d_mul : ∀ n x y, proj n x = x → d (x * y) = d x * y + (-1 : k) ^ n • (x * d y)

instance {k : Type} [Field k] (A : NonPosDGA k) : Ring A.carrier := A.ring
instance {k : Type} [Field k] (A : NonPosDGA k) : Algebra k A.carrier := A.algebra

/-- A morphism of non-positively graded DGAs over `k`. -/
structure DGAHom {k : Type} [Field k] (A B : NonPosDGA k) where
  toAlgHom : A.carrier →ₐ[k] B.carrier
  map_proj : ∀ n x, toAlgHom (A.proj n x) = B.proj n (toAlgHom x)
  map_d : ∀ x, toAlgHom (A.d x) = B.d (toAlgHom x)

namespace DGAHom

variable {k : Type} [Field k]

instance {A B : NonPosDGA k} : CoeFun (DGAHom A B) (fun _ => A.carrier → B.carrier) :=
  ⟨fun f => f.toAlgHom⟩

def id (A : NonPosDGA k) : DGAHom A A where
  toAlgHom := AlgHom.id k A.carrier
  map_proj _ _ := (Eq.refl _)
  map_d _ := (Eq.refl _)

def comp {A B C : NonPosDGA k} (g : DGAHom B C) (f : DGAHom A B) : DGAHom A C where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_proj n x := by simp [f.map_proj, g.map_proj]
  map_d x := by simp [f.map_d, g.map_d]

end DGAHom

/-- A fibration in `DGA^-` is a morphism surjective in all negative cohomological degrees
`-(n + 1)`. -/
def IsFibration {k : Type} [Field k] {A B : NonPosDGA k} (f : DGAHom A B) : Prop :=
  ∀ n : ℕ, ∀ y : B.carrier, B.proj (n + 1) y = y →
    ∃ x : A.carrier, A.proj (n + 1) x = x ∧ f x = y

/-- A quasi-isomorphism in `DGA^-` is a morphism inducing an isomorphism on cohomology
`H^{-n}(A) → H^{-n}(B)` for every `n : ℕ`. -/
def IsQuasiIso {k : Type} [Field k] {A B : NonPosDGA k} (f : DGAHom A B) : Prop :=
  ∀ n : ℕ,
    (∀ x : A.carrier, A.proj n x = x → A.d x = 0 →
      (∃ b : B.carrier, B.proj (n + 1) b = b ∧ B.d b = f x) →
      ∃ a : A.carrier, A.proj (n + 1) a = a ∧ A.d a = x) ∧
    (∀ y : B.carrier, B.proj n y = y → B.d y = 0 →
      ∃ x : A.carrier, A.proj n x = x ∧ A.d x = 0 ∧
        ∃ b : B.carrier, B.proj (n + 1) b = b ∧ f x - y = B.d b)

/-- An acyclic fibration is a morphism that is both a fibration and a quasi-isomorphism. -/
def IsAcyclicFibration {k : Type} [Field k] {A B : NonPosDGA k} (f : DGAHom A B) : Prop :=
  IsFibration f ∧ IsQuasiIso f

/-- A cofibration is a morphism with the left-lifting property against all acyclic fibrations. -/
def IsCofibration {k : Type} [Field k] {A B : NonPosDGA k} (i : DGAHom A B) : Prop :=
  ∀ {E F : NonPosDGA k} (p : DGAHom E F), IsAcyclicFibration p →
    ∀ (u : DGAHom A E) (v : DGAHom B F),
      p.comp u = v.comp i →
      ∃ h : DGAHom B E, h.comp i = u ∧ p.comp h = v

/-- The monoidal unit (and initial object) `k`, concentrated in cohomological degree `0`. -/
def unitDGA (k : Type) [Field k] : NonPosDGA k where
  carrier := k
  proj n := if n = 0 then LinearMap.id else 0
  proj_idem n x := by split_ifs <;> simp
  proj_orth m n x h := by
    split_ifs with hm hn
    · exact (h (hm.trans hn.symm)).elim
    · simp
    · simp
    · simp
  proj_sum x := ⟨1, fun n hn => by simp [Nat.ne_of_gt hn], by simp⟩
  one_graded := by simp
  mul_graded m n x y hx hy := by
    cases m with
    | zero =>
      cases n with
      | zero => simp
      | succ n => simp at hy; subst hy; simp
    | succ m => simp at hx; subst hx; simp
  d := 0
  d_zero _ _ := (Eq.refl _)
  d_graded _ _ _ := by simp
  d_comp_d _ := (Eq.refl _)
  d_mul _ _ _ _ := by simp

/-- The unique morphism from the initial/unit DGA `k` into any `NonPosDGA k`. -/
def initHom {k : Type} [Field k] (A : NonPosDGA k) : DGAHom (unitDGA k) A where
  toAlgHom := Algebra.ofId k A.carrier
  map_proj n (c : k) := by
    cases n with
    | zero =>
      change algebraMap k A.carrier c = A.proj 0 (algebraMap k A.carrier c)
      rw [Algebra.algebraMap_eq_smul_one, map_smul, A.one_graded]
    | succ n =>
      change algebraMap k A.carrier 0 = A.proj (n + 1) (algebraMap k A.carrier c)
      rw [map_zero, Algebra.algebraMap_eq_smul_one, map_smul]
      have h0 : A.proj (n + 1) 1 = 0 := by
        rw [← A.one_graded]
        exact A.proj_orth (n + 1) 0 1 (Nat.succ_ne_zero n)
      rw [h0, smul_zero]
  map_d (c : k) := by
    change algebraMap k A.carrier 0 = A.d (algebraMap k A.carrier c)
    rw [map_zero, Algebra.algebraMap_eq_smul_one, map_smul, A.d_zero 1 A.one_graded, smul_zero]

section TensorConstruction

variable {k : Type} [Field k]

/-- Decompose an element of `A` into a finitely supported function `ℕ →₀ A.carrier`. -/
noncomputable def toFinsupp (A : NonPosDGA k) : A.carrier →ₗ[k] (ℕ →₀ A.carrier) where
  toFun x :=
    Finsupp.ofSupportFinite (fun n => A.proj n x) (by
      obtain ⟨N, hN, -⟩ := A.proj_sum x
      refine (Finset.range N).finite_toSet.subset fun n hn => ?_
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra h
      exact hn (hN n (Nat.le_of_not_lt h)))
  map_add' x y := by
    ext n
    change A.proj n (x + y) = A.proj n x + A.proj n y
    exact map_add (A.proj n) x y
  map_smul' c x := by
    ext n
    change A.proj n (c • x) = c • A.proj n x
    exact map_smul (A.proj n) c x

/-- Koszul-signed bilinear multiplication on `A.carrier ⊗[k] B.carrier`. -/
noncomputable def koszulMulBilin (A B : NonPosDGA k) :
    (A.carrier ⊗[k] B.carrier) →ₗ[k] (A.carrier ⊗[k] B.carrier) →ₗ[k]
      (A.carrier ⊗[k] B.carrier) :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun a₁ b₁ =>
      TensorProduct.lift <| LinearMap.mk₂ k
        (fun a₂ b₂ =>
          (toFinsupp B b₁).sum fun q b₁q =>
            (toFinsupp A a₂).sum fun p a₂p =>
              ((-1 : k) ^ (q * p)) • ((a₁ * a₂p) ⊗ₜ[k] (b₁q * b₂)))
        (fun a₂ a₂' b₂ => by
          rw [map_add]
          simp only [Finsupp.sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr (Eq.refl _) fun q _ => ?_
          change ((toFinsupp A a₂ + toFinsupp A a₂').sum fun p a₂p =>
              ((-1 : k) ^ (q * p)) • ((a₁ * a₂p) ⊗ₜ[k] (toFinsupp B b₁ q * b₂))) =
            ((toFinsupp A a₂).sum fun p a₂p =>
              ((-1 : k) ^ (q * p)) • ((a₁ * a₂p) ⊗ₜ[k] (toFinsupp B b₁ q * b₂))) +
            ((toFinsupp A a₂').sum fun p a₂p =>
              ((-1 : k) ^ (q * p)) • ((a₁ * a₂p) ⊗ₜ[k] (toFinsupp B b₁ q * b₂)))
          rw [Finsupp.sum_add_index']
          · intro p; simp
          · intro p u v; simp [mul_add, TensorProduct.add_tmul, smul_add])
        (fun c a₂ b₂ => by
          rw [map_smul, Finsupp.sum, Finsupp.sum, Finset.smul_sum]
          refine Finset.sum_congr (Eq.refl _) fun q _ => ?_
          rw [Finsupp.sum_smul_index' (by intro p; simp)]
          simp only [Finsupp.sum, Finset.smul_sum]
          refine Finset.sum_congr (Eq.refl _) fun p _ => ?_
          simp only [mul_smul_comm, TensorProduct.smul_tmul']
          rw [smul_comm])
        (fun a₂ b₂ b₂' => by
          simp only [Finsupp.sum, mul_add, TensorProduct.tmul_add, smul_add,
            Finset.sum_add_distrib])
        (fun c a₂ b₂ => by
          simp only [Finsupp.sum, mul_smul_comm, TensorProduct.tmul_smul, Finset.smul_sum]
          refine Finset.sum_congr (Eq.refl _) fun q _ => Finset.sum_congr (Eq.refl _) fun p _ => ?_
          rw [smul_comm]))
    (fun a₁ a₁' b₁ => by
      apply TensorProduct.ext'
      intro a₂ b₂
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        Finsupp.sum, add_mul, TensorProduct.add_tmul, smul_add, Finset.sum_add_distrib])
    (fun c a₁ b₁ => by
      apply TensorProduct.ext'
      intro a₂ b₂
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        Finsupp.sum, smul_mul_assoc, TensorProduct.smul_tmul', Finset.smul_sum]
      refine Finset.sum_congr (Eq.refl _) fun q _ => Finset.sum_congr (Eq.refl _) fun p _ => ?_
      rw [smul_comm])
    (fun a₁ b₁ b₁' => by
      apply TensorProduct.ext'
      intro a₂ b₂
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_add]
      rw [Finsupp.sum_add_index']
      · intro q; simp
      · intro q u v
        simp only [Finsupp.sum, add_mul, TensorProduct.tmul_add, smul_add,
          Finset.sum_add_distrib])
    (fun c a₁ b₁ => by
      apply TensorProduct.ext'
      intro a₂ b₂
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_smul]
      rw [Finsupp.sum_smul_index' (by intro q; simp)]
      simp only [Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr (Eq.refl _) fun q _ => Finset.sum_congr (Eq.refl _) fun p _ => ?_
      simp only [smul_mul_assoc, TensorProduct.tmul_smul]
      rw [smul_comm])

/-- Underlying type of the Koszul-signed tensor product of two `NonPosDGA k`. -/
structure DGATensor (A B : NonPosDGA k) where
  toTensor : A.carrier ⊗[k] B.carrier

namespace DGATensor

variable {A B : NonPosDGA k}

instance : Zero (DGATensor A B) := ⟨⟨0⟩⟩
instance : Add (DGATensor A B) := ⟨fun x y => ⟨x.toTensor + y.toTensor⟩⟩
instance : Neg (DGATensor A B) := ⟨fun x => ⟨-x.toTensor⟩⟩
instance : Sub (DGATensor A B) := ⟨fun x y => ⟨x.toTensor - y.toTensor⟩⟩
instance : One (DGATensor A B) := ⟨⟨(1 : A.carrier) ⊗ₜ[k] (1 : B.carrier)⟩⟩
noncomputable instance : Mul (DGATensor A B) :=
  ⟨fun x y => ⟨koszulMulBilin A B x.toTensor y.toTensor⟩⟩

instance : AddCommGroup (DGATensor A B) where
  add_assoc x y z := by cases x; cases y; cases z; exact congrArg mk (add_assoc _ _ _)
  zero_add x := by cases x; exact congrArg mk (zero_add _)
  add_zero x := by cases x; exact congrArg mk (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by cases x; exact congrArg mk (neg_add_cancel _)
  add_comm x y := by cases x; cases y; exact congrArg mk (add_comm _ _)
  sub_eq_add_neg x y := by cases x; cases y; exact congrArg mk (sub_eq_add_neg _ _)

noncomputable instance : Ring (DGATensor A B) where
  mul_assoc x y z := by
    have toFinsupp_of_proj : ∀ {C : NonPosDGA k} {n : ℕ} {w : C.carrier},
        C.proj n w = w → toFinsupp C w = Finsupp.single n w := by
      intro C n w hw; ext m; change C.proj m w = _; rw [Finsupp.single_apply]
      split_ifs with h
      · subst h; exact hw
      · rw [← hw]; exact C.proj_orth m n w (Ne.symm h)
    have hmul : ∀ {p q : ℕ} {a₁ a₂ : A.carrier} {b₁ b₂ : B.carrier},
        B.proj q b₁ = b₁ → A.proj p a₂ = a₂ →
        koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) (a₂ ⊗ₜ[k] b₂) =
          ((-1 : k) ^ (q * p)) • ((a₁ * a₂) ⊗ₜ[k] (b₁ * b₂)) := by
      intro p q a₁ a₂ b₁ b₂ hb₁ ha₂
      simp only [koszulMulBilin, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        toFinsupp_of_proj hb₁, toFinsupp_of_proj ha₂]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    have hind : ∀ {P : A.carrier ⊗[k] B.carrier → Prop},
        P 0 → (∀ u v, P u → P v → P (u + v)) →
        (∀ p q (a : A.carrier) (b : B.carrier), A.proj p a = a → B.proj q b = b → P (a ⊗ₜ[k] b)) →
        ∀ t, P t := by
      intro P h0 hadd htmul t
      refine TensorProduct.induction_on t h0 ?_ hadd
      intro a b
      obtain ⟨Na, -, hNa⟩ := A.proj_sum a
      obtain ⟨Nb, -, hNb⟩ := B.proj_sum b
      rw [← hNa, ← hNb, TensorProduct.sum_tmul]
      refine Finset.sum_induction _ P hadd h0 fun p _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_induction _ P hadd h0 fun q _ => ?_
      exact htmul p q (A.proj p a) (B.proj q b) (A.proj_idem p a) (B.proj_idem q b)
    cases x with | mk xt =>
    cases y with | mk yt =>
    cases z with | mk zt =>
    apply congrArg mk
    refine hind (P := fun xt => koszulMulBilin A B (koszulMulBilin A B xt yt) zt =
        koszulMulBilin A B xt (koszulMulBilin A B yt zt))
      (by simp) (fun u v hu hv => by simp [hu, hv]) (fun p₁ q₁ a₁ b₁ ha₁ hb₁ => ?_) xt
    refine hind (P := fun yt => koszulMulBilin A B (koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) yt) zt =
        koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) (koszulMulBilin A B yt zt))
      (by simp) (fun u v hu hv => by simp [hu, hv]) (fun p₂ q₂ a₂ b₂ ha₂ hb₂ => ?_) yt
    refine hind (P := fun zt => koszulMulBilin A B (koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) (a₂ ⊗ₜ[k] b₂)) zt =
        koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) (koszulMulBilin A B (a₂ ⊗ₜ[k] b₂) zt))
      (by simp) (fun u v hu hv => by simp [hu, hv]) (fun p₃ q₃ a₃ b₃ ha₃ hb₃ => ?_) zt
    rw [hmul hb₁ ha₂, map_smul, LinearMap.smul_apply,
      hmul (B.mul_graded q₁ q₂ b₁ b₂ hb₁ hb₂) ha₃, hmul hb₂ ha₃, map_smul,
      hmul hb₁ (A.mul_graded p₂ p₃ a₂ a₃ ha₂ ha₃),
      smul_smul, smul_smul, ← pow_add, ← pow_add, mul_assoc, mul_assoc]
    congr 2; ring
  one_mul x := by
    have toFinsupp_of_proj : ∀ {C : NonPosDGA k} {n : ℕ} {w : C.carrier},
        C.proj n w = w → toFinsupp C w = Finsupp.single n w := by
      intro C n w hw; ext m; change C.proj m w = _; rw [Finsupp.single_apply]
      split_ifs with h
      · subst h; exact hw
      · rw [← hw]; exact C.proj_orth m n w (Ne.symm h)
    cases x with | mk xt =>
    apply congrArg mk
    change koszulMulBilin A B ((1 : A.carrier) ⊗ₜ[k] (1 : B.carrier)) xt = xt
    refine TensorProduct.induction_on xt (by simp) ?_ (fun u v hu hv => by simp [hu, hv])
    intro a b
    obtain ⟨Na, -, hNa⟩ := A.proj_sum a
    rw [← hNa, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr (Eq.refl _) fun p _ => ?_
    simp only [koszulMulBilin, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      toFinsupp_of_proj B.one_graded, toFinsupp_of_proj (A.proj_idem p a)]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp
  mul_one x := by
    have toFinsupp_of_proj : ∀ {C : NonPosDGA k} {n : ℕ} {w : C.carrier},
        C.proj n w = w → toFinsupp C w = Finsupp.single n w := by
      intro C n w hw; ext m; change C.proj m w = _; rw [Finsupp.single_apply]
      split_ifs with h
      · subst h; exact hw
      · rw [← hw]; exact C.proj_orth m n w (Ne.symm h)
    cases x with | mk xt =>
    apply congrArg mk
    change koszulMulBilin A B xt ((1 : A.carrier) ⊗ₜ[k] (1 : B.carrier)) = xt
    refine TensorProduct.induction_on xt (by simp) ?_ (fun u v hu hv => by simp [hu, hv])
    intro a b
    obtain ⟨Nb, -, hNb⟩ := B.proj_sum b
    rw [← hNb, TensorProduct.tmul_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr (Eq.refl _) fun q _ => ?_
    simp only [koszulMulBilin, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      toFinsupp_of_proj (B.proj_idem q b), toFinsupp_of_proj A.one_graded]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp
  left_distrib x y z := by
    cases x; cases y; cases z
    exact congrArg mk (map_add (koszulMulBilin A B _) _ _)
  right_distrib x y z := by
    cases x with | mk xt =>
    cases y with | mk yt =>
    cases z with | mk zt =>
    exact congrArg mk (congrArg (fun f => f zt) (map_add (koszulMulBilin A B) xt yt))
  zero_mul x := by
    cases x with | mk xt =>
    apply congrArg mk
    change koszulMulBilin A B 0 xt = 0
    simp
  mul_zero x := by
    cases x with | mk xt =>
    apply congrArg mk
    change koszulMulBilin A B xt 0 = 0
    simp

noncomputable instance : Algebra k (DGATensor A B) where
  smul c x := ⟨c • x.toTensor⟩
  algebraMap :=
    { toFun := fun c => ⟨c • ((1 : A.carrier) ⊗ₜ[k] (1 : B.carrier))⟩
      map_one' := congrArg mk (one_smul _ _)
      map_mul' := fun c d => by
        have h1 : koszulMulBilin A B ((1 : A.carrier) ⊗ₜ[k] (1 : B.carrier))
            ((1 : A.carrier) ⊗ₜ[k] (1 : B.carrier)) = (1 : A.carrier) ⊗ₜ[k] (1 : B.carrier) :=
          congrArg toTensor (one_mul (1 : DGATensor A B))
        apply congrArg mk
        change (c * d) • ((1 : A.carrier) ⊗ₜ[k] (1 : B.carrier)) =
          koszulMulBilin A B (c • ((1 : A.carrier) ⊗ₜ[k] (1 : B.carrier)))
            (d • ((1 : A.carrier) ⊗ₜ[k] (1 : B.carrier)))
        simp only [map_smul, LinearMap.smul_apply, smul_smul, h1, mul_comm]
      map_zero' := congrArg mk (zero_smul _ _)
      map_add' := fun c d => congrArg mk (add_smul c d _) }
  commutes' c x := by
    have h1 : koszulMulBilin A B ((1 : A.carrier) ⊗ₜ[k] (1 : B.carrier)) x.toTensor = x.toTensor :=
      congrArg toTensor (one_mul x)
    have h2 : koszulMulBilin A B x.toTensor ((1 : A.carrier) ⊗ₜ[k] (1 : B.carrier)) = x.toTensor :=
      congrArg toTensor (mul_one x)
    apply congrArg mk
    change koszulMulBilin A B (c • ((1 : A.carrier) ⊗ₜ[k] (1 : B.carrier))) x.toTensor =
      koszulMulBilin A B x.toTensor (c • ((1 : A.carrier) ⊗ₜ[k] (1 : B.carrier)))
    simp [h1, h2]
  smul_def' c x := by
    have h1 : koszulMulBilin A B ((1 : A.carrier) ⊗ₜ[k] (1 : B.carrier)) x.toTensor = x.toTensor :=
      congrArg toTensor (one_mul x)
    apply congrArg mk
    change c • x.toTensor =
      koszulMulBilin A B (c • ((1 : A.carrier) ⊗ₜ[k] (1 : B.carrier))) x.toTensor
    simp [h1]

end DGATensor

/-- Degree `-n` projection on `A ⊗ B`. -/
noncomputable def tensorProj (A B : NonPosDGA k) (n : ℕ) :
    DGATensor A B →ₗ[k] DGATensor A B where
  toFun x := ⟨∑ p ∈ Finset.range (n + 1), TensorProduct.map (A.proj p) (B.proj (n - p)) x.toTensor⟩
  map_add' x y := by
    cases x with | mk xt =>
    cases y with | mk yt =>
    apply congrArg DGATensor.mk
    change (∑ p ∈ Finset.range (n + 1), TensorProduct.map (A.proj p) (B.proj (n - p)) (xt + yt)) =
      (∑ p ∈ Finset.range (n + 1), TensorProduct.map (A.proj p) (B.proj (n - p)) xt) +
      (∑ p ∈ Finset.range (n + 1), TensorProduct.map (A.proj p) (B.proj (n - p)) yt)
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    cases x with | mk xt =>
    apply congrArg DGATensor.mk
    change (∑ p ∈ Finset.range (n + 1), TensorProduct.map (A.proj p) (B.proj (n - p)) (c • xt)) =
      c • (∑ p ∈ Finset.range (n + 1), TensorProduct.map (A.proj p) (B.proj (n - p)) xt)
    simp [Finset.smul_sum]

/-- Koszul-signed differential on `A ⊗ B`. -/
noncomputable def tensorDAux (A B : NonPosDGA k) :
    (A.carrier ⊗[k] B.carrier) →ₗ[k] (A.carrier ⊗[k] B.carrier) :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun a b =>
      (toFinsupp A a).sum fun p ap =>
        A.d ap ⊗ₜ[k] b + ((-1 : k) ^ p) • (ap ⊗ₜ[k] B.d b))
    (fun a a' b => by
      rw [map_add, Finsupp.sum_add_index']
      · intro p; simp
      · intro p u v
        simp only [map_add, TensorProduct.add_tmul, smul_add]
        abel)
    (fun c a b => by
      rw [map_smul, Finsupp.sum_smul_index' (by intro p; simp)]
      simp only [Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr (Eq.refl _) fun p _ => ?_
      simp only [map_smul, TensorProduct.smul_tmul', smul_add]
      congr 1
      rw [smul_comm])
    (fun a b b' => by
      simp only [Finsupp.sum, map_add, TensorProduct.tmul_add, smul_add,
        Finset.sum_add_distrib]
      abel)
    (fun c a b => by
      simp only [Finsupp.sum, map_smul, TensorProduct.tmul_smul, Finset.smul_sum, smul_add]
      refine Finset.sum_congr (Eq.refl _) fun p _ => ?_
      rw [smul_comm])

/-- Differential on `DGATensor A B`. -/
noncomputable def tensorD (A B : NonPosDGA k) : DGATensor A B →ₗ[k] DGATensor A B where
  toFun x := ⟨tensorDAux A B x.toTensor⟩
  map_add' x y := by cases x; cases y; exact congrArg DGATensor.mk (map_add (tensorDAux A B) _ _)
  map_smul' c x := by cases x; exact congrArg DGATensor.mk (map_smul (tensorDAux A B) _ _)

/-- The Koszul-signed tensor product of two non-positively graded DGAs. -/
noncomputable def tensor (A B : NonPosDGA k) : NonPosDGA k :=
  have htoF : ∀ {C : NonPosDGA k} {n : ℕ} {w : C.carrier},
      C.proj n w = w → toFinsupp C w = Finsupp.single n w := by
    intro C n w hw; ext m; change C.proj m w = _; rw [Finsupp.single_apply]
    split_ifs with h
    · subst h; exact hw
    · rw [← hw]; exact C.proj_orth m n w (Ne.symm h)
  have hmul : ∀ {p q : ℕ} {a₁ a₂ : A.carrier} {b₁ b₂ : B.carrier},
      B.proj q b₁ = b₁ → A.proj p a₂ = a₂ →
      koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) (a₂ ⊗ₜ[k] b₂) =
        ((-1 : k) ^ (q * p)) • ((a₁ * a₂) ⊗ₜ[k] (b₁ * b₂)) := by
    intro p q a₁ a₂ b₁ b₂ hb₁ ha₂
    simp only [koszulMulBilin, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      htoF hb₁, htoF ha₂]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  have hproj : ∀ {n p q : ℕ} {a : A.carrier} {b : B.carrier},
      A.proj p a = a → B.proj q b = b →
      (tensorProj A B n ⟨a ⊗ₜ[k] b⟩).toTensor = if p + q = n then a ⊗ₜ[k] b else 0 := by
    intro n p q a b ha hb
    change (∑ r ∈ Finset.range (n + 1), A.proj r a ⊗ₜ[k] B.proj (n - r) b) = _
    split_ifs with h
    · rw [Finset.sum_eq_single p]
      · have hnp : n - p = q := by omega
        rw [ha, hnp, hb]
      · intro r _ hrp
        have h0 : A.proj r a = 0 := by rw [← ha]; exact A.proj_orth r p a hrp
        rw [h0, TensorProduct.zero_tmul]
      · intro hp; exfalso; apply hp; rw [Finset.mem_range]; omega
    · refine Finset.sum_eq_zero fun r hr => ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      by_cases hrp : r = p
      · subst hrp
        have hnq : n - r ≠ q := by omega
        have h0 : B.proj (n - r) b = 0 := by rw [← hb]; exact B.proj_orth (n - r) q b hnq
        rw [h0, TensorProduct.tmul_zero]
      · have h0 : A.proj r a = 0 := by rw [← ha]; exact A.proj_orth r p a hrp
        rw [h0, TensorProduct.zero_tmul]
  have hd : ∀ {p : ℕ} {a : A.carrier} {b : B.carrier},
      A.proj p a = a →
      tensorDAux A B (a ⊗ₜ[k] b) = A.d a ⊗ₜ[k] b + ((-1 : k) ^ p) • (a ⊗ₜ[k] B.d b) := by
    intro p a b ha
    simp only [tensorDAux, TensorProduct.lift.tmul, LinearMap.mk₂_apply, htoF ha]
    rw [Finsupp.sum_single_index (by simp)]
  have hind : ∀ {P : A.carrier ⊗[k] B.carrier → Prop},
      P 0 → (∀ u v, P u → P v → P (u + v)) →
      (∀ p q (a : A.carrier) (b : B.carrier), A.proj p a = a → B.proj q b = b → P (a ⊗ₜ[k] b)) →
      ∀ t, P t := by
    intro P h0 hadd htmul t
    refine TensorProduct.induction_on t h0 ?_ hadd
    intro a b
    obtain ⟨Na, -, hNa⟩ := A.proj_sum a
    obtain ⟨Nb, -, hNb⟩ := B.proj_sum b
    rw [← hNa, ← hNb, TensorProduct.sum_tmul]
    refine Finset.sum_induction _ P hadd h0 fun p _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_induction _ P hadd h0 fun q _ => ?_
    exact htmul p q (A.proj p a) (B.proj q b) (A.proj_idem p a) (B.proj_idem q b)
  have hmod : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : k) ^ a = (-1 : k) ^ b := by
    intro a b h
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]
    simp
  { carrier := DGATensor A B
    proj := tensorProj A B
    proj_idem := fun n x => by
      cases x with | mk xt =>
      apply congrArg DGATensor.mk
      refine hind
        (P := fun t => (tensorProj A B n (tensorProj A B n ⟨t⟩)).toTensor =
          (tensorProj A B n ⟨t⟩).toTensor)
        (by simp [tensorProj])
        (fun u v hu hv => by
          change (tensorProj A B n (tensorProj A B n (⟨u⟩ + ⟨v⟩))).toTensor =
            (tensorProj A B n (⟨u⟩ + ⟨v⟩)).toTensor
          simp only [map_add]
          exact congrArg₂ (· + ·) hu hv)
        (fun p q a b ha hb => ?_) xt
      change (tensorProj A B n ⟨(tensorProj A B n ⟨a ⊗ₜ[k] b⟩).toTensor⟩).toTensor = _
      rw [hproj ha hb]
      split_ifs with h
      · exact (hproj ha hb).trans (if_pos h)
      · simp [tensorProj]
    proj_orth := fun m n x hmn => by
      cases x with | mk xt =>
      apply congrArg DGATensor.mk
      refine hind
        (P := fun t => (tensorProj A B m (tensorProj A B n ⟨t⟩)).toTensor = 0)
        (by simp [tensorProj])
        (fun u v hu hv => by
          change (tensorProj A B m (tensorProj A B n (⟨u⟩ + ⟨v⟩))).toTensor = 0
          simp only [map_add]
          exact (congrArg₂ (· + ·) hu hv).trans (add_zero 0))
        (fun p q a b ha hb => ?_) xt
      change (tensorProj A B m ⟨(tensorProj A B n ⟨a ⊗ₜ[k] b⟩).toTensor⟩).toTensor = 0
      rw [hproj ha hb]
      split_ifs with h
      · rw [hproj ha hb, if_neg (by omega)]
      · simp [tensorProj]
    proj_sum := fun x => by
      have haux : ∀ t : A.carrier ⊗[k] B.carrier,
          ∃ N : ℕ, (∀ n, N ≤ n → (tensorProj A B n ⟨t⟩).toTensor = 0) ∧
            (∑ n ∈ Finset.range N, (tensorProj A B n ⟨t⟩).toTensor) = t := by
        intro t
        refine hind
          (P := fun t => ∃ N : ℕ, (∀ n, N ≤ n → (tensorProj A B n ⟨t⟩).toTensor = 0) ∧
            (∑ n ∈ Finset.range N, (tensorProj A B n ⟨t⟩).toTensor) = t)
          ⟨0, fun _ _ => by simp [tensorProj], by simp⟩
          (fun u v ⟨Nu, hu0, hus⟩ ⟨Nv, hv0, hvs⟩ => ?_)
          (fun p q a b ha hb => ?_) t
        · refine ⟨max Nu Nv, fun n hn => ?_, ?_⟩
          · change (tensorProj A B n (⟨u⟩ + ⟨v⟩)).toTensor = 0
            rw [map_add]
            exact (congrArg₂ (· + ·) (hu0 n (le_trans (le_max_left _ _) hn))
              (hv0 n (le_trans (le_max_right _ _) hn))).trans (add_zero 0)
          · have hu' : ∑ n ∈ Finset.range (max Nu Nv), (tensorProj A B n ⟨u⟩).toTensor = u := by
              nth_rw 2 [← hus]
              refine (Finset.sum_subset (Finset.range_mono (le_max_left _ _)) ?_).symm
              intro n _ hnu
              exact hu0 n (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnu))
            have hv' : ∑ n ∈ Finset.range (max Nu Nv), (tensorProj A B n ⟨v⟩).toTensor = v := by
              nth_rw 2 [← hvs]
              refine (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_).symm
              intro n _ hnv
              exact hv0 n (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnv))
            have hadd' : ∀ n, (tensorProj A B n ⟨u + v⟩).toTensor =
                (tensorProj A B n ⟨u⟩).toTensor + (tensorProj A B n ⟨v⟩).toTensor := by
              intro n; exact congrArg DGATensor.toTensor (map_add (tensorProj A B n) ⟨u⟩ ⟨v⟩)
            simp_rw [hadd', Finset.sum_add_distrib, hu', hv']
        · refine ⟨p + q + 1, fun n hn => ?_, ?_⟩
          · rw [hproj ha hb, if_neg (by omega)]
          · rw [Finset.sum_eq_single (p + q)]
            · rw [hproj ha hb, if_pos (Eq.refl _)]
            · intro n _ hne; rw [hproj ha hb, if_neg (Ne.symm hne)]
            · intro hmem; exfalso; exact hmem (Finset.mem_range.2 (Nat.lt_succ_self _))
      obtain ⟨N, hN0, hNs⟩ := haux x.toTensor
      refine ⟨N, fun n hn => by
        cases h : tensorProj A B n x with | mk t =>
        exact congrArg DGATensor.mk ((congrArg DGATensor.toTensor h).symm.trans (hN0 n hn)), ?_⟩
      cases h : (∑ n ∈ Finset.range N, tensorProj A B n x) with | mk t =>
      cases x with | mk xt =>
      apply congrArg DGATensor.mk
      have hsum : (∑ n ∈ Finset.range N, tensorProj A B n ⟨xt⟩).toTensor =
          ∑ n ∈ Finset.range N, (tensorProj A B n ⟨xt⟩).toTensor := by
        let ev : DGATensor A B →+ A.carrier ⊗[k] B.carrier :=
          { toFun := DGATensor.toTensor, map_zero' := (Eq.refl _), map_add' := fun _ _ => (Eq.refl _) }
        exact map_sum ev _ _
      exact (congrArg DGATensor.toTensor h).symm.trans (hsum.trans hNs)
    one_graded := by
      apply congrArg DGATensor.mk
      exact (hproj A.one_graded B.one_graded).trans (if_pos (Eq.refl _))
    mul_graded := fun m n x y hx hy => by
      have hproj_eq : ∀ {r : ℕ} {z : DGATensor A B},
          tensorProj A B r z = z →
          ∀ {P : A.carrier ⊗[k] B.carrier → Prop},
            P 0 → (∀ u v, P u → P v → P (u + v)) →
            (∀ p q a b, p + q = r → A.proj p a = a → B.proj q b = b → P (a ⊗ₜ[k] b)) →
            P z.toTensor := by
        intro r z hz P h0 hadd htmul
        rw [← congrArg DGATensor.toTensor hz]
        refine hind (P := fun t => P (tensorProj A B r ⟨t⟩).toTensor)
          (by simp [tensorProj]; exact h0)
          (fun u v hu hv => by
            have : (tensorProj A B r ⟨u + v⟩).toTensor =
                (tensorProj A B r ⟨u⟩).toTensor + (tensorProj A B r ⟨v⟩).toTensor :=
              congrArg DGATensor.toTensor (map_add (tensorProj A B r) ⟨u⟩ ⟨v⟩)
            rw [this]; exact hadd _ _ hu hv)
          (fun p q a b ha hb => ?_) z.toTensor
        rw [hproj ha hb]
        split_ifs with h
        · exact htmul p q a b h ha hb
        · exact h0
      apply congrArg DGATensor.mk
      change (tensorProj A B (m + n) ⟨koszulMulBilin A B x.toTensor y.toTensor⟩).toTensor =
        koszulMulBilin A B x.toTensor y.toTensor
      refine hproj_eq hx
        (P := fun t => (tensorProj A B (m + n) ⟨koszulMulBilin A B t y.toTensor⟩).toTensor =
          koszulMulBilin A B t y.toTensor)
        (by simp [tensorProj])
        (fun u v hu hv => by
          have hm1 : koszulMulBilin A B (u + v) y.toTensor =
              koszulMulBilin A B u y.toTensor + koszulMulBilin A B v y.toTensor :=
            congrArg (fun f => f y.toTensor) (map_add (koszulMulBilin A B) u v)
          rw [hm1]
          have hp1 : (tensorProj A B (m + n) ⟨koszulMulBilin A B u y.toTensor +
              koszulMulBilin A B v y.toTensor⟩).toTensor =
              (tensorProj A B (m + n) ⟨koszulMulBilin A B u y.toTensor⟩).toTensor +
              (tensorProj A B (m + n) ⟨koszulMulBilin A B v y.toTensor⟩).toTensor :=
            congrArg DGATensor.toTensor (map_add (tensorProj A B (m + n)) _ _)
          rw [hp1, hu, hv])
        (fun p₁ q₁ a₁ b₁ hpq₁ ha₁ hb₁ => ?_)
      refine hproj_eq hy
        (P := fun s => (tensorProj A B (m + n) ⟨koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) s⟩).toTensor =
          koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) s)
        (by simp [tensorProj])
        (fun u v hu hv => by
          rw [map_add]
          have hp1 : (tensorProj A B (m + n) ⟨koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) u +
              koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) v⟩).toTensor =
              (tensorProj A B (m + n) ⟨koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) u⟩).toTensor +
              (tensorProj A B (m + n) ⟨koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) v⟩).toTensor :=
            congrArg DGATensor.toTensor (map_add (tensorProj A B (m + n)) _ _)
          rw [hp1, hu, hv])
        (fun p₂ q₂ a₂ b₂ hpq₂ ha₂ hb₂ => ?_)
      rw [hmul hb₁ ha₂]
      have hsm : (tensorProj A B (m + n)
          ⟨((-1 : k) ^ (q₁ * p₂)) • ((a₁ * a₂) ⊗ₜ[k] (b₁ * b₂))⟩).toTensor =
          ((-1 : k) ^ (q₁ * p₂)) •
            (tensorProj A B (m + n) ⟨(a₁ * a₂) ⊗ₜ[k] (b₁ * b₂)⟩).toTensor :=
        congrArg DGATensor.toTensor (map_smul (tensorProj A B (m + n)) _ _)
      rw [hsm, hproj (A.mul_graded p₁ p₂ a₁ a₂ ha₁ ha₂)
        (B.mul_graded q₁ q₂ b₁ b₂ hb₁ hb₂), if_pos (by omega)]
    d := tensorD A B
    d_zero := fun x hx => by
      apply congrArg DGATensor.mk
      rw [← congrArg DGATensor.toTensor hx]
      refine hind (P := fun t => tensorDAux A B (tensorProj A B 0 ⟨t⟩).toTensor = 0)
        (by simp [tensorProj])
        (fun u v hu hv => by
          have hp : (tensorProj A B 0 ⟨u + v⟩).toTensor =
              (tensorProj A B 0 ⟨u⟩).toTensor + (tensorProj A B 0 ⟨v⟩).toTensor :=
            congrArg DGATensor.toTensor (map_add (tensorProj A B 0) ⟨u⟩ ⟨v⟩)
          rw [hp, map_add, hu, hv, add_zero])
        (fun p q a b ha hb => ?_) x.toTensor
      rw [hproj ha hb]
      split_ifs with h
      · have hp0 : p = 0 := by omega
        have hq0 : q = 0 := by omega
        subst hp0; subst hq0
        rw [hd ha, A.d_zero a ha, B.d_zero b hb]
        simp
      · simp
    d_graded := fun n x hx => by
      apply congrArg DGATensor.mk
      change (tensorProj A B n ⟨tensorDAux A B x.toTensor⟩).toTensor = tensorDAux A B x.toTensor
      rw [← congrArg DGATensor.toTensor hx]
      refine hind
        (P := fun t =>
          (tensorProj A B n ⟨tensorDAux A B (tensorProj A B (n + 1) ⟨t⟩).toTensor⟩).toTensor =
          tensorDAux A B (tensorProj A B (n + 1) ⟨t⟩).toTensor)
        (by simp [tensorProj])
        (fun u v hu hv => by
          have hp : (tensorProj A B (n + 1) ⟨u + v⟩).toTensor =
              (tensorProj A B (n + 1) ⟨u⟩).toTensor + (tensorProj A B (n + 1) ⟨v⟩).toTensor :=
            congrArg DGATensor.toTensor (map_add (tensorProj A B (n + 1)) ⟨u⟩ ⟨v⟩)
          rw [hp, map_add]
          have hp2 : (tensorProj A B n ⟨tensorDAux A B (tensorProj A B (n + 1) ⟨u⟩).toTensor +
              tensorDAux A B (tensorProj A B (n + 1) ⟨v⟩).toTensor⟩).toTensor =
              (tensorProj A B n ⟨tensorDAux A B (tensorProj A B (n + 1) ⟨u⟩).toTensor⟩).toTensor +
              (tensorProj A B n ⟨tensorDAux A B (tensorProj A B (n + 1) ⟨v⟩).toTensor⟩).toTensor :=
            congrArg DGATensor.toTensor (map_add (tensorProj A B n) _ _)
          rw [hp2, hu, hv])
        (fun p q a b ha hb => ?_) x.toTensor
      rw [hproj ha hb]
      split_ifs with h
      · rw [hd ha]
        have hp_add : (tensorProj A B n
            ⟨A.d a ⊗ₜ[k] b + ((-1 : k) ^ p) • (a ⊗ₜ[k] B.d b)⟩).toTensor =
            (tensorProj A B n ⟨A.d a ⊗ₜ[k] b⟩).toTensor +
            ((-1 : k) ^ p) • (tensorProj A B n ⟨a ⊗ₜ[k] B.d b⟩).toTensor := by
          have h1 := congrArg DGATensor.toTensor (map_add (tensorProj A B n) ⟨A.d a ⊗ₜ[k] b⟩
            ⟨((-1 : k) ^ p) • (a ⊗ₜ[k] B.d b)⟩)
          have h2 := congrArg DGATensor.toTensor (map_smul (tensorProj A B n) ((-1 : k) ^ p)
            ⟨a ⊗ₜ[k] B.d b⟩)
          exact h1.trans (congrArg (_ + ·) h2)
        rw [hp_add]
        congr 1
        · cases p with
          | zero => simp [A.d_zero a ha, tensorProj]
          | succ p' =>
            rw [hproj (A.d_graded p' a ha) hb, if_pos (by omega)]
        · congr 1
          cases q with
          | zero => simp [B.d_zero b hb, tensorProj]
          | succ q' =>
            rw [hproj ha (B.d_graded q' b hb), if_pos (by omega)]
      · simp [tensorProj]
    d_comp_d := fun x => by
      apply congrArg DGATensor.mk
      change tensorDAux A B (tensorDAux A B x.toTensor) = 0
      refine hind
        (P := fun t => tensorDAux A B (tensorDAux A B t) = 0)
        (by simp) (fun u v hu hv => by simp [hu, hv])
        (fun p q a b ha _ => ?_) x.toTensor
      rw [hd ha, map_add, map_smul, hd ha, B.d_comp_d]
      cases p with
      | zero =>
        rw [A.d_zero a ha]
        simp
      | succ p' =>
        rw [hd (A.d_graded p' a ha), A.d_comp_d]
        simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, zero_add, add_zero]
        rw [← add_smul, pow_succ]
        ring_nf
        simp
    d_mul := fun n x y hx => by
      apply congrArg DGATensor.mk
      change tensorDAux A B (koszulMulBilin A B x.toTensor y.toTensor) =
        koszulMulBilin A B (tensorDAux A B x.toTensor) y.toTensor +
          ((-1 : k) ^ n) • koszulMulBilin A B x.toTensor (tensorDAux A B y.toTensor)
      rw [← congrArg DGATensor.toTensor hx]
      refine hind
        (P := fun t =>
          tensorDAux A B (koszulMulBilin A B (tensorProj A B n ⟨t⟩).toTensor y.toTensor) =
            koszulMulBilin A B (tensorDAux A B (tensorProj A B n ⟨t⟩).toTensor) y.toTensor +
              ((-1 : k) ^ n) •
                koszulMulBilin A B (tensorProj A B n ⟨t⟩).toTensor (tensorDAux A B y.toTensor))
        (by simp [tensorProj])
        (fun u v hu hv => by
          have hp : (tensorProj A B n ⟨u + v⟩).toTensor =
              (tensorProj A B n ⟨u⟩).toTensor + (tensorProj A B n ⟨v⟩).toTensor :=
            congrArg DGATensor.toTensor (map_add (tensorProj A B n) ⟨u⟩ ⟨v⟩)
          simp only [hp, map_add, LinearMap.add_apply, smul_add, hu, hv]
          abel)
        (fun p₁ q₁ a₁ b₁ ha₁ hb₁ => ?_) x.toTensor
      rw [hproj ha₁ hb₁]
      split_ifs with hpq₁
      · refine hind
          (P := fun s =>
            tensorDAux A B (koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) s) =
              koszulMulBilin A B (tensorDAux A B (a₁ ⊗ₜ[k] b₁)) s +
                ((-1 : k) ^ n) • koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) (tensorDAux A B s))
          (by simp)
          (fun u v hu hv => by
            simp only [map_add, smul_add, hu, hv]
            abel)
          (fun p₂ q₂ a₂ b₂ ha₂ hb₂ => ?_) y.toTensor
        rw [hmul hb₁ ha₂, map_smul,
          hd (A.mul_graded p₁ p₂ a₁ a₂ ha₁ ha₂),
          A.d_mul p₁ a₁ a₂ ha₁, B.d_mul q₁ b₁ b₂ hb₁,
          hd ha₁, hd ha₂]
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_add]
        rw [hmul hb₁ ha₂, hmul hb₁ ha₂]
        have hT3 : koszulMulBilin A B (a₁ ⊗ₜ[k] B.d b₁) (a₂ ⊗ₜ[k] b₂) =
            ((-1 : k) ^ (q₁ * p₂ + p₂)) • ((a₁ * a₂) ⊗ₜ[k] (B.d b₁ * b₂)) := by
          cases q₁ with
          | zero => simp [B.d_zero b₁ hb₁]
          | succ q₁' =>
            rw [hmul (B.d_graded q₁' b₁ hb₁) ha₂]
            congr 1
            exact hmod _ _ (by
              have : (q₁' + 1) * p₂ + p₂ = q₁' * p₂ + 2 * p₂ := by ring
              rw [this]; omega)
        have hT2 : koszulMulBilin A B (a₁ ⊗ₜ[k] b₁) (A.d a₂ ⊗ₜ[k] b₂) =
            ((-1 : k) ^ (q₁ * p₂ + q₁)) • ((a₁ * A.d a₂) ⊗ₜ[k] (b₁ * b₂)) := by
          cases p₂ with
          | zero => simp [A.d_zero a₂ ha₂]
          | succ p₂' =>
            rw [hmul hb₁ (A.d_graded p₂' a₂ ha₂)]
            congr 1
            exact hmod _ _ (by
              have : q₁ * (p₂' + 1) + q₁ = q₁ * p₂' + 2 * q₁ := by ring
              rw [this]; omega)
        rw [hT3, hT2]
        simp only [smul_smul, ← pow_add]
        have s2 : (-1 : k) ^ (q₁ * p₂ + p₁) = (-1 : k) ^ (n + (q₁ * p₂ + q₁)) :=
          hmod _ _ (by
            have : n + (q₁ * p₂ + q₁) = (q₁ * p₂ + p₁) + 2 * q₁ := by omega
            rw [this]; omega)
        have s3 : (-1 : k) ^ (q₁ * p₂ + (p₁ + p₂)) = (-1 : k) ^ (p₁ + (q₁ * p₂ + p₂)) := by
          congr 1; ring
        have s4 : (-1 : k) ^ (q₁ * p₂ + (p₁ + p₂ + q₁)) = (-1 : k) ^ (n + (p₂ + q₁ * p₂)) := by
          congr 1; omega
        rw [s2, s3, s4]
        abel
      · simp }

/-- Functoriality of the tensor product on morphisms. -/
noncomputable def tensorHom {A B C D : NonPosDGA k} (f : DGAHom A B) (g : DGAHom C D) :
    DGAHom (tensor A C) (tensor B D) :=
  have htoF : ∀ {E : NonPosDGA k} {n : ℕ} {w : E.carrier},
      E.proj n w = w → toFinsupp E w = Finsupp.single n w := by
    intro E n w hw; ext m; change E.proj m w = _; rw [Finsupp.single_apply]
    split_ifs with h
    · subst h; exact hw
    · rw [← hw]; exact E.proj_orth m n w (Ne.symm h)
  have hmul : ∀ {E F : NonPosDGA k} {p q : ℕ} {a₁ a₂ : E.carrier} {b₁ b₂ : F.carrier},
      F.proj q b₁ = b₁ → E.proj p a₂ = a₂ →
      koszulMulBilin E F (a₁ ⊗ₜ[k] b₁) (a₂ ⊗ₜ[k] b₂) =
        ((-1 : k) ^ (q * p)) • ((a₁ * a₂) ⊗ₜ[k] (b₁ * b₂)) := by
    intro E F p q a₁ a₂ b₁ b₂ hb₁ ha₂
    simp only [koszulMulBilin, TensorProduct.lift.tmul, LinearMap.mk₂_apply, htoF hb₁, htoF ha₂]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  have hproj : ∀ {E F : NonPosDGA k} {n p q : ℕ} {a : E.carrier} {b : F.carrier},
      E.proj p a = a → F.proj q b = b →
      (tensorProj E F n ⟨a ⊗ₜ[k] b⟩).toTensor = if p + q = n then a ⊗ₜ[k] b else 0 := by
    intro E F n p q a b ha hb
    change (∑ r ∈ Finset.range (n + 1), E.proj r a ⊗ₜ[k] F.proj (n - r) b) = _
    split_ifs with h
    · rw [Finset.sum_eq_single p]
      · have hnp : n - p = q := by omega
        rw [ha, hnp, hb]
      · intro r _ hrp
        have h0 : E.proj r a = 0 := by rw [← ha]; exact E.proj_orth r p a hrp
        rw [h0, TensorProduct.zero_tmul]
      · intro hp; exfalso; apply hp; rw [Finset.mem_range]; omega
    · refine Finset.sum_eq_zero fun r hr => ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      by_cases hrp : r = p
      · subst hrp
        have hnq : n - r ≠ q := by omega
        have h0 : F.proj (n - r) b = 0 := by rw [← hb]; exact F.proj_orth (n - r) q b hnq
        rw [h0, TensorProduct.tmul_zero]
      · have h0 : E.proj r a = 0 := by rw [← ha]; exact E.proj_orth r p a hrp
        rw [h0, TensorProduct.zero_tmul]
  have hd : ∀ {E F : NonPosDGA k} {p : ℕ} {a : E.carrier} {b : F.carrier},
      E.proj p a = a →
      tensorDAux E F (a ⊗ₜ[k] b) = E.d a ⊗ₜ[k] b + ((-1 : k) ^ p) • (a ⊗ₜ[k] F.d b) := by
    intro E F p a b ha
    simp only [tensorDAux, TensorProduct.lift.tmul, LinearMap.mk₂_apply, htoF ha]
    rw [Finsupp.sum_single_index (by simp)]
  have hind : ∀ {P : A.carrier ⊗[k] C.carrier → Prop},
      P 0 → (∀ u v, P u → P v → P (u + v)) →
      (∀ p q (a : A.carrier) (c : C.carrier), A.proj p a = a → C.proj q c = c → P (a ⊗ₜ[k] c)) →
      ∀ t, P t := by
    intro P h0 hadd htmul t
    refine TensorProduct.induction_on t h0 ?_ hadd
    intro a c
    obtain ⟨Na, -, hNa⟩ := A.proj_sum a
    obtain ⟨Nc, -, hNc⟩ := C.proj_sum c
    rw [← hNa, ← hNc, TensorProduct.sum_tmul]
    refine Finset.sum_induction _ P hadd h0 fun p _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_induction _ P hadd h0 fun q _ => ?_
    exact htmul p q (A.proj p a) (C.proj q c) (A.proj_idem p a) (C.proj_idem q c)
  { toAlgHom :=
      { toFun := fun x =>
          ⟨TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap x.toTensor⟩
        map_one' := by
          apply congrArg DGATensor.mk
          change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap
              ((1 : A.carrier) ⊗ₜ[k] (1 : C.carrier)) = (1 : B.carrier) ⊗ₜ[k] (1 : D.carrier)
          rw [TensorProduct.map_tmul]
          simp
        map_mul' := fun x y => by
          apply congrArg DGATensor.mk
          change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap
              (koszulMulBilin A C x.toTensor y.toTensor) =
            koszulMulBilin B D
              (TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap x.toTensor)
              (TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap y.toTensor)
          refine hind
            (P := fun tx =>
              TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap
                  (koszulMulBilin A C tx y.toTensor) =
                koszulMulBilin B D
                  (TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap tx)
                  (TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap y.toTensor))
            (by simp)
            (fun u v hu hv => by
              simp only [map_add, LinearMap.add_apply]
              exact congrArg₂ (· + ·) hu hv)
            (fun p₁ q₁ a₁ c₁ _ hc₁ => ?_) x.toTensor
          refine hind
            (P := fun ty =>
              TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap
                  (koszulMulBilin A C (a₁ ⊗ₜ[k] c₁) ty) =
                koszulMulBilin B D
                  (TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap (a₁ ⊗ₜ[k] c₁))
                  (TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap ty))
            (by simp)
            (fun u v hu hv => by
              simp only [map_add]
              exact congrArg₂ (· + ·) hu hv)
            (fun p₂ q₂ a₂ c₂ ha₂ _ => ?_) y.toTensor
          rw [hmul hc₁ ha₂, map_smul, TensorProduct.map_tmul,
            TensorProduct.map_tmul, TensorProduct.map_tmul]
          simp only [AlgHom.toLinearMap_apply]
          have hfc₁ : D.proj q₁ (g.toAlgHom c₁) = g.toAlgHom c₁ := by rw [← g.map_proj, hc₁]
          have hfa₂ : B.proj p₂ (f.toAlgHom a₂) = f.toAlgHom a₂ := by rw [← f.map_proj, ha₂]
          rw [hmul hfc₁ hfa₂]
          simp
        map_zero' := by
          apply congrArg DGATensor.mk
          change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap 0 = 0
          exact map_zero _
        map_add' := fun x y => by
          apply congrArg DGATensor.mk
          change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap
              (x.toTensor + y.toTensor) =
            TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap x.toTensor +
            TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap y.toTensor
          exact map_add _ _ _
        commutes' := fun c => by
          apply congrArg DGATensor.mk
          change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap
              (c • ((1 : A.carrier) ⊗ₜ[k] (1 : C.carrier))) =
            c • ((1 : B.carrier) ⊗ₜ[k] (1 : D.carrier))
          rw [map_smul, TensorProduct.map_tmul]
          simp }
    map_proj := fun n x => by
      apply congrArg DGATensor.mk
      refine hind
        (P := fun t =>
          TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap
              (tensorProj A C n ⟨t⟩).toTensor =
            (tensorProj B D n ⟨TensorProduct.map f.toAlgHom.toLinearMap
              g.toAlgHom.toLinearMap t⟩).toTensor)
        (by simp [tensorProj])
        (fun u v hu hv => by
          rw [map_add]
          have h1 := congrArg DGATensor.toTensor (map_add (tensorProj A C n) ⟨u⟩ ⟨v⟩)
          have h2 := congrArg DGATensor.toTensor (map_add (tensorProj B D n)
            ⟨TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap u⟩
            ⟨TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap v⟩)
          change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap
              (tensorProj A C n (⟨u⟩ + ⟨v⟩)).toTensor =
            (tensorProj B D n (⟨TensorProduct.map f.toAlgHom.toLinearMap
              g.toAlgHom.toLinearMap u⟩ + ⟨TensorProduct.map f.toAlgHom.toLinearMap
              g.toAlgHom.toLinearMap v⟩)).toTensor
          rw [h1, h2]
          change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap
              ((tensorProj A C n ⟨u⟩).toTensor + (tensorProj A C n ⟨v⟩).toTensor) = _
          rw [map_add, hu, hv]
          exact Eq.refl _)
        (fun p q a c ha hc => ?_) x.toTensor
      change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap
          (tensorProj A C n ⟨a ⊗ₜ[k] c⟩).toTensor =
        (tensorProj B D n ⟨f a ⊗ₜ[k] g c⟩).toTensor
      have hfa : B.proj p (f a) = f a := by rw [← f.map_proj, ha]
      have hgc : D.proj q (g c) = g c := by rw [← g.map_proj, hc]
      rw [hproj ha hc, hproj hfa hgc]
      split_ifs <;> simp
    map_d := fun x => by
      apply congrArg DGATensor.mk
      change TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap
          (tensorDAux A C x.toTensor) =
        tensorDAux B D (TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap x.toTensor)
      refine hind
        (P := fun t =>
          TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap (tensorDAux A C t) =
            tensorDAux B D (TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap t))
        (by simp) (fun u v hu hv => by simp [hu, hv])
        (fun p q a c ha _ => ?_) x.toTensor
      have hfa : B.proj p (f.toAlgHom a) = f.toAlgHom a := by rw [← f.map_proj, ha]
      rw [hd ha, map_add, map_smul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, TensorProduct.map_tmul]
      simp only [AlgHom.toLinearMap_apply]
      rw [hd hfa]
      simp [f.map_d, g.map_d] }

end TensorConstruction

/-- Universal property of a pushout square in `NonPosDGA k`. -/
def IsPushout {k : Type} [Field k] {A B C P : NonPosDGA k}
    (i₁ : DGAHom A B) (i₂ : DGAHom A C) (j₁ : DGAHom B P) (j₂ : DGAHom C P) : Prop :=
  j₁.comp i₁ = j₂.comp i₂ ∧
  ∀ (Z : NonPosDGA k) (u₁ : DGAHom B Z) (u₂ : DGAHom C Z),
    u₁.comp i₁ = u₂.comp i₂ →
    ∃! h : DGAHom P Z, h.comp j₁ = u₁ ∧ h.comp j₂ = u₂

/-- Compatibility of the projective model structure and tensor product on `DGA^-` over a field `k`
(Hovey, Model Categories, Definition 4.2.6): the pushout-product axiom and the unit axiom. -/
def IsMonoidalModelCategory (k : Type) [Field k] : Prop :=
  (∀ {U V W X : NonPosDGA k} (f : DGAHom U V) (g : DGAHom W X),
    IsCofibration f → IsCofibration g →
    ∃ (P : NonPosDGA k) (j₁ : DGAHom (tensor V W) P) (j₂ : DGAHom (tensor U X) P)
      (q : DGAHom P (tensor V X)),
      IsPushout (tensorHom f (DGAHom.id W)) (tensorHom (DGAHom.id U) g) j₁ j₂ ∧
      q.comp j₁ = tensorHom (DGAHom.id V) g ∧
      q.comp j₂ = tensorHom f (DGAHom.id X) ∧
      IsCofibration q ∧
      ((IsQuasiIso f ∨ IsQuasiIso g) → IsQuasiIso q)) ∧
  (∀ {Q X : NonPosDGA k} (q : DGAHom Q (unitDGA k)),
    IsCofibration (initHom Q) → IsAcyclicFibration q → IsCofibration (initHom X) →
    IsQuasiIso (tensorHom q (DGAHom.id X)) ∧ IsQuasiIso (tensorHom (DGAHom.id X) q))

/-- MathOverflow 311436: Is `DGA^-` a monoidal model category with the projective model structure
and tensor product? -/
theorem main : ∀ (k : Type) [Field k], IsMonoidalModelCategory k := by
  sorry

end OMA.S_mo_311436
