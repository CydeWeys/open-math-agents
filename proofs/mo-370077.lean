import OMAStatements.S_mo_370077

open CategoryTheory OMA.S_mo_370077

namespace OMA.P_mo_370077

section Constructions

variable {k : Type} [CommRing k]

/-- Wrapper type carrying the rank-1 Lie algebra structure induced by a derivation `D`. -/
structure RankOneLie (A : Type) [CommRing A] [Algebra k A] (D : Derivation k A A) where
  val : A

namespace RankOneLie

variable {A : Type} [CommRing A] [Algebra k A] {D : Derivation k A A}

lemma ext {x y : RankOneLie (k := k) A D} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance : Zero (RankOneLie (k := k) A D) := ⟨⟨0⟩⟩
instance : Add (RankOneLie (k := k) A D) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (RankOneLie (k := k) A D) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (RankOneLie (k := k) A D) := ⟨fun x y => ⟨x.val - y.val⟩⟩

instance : AddCommGroup (RankOneLie (k := k) A D) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

instance : SMul A (RankOneLie (k := k) A D) := ⟨fun a x => ⟨a * x.val⟩⟩
instance : SMul k (RankOneLie (k := k) A D) := ⟨fun c x => ⟨c • x.val⟩⟩

instance : Module A (RankOneLie (k := k) A D) where
  one_smul _ := ext (one_mul _)
  mul_smul _ _ _ := ext (mul_assoc _ _ _)
  smul_zero _ := ext (mul_zero _)
  smul_add _ _ _ := ext (mul_add _ _ _)
  add_smul _ _ _ := ext (add_mul _ _ _)
  zero_smul _ := ext (zero_mul _)

instance : Module k (RankOneLie (k := k) A D) where
  one_smul _ := ext (one_smul k _)
  mul_smul c₁ c₂ _ := ext (mul_smul c₁ c₂ _)
  smul_zero c := ext (smul_zero c)
  smul_add c _ _ := ext (smul_add c _ _)
  add_smul c₁ c₂ _ := ext (add_smul c₁ c₂ _)
  zero_smul _ := ext (zero_smul k _)

instance : IsScalarTower k A (RankOneLie (k := k) A D) where
  smul_assoc c a x := ext (smul_mul_assoc c a x.val)

instance : Bracket (RankOneLie (k := k) A D) (RankOneLie (k := k) A D) :=
  ⟨fun x y => ⟨x.val * D y.val - y.val * D x.val⟩⟩

instance : LieRing (RankOneLie (k := k) A D) where
  add_lie x y z := by
    apply ext
    change (x.val + y.val) * D z.val - z.val * D (x.val + y.val) =
      (x.val * D z.val - z.val * D x.val) + (y.val * D z.val - z.val * D y.val)
    rw [map_add]
    ring
  lie_add x y z := by
    apply ext
    change x.val * D (y.val + z.val) - (y.val + z.val) * D x.val =
      (x.val * D y.val - y.val * D x.val) + (x.val * D z.val - z.val * D x.val)
    rw [map_add]
    ring
  lie_self x := by
    apply ext
    change x.val * D x.val - x.val * D x.val = 0
    ring
  leibniz_lie x y z := by
    apply ext
    change x.val * D (y.val * D z.val - z.val * D y.val) -
        (y.val * D z.val - z.val * D y.val) * D x.val =
      ((x.val * D y.val - y.val * D x.val) * D z.val -
        z.val * D (x.val * D y.val - y.val * D x.val)) +
      (y.val * D (x.val * D z.val - z.val * D x.val) -
        (x.val * D z.val - z.val * D x.val) * D y.val)
    simp only [map_sub, Derivation.leibniz, smul_eq_mul]
    ring

instance : LieAlgebra k (RankOneLie (k := k) A D) where
  lie_smul c x y := by
    apply ext
    change x.val * D (c • y.val) - (c • y.val) * D x.val =
      c • (x.val * D y.val - y.val * D x.val)
    rw [D.map_smul]
    simp only [Algebra.smul_def]
    ring

end RankOneLie

/-- The rank-1 Lie pseudoalgebra `(A, A · D)` associated to any `k`-derivation `D` of `A`. -/
def rankOne (A : Type) [CommRing A] [Algebra k A] (D : Derivation k A A) :
    LiePseudoalgebra k where
  alg := CommAlgCat.of k A
  lie := RankOneLie (k := k) A D
  anchor :=
    { toFun := fun x => x.val • D
      map_add' := fun x y => add_smul x.val y.val D
      map_smul' := fun c x => smul_assoc c x.val D
      map_lie' := by
        intro x y
        ext a
        change (x.val * D y.val - y.val * D x.val) * D a =
          x.val * D (y.val * D a) - y.val * D (x.val * D a)
        simp only [Derivation.leibniz, smul_eq_mul]
        ring }
  anchor_smul a x := mul_smul a x.val D
  leibniz x y a := by
    apply RankOneLie.ext
    change x.val * D (a * y.val) - (a * y.val) * D x.val =
      a * (x.val * D y.val - y.val * D x.val) + (x.val * D a) * y.val
    simp only [Derivation.leibniz, smul_eq_mul]
    ring

/-- The trivial one-element Lie algebra used for the zero Lie pseudoalgebra `(k, 0)`. -/
structure ZeroLie where
  mk ::

namespace ZeroLie

instance : Subsingleton ZeroLie := ⟨fun ⟨⟩ ⟨⟩ => rfl⟩
instance : Zero ZeroLie := ⟨⟨⟩⟩
instance : Add ZeroLie := ⟨fun _ _ => ⟨⟩⟩
instance : Neg ZeroLie := ⟨fun _ => ⟨⟩⟩
instance : Sub ZeroLie := ⟨fun _ _ => ⟨⟩⟩
instance : AddCommGroup ZeroLie where
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := rfl
  add_comm _ _ := rfl
  sub_eq_add_neg _ _ := rfl
instance : SMul k ZeroLie := ⟨fun _ _ => ⟨⟩⟩
instance : Module k ZeroLie where
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl
instance : IsScalarTower k k ZeroLie where
  smul_assoc _ _ _ := rfl
instance : Bracket ZeroLie ZeroLie := ⟨fun _ _ => ⟨⟩⟩
instance : LieRing ZeroLie where
  add_lie _ _ _ := rfl
  lie_add _ _ _ := rfl
  lie_self _ := rfl
  leibniz_lie _ _ _ := rfl
instance : LieAlgebra k ZeroLie where
  lie_smul _ _ _ := rfl

end ZeroLie

/-- Polynomial differentiation as a `k`-derivation of `Polynomial k`. -/
noncomputable def polyDeriv (k : Type) [CommRing k] :
    Derivation k (Polynomial k) (Polynomial k) where
  toLinearMap := Polynomial.derivative
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' p q := by
    simp only [Polynomial.derivative_mul, smul_eq_mul]
    ring

/-- The zero Lie pseudoalgebra `(k, 0)` over the base ring `k`. -/
def zeroPseudo (k : Type) [CommRing k] : LiePseudoalgebra k where
  alg := CommAlgCat.of k k
  lie := ZeroLie
  anchor := 0
  anchor_smul _ _ := by simp
  leibniz _ _ _ := rfl

/-- The abelian rank-1 Lie pseudoalgebra `(k, k)` with zero anchor over `k`. -/
def basePseudo (k : Type) [CommRing k] : LiePseudoalgebra k :=
  rankOne k (0 : Derivation k k k)

/-- Every `k`-derivation on the base algebra `CommAlgCat.of k k` is identically zero. -/
lemma deriv_eq_zero_of_eq_base {A : CommAlgCat.{0} k} (hA : A = CommAlgCat.of k k)
    (D : Derivation k A A) (a : A) : D a = 0 := by
  subst hA
  have ha : a = algebraMap k k a := rfl
  rw [ha, Derivation.map_algebraMap]

/-- The forgetful functor `LiePseudoalgebra k ⥤ CommAlgCat k` is not an opfibration whenever
`k` is nontrivial: `(k[X], k[X] · d/dX)` admits no morphism at all to any object over `k`. -/
theorem not_opfibered (k : Type) [CommRing k] [Nontrivial k] :
    ¬ (LiePseudoalgebra.forget k).op.IsFibered := by
  intro h
  let X : LiePseudoalgebra k := rankOne (Polynomial k) (polyDeriv k)
  let B : CommAlgCat.{0} k := CommAlgCat.of k k
  let φ : CommAlgCat.of k (Polynomial k) ⟶ B :=
    CommAlgCat.ofHom (Polynomial.aeval (R := k) (0 : k))
  obtain ⟨b, ψ, hψ⟩ :=
    h.toIsPreFibered.exists_isCartesian' (a := Opposite.op X) (R := Opposite.op B) φ.op
  have : (LiePseudoalgebra.forget k).op.IsCartesian φ.op ψ := hψ
  have hb_op : (LiePseudoalgebra.forget k).op.obj b = Opposite.op B :=
    IsHomLift.domain_eq (LiePseudoalgebra.forget k).op φ.op ψ
  have hb : b.unop.alg = B := congrArg Opposite.unop hb_op
  let f : X ⟶ b.unop := ψ.unop
  have hcompat := f.anchor_compat ⟨1⟩ Polynomial.X
  have hLHS : X.anchor ⟨1⟩ Polynomial.X = 1 := by
    change (1 : Polynomial k) * (polyDeriv k) Polynomial.X = 1
    simp [polyDeriv]
  rw [hLHS, map_one] at hcompat
  have hRHS : b.unop.anchor (f.lieHom ⟨1⟩) (f.algHom.hom Polynomial.X) = 0 :=
    deriv_eq_zero_of_eq_base hb _ _
  rw [hRHS] at hcompat
  have h10 : (1 : k) = 0 := by
    have := congrArg (eqToHom hb).hom hcompat
    simpa only [map_one, map_zero] using this
  exact one_ne_zero h10

/-- Extensionality for morphisms of Lie pseudoalgebras. -/
lemma hom_ext {X Y : LiePseudoalgebra k} {f g : LiePseudoalgebra.Hom X Y}
    (h₁ : f.algHom = g.algHom) (h₂ : f.lieHom = g.lieHom) : f = g := by
  cases f; cases g; cases h₁; cases h₂; rfl

/-- If a morphism `χ : M ⟶ X` lifts an `eqToHom` (in particular an identity) in `CommAlgCat k`,
then its underlying algebra map is injective on zero. -/
lemma eq_zero_of_isHomLift_eq_id {M X : LiePseudoalgebra k} {R S : CommAlgCat.{0} k}
    (f : R ⟶ S) (χ : M ⟶ X) [h : (LiePseudoalgebra.forget k).IsHomLift f χ]
    (hRS : R = S) (hf : f = eqToHom hRS)
    (a : M.alg) (ha : χ.algHom.hom a = 0) : a = 0 := by
  cases h
  have h1 : (eqToHom hRS).hom a = 0 := by
    rw [← hf]
    exact ha
  have h3 : eqToHom hRS ≫ eqToHom hRS.symm = 𝟙 M.alg := eqToHom_trans _ _
  have h4 := congrArg (fun m : M.alg ⟶ M.alg => m.hom a) h3
  change (eqToHom hRS.symm).hom ((eqToHom hRS).hom a) = a at h4
  rw [h1, map_zero] at h4
  exact h4.symm

/-- The forgetful functor `LiePseudoalgebra k ⥤ CommAlgCat k` is not a fibration whenever
`k` is nontrivial: any Cartesian lift `(k[X], g₀) → (k, 0)` of `ev_0 : k[X] → k` must have
`g₀ = 0`, contradicting the existence of a lift for `(k[X], k[X] · X d/dX) → (k, 0)`. -/
theorem not_fibered (k : Type) [CommRing k] [Nontrivial k] :
    ¬ (LiePseudoalgebra.forget k).IsFibered := by
  intro h
  let A : CommAlgCat.{0} k := CommAlgCat.of k (Polynomial k)
  let Y : LiePseudoalgebra k := zeroPseudo k
  let φ : A ⟶ CommAlgCat.of k k := CommAlgCat.ofHom (Polynomial.aeval (R := k) (0 : k))
  obtain ⟨X, f, hf⟩ := h.toIsPreFibered.exists_isCartesian' (a := Y) (R := A) φ
  have : (LiePseudoalgebra.forget k).IsCartesian φ f := hf
  have : (LiePseudoalgebra.forget k).IsStronglyCartesian φ f :=
    Functor.IsFibered.isStronglyCartesian_of_isCartesian (LiePseudoalgebra.forget k) φ f
  have hXalg : X.alg = A := IsHomLift.domain_eq (LiePseudoalgebra.forget k) φ f
  -- Step 1: Every element `v : X.lie` must vanish by uniqueness of Cartesian lifts from `(k, k)`.
  let Z : LiePseudoalgebra k := basePseudo k
  let ι : CommAlgCat.of k k ⟶ A := CommAlgCat.ofHom (Algebra.ofId k (Polynomial k))
  have hcomp_base : 𝟙 (CommAlgCat.of k k) = ι ≫ φ := by ext
  let gZ : Z ⟶ Y :=
    { algHom := 𝟙 (CommAlgCat.of k k)
      lieHom := 0
      map_smul_alg := fun _ _ => rfl
      anchor_compat := fun x _ => by
        change x.val * 0 = 0
        simp }
  have : (LiePseudoalgebra.forget k).IsHomLift (𝟙 (CommAlgCat.of k k)) gZ :=
    IsHomLift.map (LiePseudoalgebra.forget k) gZ
  let mkLift (v : X.lie) : Z ⟶ X :=
    { algHom := CommAlgCat.ofHom (Algebra.ofId k X.alg)
      lieHom :=
        { toFun := fun (c : RankOneLie (k := k) k 0) => c.val • v
          map_add' := fun c₁ c₂ => add_smul c₁.val c₂.val v
          map_smul' := fun c₁ c₂ => mul_smul c₁ c₂.val v
          map_lie' := by
            intro c₁ c₂
            change (c₁.val * 0 - c₂.val * 0) • v = ⁅c₁.val • v, c₂.val • v⁆
            simp only [mul_zero, sub_self, zero_smul, lie_smul, smul_lie, lie_self, smul_zero] }
      map_smul_alg := fun (a : k) (c : RankOneLie (k := k) k 0) => by
        change (a * c.val) • v = (algebraMap k X.alg a) • (c.val • v)
        rw [algebraMap_smul, mul_smul]
      anchor_compat := fun (c : RankOneLie (k := k) k 0) (a : k) => by
        change (Algebra.ofId k X.alg) (c.val * 0) = X.anchor (c.val • v) (algebraMap k X.alg a)
        rw [mul_zero, map_zero, Derivation.map_algebraMap] }
  have hLift : ∀ v : X.lie, (LiePseudoalgebra.forget k).IsHomLift ι (mkLift v) := by
    intro v
    apply IsHomLift.of_fac (p := LiePseudoalgebra.forget k) (ha := rfl) (hb := hXalg)
    ext
  have hFac : ∀ v : X.lie, mkLift v ≫ f = gZ := by
    intro v
    apply hom_ext
    · ext
    · ext c
      exact Subsingleton.elim (α := ZeroLie) _ _
  have hXzero : ∀ v : X.lie, v = 0 := by
    intro v
    obtain ⟨χ, -, huniq⟩ :=
      Functor.IsStronglyCartesian.universal_property (LiePseudoalgebra.forget k) φ f ι
        (𝟙 (CommAlgCat.of k k)) hcomp_base gZ
    have hv : mkLift v = χ := huniq (mkLift v) ⟨hLift v, hFac v⟩
    have h0 : mkLift 0 = χ := huniq (mkLift 0) ⟨hLift 0, hFac 0⟩
    have heq : mkLift v = mkLift 0 := hv.trans h0.symm
    have h1 := congrArg (fun m : Z ⟶ X => m.lieHom ⟨1⟩) heq
    change (1 : k) • v = (1 : k) • (0 : X.lie) at h1
    simpa using h1
  -- Step 2: Lift `(k[X], k[X] · X d/dX) → (k, 0)` to `X` and derive `X = 0` in `k[X]`.
  let D₂ : Derivation k (Polynomial k) (Polynomial k) := (Polynomial.X : Polynomial k) • polyDeriv k
  let M : LiePseudoalgebra k := rankOne (Polynomial k) D₂
  let gM : M ⟶ Y :=
    { algHom := φ
      lieHom := 0
      map_smul_alg := fun _ _ => rfl
      anchor_compat := fun p q => by
        change Polynomial.aeval (R := k) (0 : k)
          (p.val * (Polynomial.X * Polynomial.derivative q)) = 0
        simp }
  have : (LiePseudoalgebra.forget k).IsHomLift φ gM := IsHomLift.map (LiePseudoalgebra.forget k) gM
  obtain ⟨χ, ⟨hχ_lift, -⟩, -⟩ :=
    Functor.IsCartesian.universal_property (p := LiePseudoalgebra.forget k) (f := φ) (φ := f) gM
  have : (LiePseudoalgebra.forget k).IsHomLift (𝟙 A) χ := hχ_lift
  have hχ_lie : χ.lieHom ⟨1⟩ = 0 := hXzero _
  have hcompat := χ.anchor_compat ⟨1⟩ Polynomial.X
  rw [hχ_lie, map_zero] at hcompat
  have hM_anchor : M.anchor ⟨1⟩ Polynomial.X = Polynomial.X := by
    change (1 : Polynomial k) * (Polynomial.X * (polyDeriv k) Polynomial.X) = Polynomial.X
    simp [polyDeriv]
  rw [hM_anchor] at hcompat
  have hX_zero_in_Xalg : χ.algHom.hom Polynomial.X = 0 := hcompat
  have hX_eq : (Polynomial.X : Polynomial k) = 0 :=
    eq_zero_of_isHomLift_eq_id (𝟙 A) χ rfl rfl Polynomial.X hX_zero_in_Xalg
  exact Polynomial.X_ne_zero hX_eq

end Constructions

end OMA.P_mo_370077

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370077.main) := by
  rintro (h | h)
  · exact OMA.P_mo_370077.not_fibered ℝ h
  · exact OMA.P_mo_370077.not_opfibered ℝ h
