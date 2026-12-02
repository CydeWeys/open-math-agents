import Mathlib

namespace OMA.S_mo_62145

noncomputable section

abbrev R : Type := LaurentPolynomial ℂ

inductive Gen : Type
  | L
  | Linv
  | M
  | Minv
  deriving DecidableEq

inductive Rel : FreeAlgebra R Gen → FreeAlgebra R Gen → Prop
  | L_Linv : Rel (FreeAlgebra.ι R Gen.L * FreeAlgebra.ι R Gen.Linv) 1
  | Linv_L : Rel (FreeAlgebra.ι R Gen.Linv * FreeAlgebra.ι R Gen.L) 1
  | M_Minv : Rel (FreeAlgebra.ι R Gen.M * FreeAlgebra.ι R Gen.Minv) 1
  | Minv_M : Rel (FreeAlgebra.ι R Gen.Minv * FreeAlgebra.ι R Gen.M) 1
  | comm :
      Rel
        (FreeAlgebra.ι R Gen.L * FreeAlgebra.ι R Gen.M)
        ((LaurentPolynomial.T 1 : R) • (FreeAlgebra.ι R Gen.M * FreeAlgebra.ι R Gen.L))

abbrev TAlg : Type := RingQuot Rel

def gen (g : Gen) : TAlg :=
  RingQuot.mkAlgHom R Rel (FreeAlgebra.ι R g)

def Lpow (x : ℤ) : TAlg :=
  if 0 ≤ x then gen Gen.L ^ x.toNat else gen Gen.Linv ^ (-x).toNat

def Mpow (y : ℤ) : TAlg :=
  if 0 ≤ y then gen Gen.M ^ y.toNat else gen Gen.Minv ^ (-y).toNat

def Tsym : Subalgebra R TAlg :=
  Algebra.adjoin R
    { p : TAlg | ∃ (a : R) (x y : ℤ), p = a • (Lpow x * Mpow y + Lpow (-x) * Mpow (-y)) }

def L_op : Module.End R (ℤ → R) where
  toFun f i := f (i + 1)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

def Linv_op : Module.End R (ℤ → R) where
  toFun f i := f (i - 1)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

def M_op : Module.End R (ℤ → R) where
  toFun f i := LaurentPolynomial.T i * f i
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' c f := by ext i; simp [mul_left_comm]

def Minv_op : Module.End R (ℤ → R) where
  toFun f i := LaurentPolynomial.T (-i) * f i
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' c f := by ext i; simp [mul_left_comm]

def opGen (g : Gen) : Module.End R (ℤ → R) :=
  match g with
  | Gen.L => L_op
  | Gen.Linv => Linv_op
  | Gen.M => M_op
  | Gen.Minv => Minv_op

def actionFree : FreeAlgebra R Gen →ₐ[R] Module.End R (ℤ → R) :=
  FreeAlgebra.lift R opGen

def actionHom : TAlg →ₐ[R] Module.End R (ℤ → R) :=
  RingQuot.liftAlgHom R
    ⟨actionFree, by
      intro u v h
      cases h with
      | L_Linv =>
        ext f i
        simp [actionFree, opGen, L_op, Linv_op]
      | Linv_L =>
        ext f i
        simp [actionFree, opGen, L_op, Linv_op]
      | M_Minv =>
        refine LinearMap.ext fun f => funext fun i => ?_
        simp [actionFree, opGen, M_op, Minv_op, LaurentPolynomial.T_zero]
      | Minv_M =>
        refine LinearMap.ext fun f => funext fun i => ?_
        simp [actionFree, opGen, M_op, Minv_op, LaurentPolynomial.T_zero]
      | comm =>
        refine LinearMap.ext fun f => funext fun i => ?_
        simp only [actionFree, map_mul, map_smul, FreeAlgebra.lift_ι_apply, opGen,
          Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
        change LaurentPolynomial.T (i + 1) * f (i + 1) =
          LaurentPolynomial.T 1 * (LaurentPolynomial.T i * f (i + 1))
        rw [← mul_assoc, ← LaurentPolynomial.T_add, add_comm 1 i]⟩

def act (P : TAlg) (f : ℤ → R) : ℤ → R :=
  actionHom P f

theorem main :
    ∀ (f : ℤ → R), (∀ i : ℤ, f i = -f (-i)) →
      ∀ P : TAlg, act P f = 0 →
        P ∈ Submodule.span TAlg { Q : TAlg | Q ∈ Tsym ∧ act Q f = 0 } := by
  sorry

end

end OMA.S_mo_62145
