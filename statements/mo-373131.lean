import Mathlib

/-!
# Cartan matrices of combinatorial algebras

Source: https://mathoverflow.net/questions/373131

A finite-dimensional acyclic basic algebra `A` over a field `k` with complete orthogonal
idempotents `e_0, ..., e_{n-1}` is combinatorial if:

1. For all `i, j`, the Peirce space `e_i A e_j` has dimension at most `1` (and `e_i A e_i` has
   dimension `1`), corresponding to at most one nonzero path between any two vertices.
2. `A` is QF-2: the socle of every indecomposable projective right `A`-module `e_i A` and every
   indecomposable projective left `A`-module `A e_j` is simple. For an acyclic finite-dimensional
   algebra with at-most-one-dimensional Peirce spaces, this is equivalent to requiring that for
   each `i` there is a unique terminal vertex `s` such that every nonzero element of `e_i A e_j`
   extends on the right into `e_i A e_s`, and dually on the left.

The Cartan matrix has entries `c_{i, j} = dim_k (e_j A e_i)`, unique up to simultaneous
permutation of rows and columns. We formalize Question 2 of the post: two combinatorial algebras
over `k` are isomorphic as `k`-algebras if and only if their Cartan matrices are permutation
equivalent. (The equivalence holds without assuming the quiver is connected.)
-/

namespace OMA.S_mo_373131

/-- The Peirce subspace `{x : A | e₁ * x * e₂ = x}` as a `k`-submodule of `A`. -/
def peirceSubmodule {k A : Type} [Field k] [Ring A] [Algebra k A] (e₁ e₂ : A) : Submodule k A where
  carrier := {x : A | e₁ * x * e₂ = x}
  add_mem' {a b} ha hb := by
    change e₁ * (a + b) * e₂ = a + b
    change e₁ * a * e₂ = a at ha
    change e₁ * b * e₂ = b at hb
    rw [mul_add, add_mul, ha, hb]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change e₁ * (c • x) * e₂ = c • x
    change e₁ * x * e₂ = x at hx
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hx]

/-- A finite-dimensional acyclic basic QF-2 algebra over a field `k` with 0-1 Cartan matrix
(a combinatorial algebra in the sense of MathOverflow 373131). -/
structure CombinatorialAlgebra (k : Type) [Field k] where
  /-- Underlying type of the algebra. -/
  carrier : Type
  [ring : Ring carrier]
  [algebra : Algebra k carrier]
  [finiteDimensional : FiniteDimensional k carrier]
  /-- Number of vertices of the quiver. -/
  n : ℕ
  /-- The quiver has at least one vertex. -/
  n_pos : 0 < n
  /-- Complete set of primitive orthogonal idempotents indexed by the vertices. -/
  e : Fin n → carrier
  idem : ∀ i, e i * e i = e i
  orth : ∀ i j, i ≠ j → e i * e j = 0
  sum_eq_one : ∑ i, e i = 1
  /-- Acyclicity: vertices admit a topological ordering making the algebra upper triangular. -/
  acyclic : ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, j < i → ∀ a : carrier,
    e (σ i) * a * e (σ j) = 0
  /-- Each diagonal Peirce space `e_i A e_i` is 1-dimensional. -/
  basic : ∀ i : Fin n, Module.finrank k (peirceSubmodule (k := k) (e i) (e i)) = 1
  /-- Condition 1: every Peirce space `e_i A e_j` has dimension at most 1. -/
  cond1 : ∀ i j : Fin n, Module.finrank k (peirceSubmodule (k := k) (e i) (e j)) ≤ 1
  /-- Right QF-2: every indecomposable projective right module `e_i A` has simple socle. -/
  right_qf2 : ∀ i : Fin n, ∃ s : Fin n, ∀ j : Fin n, ∀ x : carrier,
    e i * x * e j = x → x ≠ 0 → ∃ y : carrier, e j * y * e s = y ∧ x * y ≠ 0
  /-- Left QF-2: every indecomposable projective left module `A e_j` has simple socle. -/
  left_qf2 : ∀ j : Fin n, ∃ t : Fin n, ∀ i : Fin n, ∀ x : carrier,
    e i * x * e j = x → x ≠ 0 → ∃ y : carrier, e t * y * e i = y ∧ y * x ≠ 0

instance {k : Type} [Field k] (A : CombinatorialAlgebra k) : Ring A.carrier := A.ring
instance {k : Type} [Field k] (A : CombinatorialAlgebra k) : Algebra k A.carrier := A.algebra
instance {k : Type} [Field k] (A : CombinatorialAlgebra k) : FiniteDimensional k A.carrier :=
  A.finiteDimensional

/-- The Peirce subspace `e_i A e_j` of a combinatorial algebra `A`. -/
def CombinatorialAlgebra.peirce {k : Type} [Field k] (A : CombinatorialAlgebra k)
    (i j : Fin A.n) : Submodule k A.carrier :=
  peirceSubmodule (k := k) (A.e i) (A.e j)

/-- The Cartan matrix `c_{i, j} = dim_k (e_j A e_i)` of a combinatorial algebra. -/
noncomputable def CombinatorialAlgebra.cartanMatrix {k : Type} [Field k]
    (A : CombinatorialAlgebra k) (i j : Fin A.n) : ℕ :=
  Module.finrank k (A.peirce j i)

/-- Two combinatorial algebras have equivalent Cartan matrices if their Cartan matrices agree up
to a bijection (simultaneous row and column permutation) of vertices. -/
def EquivalentCartan {k : Type} [Field k] (A₁ A₂ : CombinatorialAlgebra k) : Prop :=
  ∃ π : Fin A₁.n ≃ Fin A₂.n,
    ∀ i j : Fin A₁.n, A₂.cartanMatrix (π i) (π j) = A₁.cartanMatrix i j

/-- Question 2 of MathOverflow 373131: two combinatorial algebras over a field `k` are isomorphic
as `k`-algebras if and only if their Cartan matrices are equivalent. -/
theorem main :
    ∀ (k : Type) [Field k] (A₁ A₂ : CombinatorialAlgebra k),
      Nonempty (A₁.carrier ≃ₐ[k] A₂.carrier) ↔ EquivalentCartan A₁ A₂ := by
  sorry

end OMA.S_mo_373131
