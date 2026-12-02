import OMAStatements.S_mo_373131

open OMA.S_mo_373131

namespace OMA.P_mo_373131

section Helpers

variable {k : Type} [Field k]

lemma mul_geom_sum {R : Type*} [Ring R] (z : R) (m : ℕ) :
    (1 - z) * (∑ r ∈ Finset.range m, z ^ r) = 1 - z ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']
    abel

lemma geom_sum_mul {R : Type*} [Ring R] (z : R) (m : ℕ) :
    (∑ r ∈ Finset.range m, z ^ r) * (1 - z) = 1 - z ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, pow_succ]
    abel

lemma e_mem_peirce (A : CombinatorialAlgebra k) (i : Fin A.n) : A.e i ∈ A.peirce i i := by
  change A.e i * A.e i * A.e i = A.e i
  rw [A.idem, A.idem]

lemma e_ne_zero (A : CombinatorialAlgebra k) (i : Fin A.n) : A.e i ≠ 0 := by
  intro h0
  have hbot : A.peirce i i = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    change A.e i * x * A.e i = x at hx
    rw [h0, zero_mul, zero_mul] at hx
    exact hx.symm
  have hdim := A.basic i
  change Module.finrank k (A.peirce i i) = 1 at hdim
  rw [hbot, finrank_bot] at hdim
  omega

lemma peirce_mul_e_left (A : CombinatorialAlgebra k) {i j : Fin A.n} {x : A.carrier}
    (hx : x ∈ A.peirce i j) : A.e i * x = x := by
  change A.e i * x * A.e j = x at hx
  calc A.e i * x = A.e i * (A.e i * x * A.e j) := by rw [hx]
    _ = (A.e i * A.e i) * x * A.e j := by simp only [mul_assoc]
    _ = x := by rw [A.idem, hx]

lemma peirce_mul_e_right (A : CombinatorialAlgebra k) {i j : Fin A.n} {x : A.carrier}
    (hx : x ∈ A.peirce i j) : x * A.e j = x := by
  change A.e i * x * A.e j = x at hx
  calc x * A.e j = (A.e i * x * A.e j) * A.e j := by rw [hx]
    _ = A.e i * x * (A.e j * A.e j) := by simp only [mul_assoc]
    _ = x := by rw [A.idem, hx]

lemma mul_mem_peirce (A : CombinatorialAlgebra k) {i j l : Fin A.n} {x y : A.carrier}
    (hx : x ∈ A.peirce i j) (hy : y ∈ A.peirce j l) : x * y ∈ A.peirce i l := by
  change A.e i * (x * y) * A.e l = x * y
  calc A.e i * (x * y) * A.e l = (A.e i * x) * (y * A.e l) := by simp only [mul_assoc]
    _ = x * y := by rw [peirce_mul_e_left A hx, peirce_mul_e_right A hy]

lemma peirce_mul_zero_of_ne (A : CombinatorialAlgebra k) {i j j' l : Fin A.n}
    (hjj' : j ≠ j') {x y : A.carrier} (hx : x ∈ A.peirce i j) (hy : y ∈ A.peirce j' l) :
    x * y = 0 := by
  change A.e i * x * A.e j = x at hx
  change A.e j' * y * A.e l = y at hy
  calc x * y = (A.e i * x * A.e j) * (A.e j' * y * A.e l) := by rw [hx, hy]
    _ = A.e i * x * (A.e j * A.e j') * y * A.e l := by simp only [mul_assoc]
    _ = 0 := by rw [A.orth j j' hjj', mul_zero, zero_mul, zero_mul]

lemma peirce_span_eq_top (A : CombinatorialAlgebra k) {i j : Fin A.n} {x : A.carrier}
    (hx : x ∈ A.peirce i j) (hx0 : x ≠ 0) :
    Submodule.span k ({⟨x, hx⟩} : Set (A.peirce i j)) = ⊤ := by
  have hv0 : (⟨x, hx⟩ : A.peirce i j) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have h1 : Module.finrank k (Submodule.span k ({⟨x, hx⟩} : Set (A.peirce i j))) = 1 :=
    finrank_span_singleton hv0
  have hle : Module.finrank k (A.peirce i j) ≤ 1 := A.cond1 i j
  have hge : 1 ≤ Module.finrank k (A.peirce i j) := by
    rw [← h1]; exact Submodule.finrank_le _
  exact Submodule.eq_top_of_finrank_eq (by omega)

lemma exists_smul_of_mem_peirce (A : CombinatorialAlgebra k) {i j : Fin A.n} {x y : A.carrier}
    (hx : x ∈ A.peirce i j) (hx0 : x ≠ 0) (hy : y ∈ A.peirce i j) :
    ∃ c : k, y = c • x := by
  have hmem : (⟨y, hy⟩ : A.peirce i j) ∈ Submodule.span k ({⟨x, hx⟩} : Set (A.peirce i j)) := by
    rw [peirce_span_eq_top A hx hx0]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

lemma smul_eq_iff (A : CombinatorialAlgebra k) {x : A.carrier} (hx0 : x ≠ 0) {c₁ c₂ : k} :
    c₁ • x = c₂ • x ↔ c₁ = c₂ := by
  constructor
  · intro h
    have h0 : (c₁ - c₂) • x = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hx0)
  · rintro rfl; rfl

lemma cartan_eq_one_iff (A : CombinatorialAlgebra k) (i j : Fin A.n) :
    A.cartanMatrix j i = 1 ↔ ∃ x : A.carrier, x ∈ A.peirce i j ∧ x ≠ 0 := by
  unfold CombinatorialAlgebra.cartanMatrix
  constructor
  · intro h1
    have hpos : 0 < Module.finrank k (A.peirce i j) := by omega
    have : Nontrivial (A.peirce i j) := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : A.peirce i j)
    exact ⟨v.1, v.2, fun h => hv (Subtype.ext h)⟩
  · rintro ⟨x, hx, hx0⟩
    have hv0 : (⟨x, hx⟩ : A.peirce i j) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
    have hge : 1 ≤ Module.finrank k (A.peirce i j) := by
      rw [← finrank_span_singleton (K := k) hv0]; exact Submodule.finrank_le _
    have hle : Module.finrank k (A.peirce i j) ≤ 1 := A.cond1 i j
    omega

lemma decomp_sum (A : CombinatorialAlgebra k) (a : A.carrier) :
    a = ∑ i : Fin A.n, ∑ j : Fin A.n, A.e i * a * A.e j := by
  calc a = (∑ i : Fin A.n, A.e i) * a * (∑ j : Fin A.n, A.e j) := by
        rw [A.sum_eq_one, one_mul, mul_one]
    _ = ∑ j : Fin A.n, ∑ i : Fin A.n, A.e i * a * A.e j := by
        simp only [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i : Fin A.n, ∑ j : Fin A.n, A.e i * a * A.e j := Finset.sum_comm

/-! ### Part 1 (`→`): Isomorphic combinatorial algebras have equivalent Cartan matrices -/

lemma e_mul_a_mul_e_mem_peirce (A : CombinatorialAlgebra k) (i j : Fin A.n) (a : A.carrier) :
    A.e i * a * A.e j ∈ A.peirce i j := by
  change A.e i * (A.e i * a * A.e j) * A.e j = A.e i * a * A.e j
  simp only [mul_assoc, A.idem]; rw [← mul_assoc (A.e i) (A.e i), A.idem]

/-- The unique scalar `c` with `e_i * a * e_i = c • e_i`. -/
noncomputable def diagCoord (A : CombinatorialAlgebra k) (i : Fin A.n) (a : A.carrier) : k :=
  Classical.choose <| exists_smul_of_mem_peirce A (e_mem_peirce A i) (e_ne_zero A i)
    (e_mul_a_mul_e_mem_peirce A i i a)

lemma diagCoord_spec (A : CombinatorialAlgebra k) (i : Fin A.n) (a : A.carrier) :
    A.e i * a * A.e i = diagCoord A i a • A.e i :=
  Classical.choose_spec (exists_smul_of_mem_peirce A (e_mem_peirce A i) (e_ne_zero A i)
    (e_mul_a_mul_e_mem_peirce A i i a))

lemma diagCoord_eq_iff (A : CombinatorialAlgebra k) (i : Fin A.n) (a : A.carrier) (c : k) :
    diagCoord A i a = c ↔ A.e i * a * A.e i = c • A.e i := by
  rw [← smul_eq_iff A (e_ne_zero A i), ← diagCoord_spec]

/-- The diagonal `k`-algebra projection `A →ₐ[k] (Fin A.n → k)`. -/
noncomputable def diagProj (A : CombinatorialAlgebra k) : A.carrier →ₐ[k] (Fin A.n → k) where
  toFun a i := diagCoord A i a
  map_one' := by
    ext i; rw [Pi.one_apply, diagCoord_eq_iff, mul_one, A.idem, one_smul]
  map_mul' a b := by
    ext i
    rw [Pi.mul_apply, diagCoord_eq_iff]
    obtain ⟨σ, hσ⟩ := A.acyclic
    have hsum : A.e i * (a * b) * A.e i =
        ∑ j : Fin A.n, (A.e i * a * A.e j) * (A.e j * b * A.e i) := by
      calc A.e i * (a * b) * A.e i
          = A.e i * a * (∑ j : Fin A.n, A.e j) * b * A.e i := by
            rw [A.sum_eq_one, mul_one]; simp only [mul_assoc]
        _ = ∑ j : Fin A.n, A.e i * a * A.e j * b * A.e i := by
            simp only [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ j : Fin A.n, (A.e i * a * A.e j) * (A.e j * b * A.e i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [mul_assoc]; rw [← mul_assoc (A.e j) (A.e j), A.idem]
    rw [hsum, Finset.sum_eq_single i]
    · rw [diagCoord_spec, diagCoord_spec, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        A.idem, mul_smul]
    · intro j _ hji
      rcases lt_trichotomy (σ.symm j) (σ.symm i) with hlt | heq | hgt
      · have h0 := hσ (σ.symm i) (σ.symm j) hlt a
        simp only [Equiv.apply_symm_apply] at h0
        rw [h0, zero_mul]
      · exact (hji (σ.symm.injective heq)).elim
      · have h0 := hσ (σ.symm j) (σ.symm i) hgt b
        simp only [Equiv.apply_symm_apply] at h0
        rw [h0, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  map_zero' := by
    ext i; rw [Pi.zero_apply, diagCoord_eq_iff, mul_zero, zero_mul, zero_smul]
  map_add' a b := by
    ext i; rw [Pi.add_apply, diagCoord_eq_iff, mul_add, add_mul, diagCoord_spec, diagCoord_spec,
      add_smul]
  commutes' c := by
    ext i
    change diagCoord A i (algebraMap k A.carrier c) = c
    rw [Algebra.algebraMap_eq_smul_one, diagCoord_eq_iff, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, mul_one, A.idem]

lemma diagProj_e (A : CombinatorialAlgebra k) (i : Fin A.n) :
    diagProj A (A.e i) = Pi.single (M := fun _ => k) i 1 := by
  ext j
  change diagCoord A j (A.e i) = Pi.single (M := fun _ => k) i 1 j
  rw [diagCoord_eq_iff]
  by_cases h : j = i
  · subst h; simp [A.idem]
  · simp [Pi.single_eq_of_ne h, A.orth j i h]

lemma pow_eq_zero_of_diagProj_eq_zero (A : CombinatorialAlgebra k) {z : A.carrier}
    (hz : diagProj A z = 0) : z ^ A.n = 0 := by
  obtain ⟨σ, hσ⟩ := A.acyclic
  have hdiag : ∀ i : Fin A.n, A.e i * z * A.e i = 0 := fun i => by
    have := congrFun hz i
    change diagCoord A i z = 0 at this
    rw [diagCoord_spec, this, zero_smul]
  have hind : ∀ (m : ℕ) (u v : Fin A.n), v.1 < u.1 + m →
      A.e (σ u) * z ^ m * A.e (σ v) = 0 := by
    intro m
    induction m with
    | zero =>
      intro u v hlt
      simpa using hσ u v (by omega) 1
    | succ m ih =>
      intro u v hlt
      have hsplit : A.e (σ u) * z ^ (m + 1) * A.e (σ v) =
          ∑ t : Fin A.n, (A.e (σ u) * z * A.e (σ t)) * (A.e (σ t) * z ^ m * A.e (σ v)) := by
        have hsum1 : ∑ t : Fin A.n, A.e (σ t) = 1 :=
          (Equiv.sum_comp σ A.e).trans A.sum_eq_one
        calc A.e (σ u) * z ^ (m + 1) * A.e (σ v)
            = A.e (σ u) * z * (∑ t : Fin A.n, A.e (σ t)) * z ^ m * A.e (σ v) := by
              rw [hsum1, mul_one, pow_succ']; simp only [mul_assoc]
          _ = ∑ t : Fin A.n, A.e (σ u) * z * A.e (σ t) * z ^ m * A.e (σ v) := by
              simp only [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ t : Fin A.n, (A.e (σ u) * z * A.e (σ t)) * (A.e (σ t) * z ^ m * A.e (σ v)) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              simp only [mul_assoc]; rw [← mul_assoc (A.e (σ t)) (A.e (σ t)), A.idem]
      rw [hsplit]
      refine Finset.sum_eq_zero fun t _ => ?_
      rcases lt_trichotomy t u with htu | rfl | hut
      · rw [hσ u t htu z, zero_mul]
      · rw [hdiag (σ t), zero_mul]
      · rw [ih t v (by omega), mul_zero]
  have hsum1 : ∑ t : Fin A.n, A.e (σ t) = 1 := (Equiv.sum_comp σ A.e).trans A.sum_eq_one
  calc z ^ A.n = (∑ u : Fin A.n, A.e (σ u)) * z ^ A.n * (∑ v : Fin A.n, A.e (σ v)) := by
        rw [hsum1, one_mul, mul_one]
    _ = ∑ v : Fin A.n, ∑ u : Fin A.n, A.e (σ u) * z ^ A.n * A.e (σ v) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
    _ = 0 := Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ => hind A.n u v (by omega)

lemma n_le_of_algEquiv {A₁ A₂ : CombinatorialAlgebra k} (Φ : A₁.carrier ≃ₐ[k] A₂.carrier) :
    A₁.n ≤ A₂.n := by
  classical
  let S (i : Fin A₁.n) : Finset (Fin A₂.n) :=
    Finset.univ.filter fun j => diagProj A₂ (Φ (A₁.e i)) j ≠ 0
  have hne : ∀ i : Fin A₁.n, (S i).Nonempty := fun i => by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hz : diagProj A₂ (Φ (A₁.e i)) = 0 := by
      ext j
      change diagProj A₂ (Φ (A₁.e i)) j = 0
      by_contra h0
      have : j ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩
      rw [hemp] at this; exact Finset.notMem_empty j this
    have hpow : (Φ (A₁.e i)) ^ A₂.n = 0 := pow_eq_zero_of_diagProj_eq_zero A₂ hz
    have hidem : (Φ (A₁.e i)) ^ A₂.n = Φ (A₁.e i) := by
      have hid : Φ (A₁.e i) * Φ (A₁.e i) = Φ (A₁.e i) := by rw [← map_mul, A₁.idem]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero A₂.n_pos.ne'
      rw [hm]
      clear hm hpow
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, hid]
    rw [hidem] at hpow
    exact e_ne_zero A₁ i (Φ.injective (by simpa using hpow))
  have hdisj : ∀ i i' : Fin A₁.n, i ≠ i' → Disjoint (S i) (S i') := fun i i' hii' => by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    have hprod : diagProj A₂ (Φ (A₁.e i)) j * diagProj A₂ (Φ (A₁.e i')) j = 0 := by
      have h0 : diagProj A₂ (Φ (A₁.e i)) * diagProj A₂ (Φ (A₁.e i')) = 0 := by
        rw [← map_mul, ← map_mul, A₁.orth i i' hii', map_zero, map_zero]
      exact congrFun h0 j
    exact (mul_ne_zero h1 h2) hprod
  calc A₁.n = ∑ _i : Fin A₁.n, 1 := by simp
    _ ≤ ∑ i : Fin A₁.n, (S i).card := Finset.sum_le_sum fun i _ => (hne i).card_pos
    _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion (fun i _ i' _ h => hdisj i i' h)).symm
    _ ≤ (Finset.univ : Finset (Fin A₂.n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = A₂.n := by simp

lemma equivalentCartan_of_algEquiv {A₁ A₂ : CombinatorialAlgebra k}
    (Φ : A₁.carrier ≃ₐ[k] A₂.carrier) : EquivalentCartan A₁ A₂ := by
  classical
  have hn_eq : A₁.n = A₂.n := le_antisymm (n_le_of_algEquiv Φ) (n_le_of_algEquiv Φ.symm)
  let S (i : Fin A₁.n) : Finset (Fin A₂.n) :=
    Finset.univ.filter fun j => diagProj A₂ (Φ (A₁.e i)) j ≠ 0
  have hne : ∀ i : Fin A₁.n, 1 ≤ (S i).card := fun i => by
    by_contra hlt
    have hemp : S i = ∅ := Finset.card_eq_zero.mp (by omega)
    have hz : diagProj A₂ (Φ (A₁.e i)) = 0 := by
      ext j
      change diagProj A₂ (Φ (A₁.e i)) j = 0
      by_contra h0
      have : j ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩
      rw [hemp] at this; exact Finset.notMem_empty j this
    have hpow := pow_eq_zero_of_diagProj_eq_zero A₂ hz
    have hid : Φ (A₁.e i) * Φ (A₁.e i) = Φ (A₁.e i) := by rw [← map_mul, A₁.idem]
    have hidem : (Φ (A₁.e i)) ^ A₂.n = Φ (A₁.e i) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero A₂.n_pos.ne'
      rw [hm]; clear hm hpow
      induction m with | zero => simp | succ m ih => rw [pow_succ, ih, hid]
    rw [hidem] at hpow
    exact e_ne_zero A₁ i (Φ.injective (by simpa using hpow))
  have hdisj : ∀ i i' : Fin A₁.n, i ≠ i' → Disjoint (S i) (S i') := fun i i' hii' => by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have hprod : diagProj A₂ (Φ (A₁.e i)) j * diagProj A₂ (Φ (A₁.e i')) j = 0 := by
      have h0 : diagProj A₂ (Φ (A₁.e i)) * diagProj A₂ (Φ (A₁.e i')) = 0 := by
        rw [← map_mul, ← map_mul, A₁.orth i i' hii', map_zero, map_zero]
      exact congrFun h0 j
    exact mul_ne_zero (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2 hprod
  have hsum_eq : ∑ i : Fin A₁.n, (S i).card = ∑ _i : Fin A₁.n, 1 := by
    refine le_antisymm ?_ (Finset.sum_le_sum fun i _ => hne i)
    calc ∑ i : Fin A₁.n, (S i).card
        = (Finset.univ.biUnion S).card := (Finset.card_biUnion (fun i _ i' _ h => hdisj i i' h)).symm
      _ ≤ (Finset.univ : Finset (Fin A₂.n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = A₂.n := by simp
      _ = ∑ _i : Fin A₁.n, 1 := by simp [hn_eq]
  have hcard1 : ∀ i : Fin A₁.n, (S i).card = 1 := fun i =>
    (Finset.sum_eq_sum_iff_of_le (fun j _ => hne j)).mp hsum_eq.symm i (Finset.mem_univ i) |>.symm
  choose πFun hπFun using fun i => Finset.card_eq_one.mp (hcard1 i)
  have hπInj : Function.Injective πFun := by
    intro i₁ i₂ heq
    by_contra hne'
    have h1 : πFun i₁ ∈ S i₁ := by rw [hπFun i₁]; exact Finset.mem_singleton_self _
    have h2 : πFun i₁ ∈ S i₂ := by rw [heq, hπFun i₂]; exact Finset.mem_singleton_self _
    exact Finset.disjoint_left.mp (hdisj i₁ i₂ hne') h1 h2
  have hπBij : Function.Bijective πFun :=
    (Fintype.bijective_iff_injective_and_card πFun).mpr ⟨hπInj, by simp [hn_eq]⟩
  let π : Fin A₁.n ≃ Fin A₂.n := Equiv.ofBijective πFun hπBij
  have hproj_f : ∀ i : Fin A₁.n, diagProj A₂ (Φ (A₁.e i)) = Pi.single (M := fun _ => k) (π i) 1 := by
    intro i
    ext j
    by_cases hj : j = π i
    · subst hj
      have hmem : π i ∈ S i := by change πFun i ∈ S i; rw [hπFun i]; exact Finset.mem_singleton_self _
      have hne0 : diagProj A₂ (Φ (A₁.e i)) (π i) ≠ 0 := (Finset.mem_filter.mp hmem).2
      have hidem : diagProj A₂ (Φ (A₁.e i)) (π i) * diagProj A₂ (Φ (A₁.e i)) (π i) =
          diagProj A₂ (Φ (A₁.e i)) (π i) := by
        have h0 : diagProj A₂ (Φ (A₁.e i)) * diagProj A₂ (Φ (A₁.e i)) = diagProj A₂ (Φ (A₁.e i)) := by
          rw [← map_mul, ← map_mul, A₁.idem]
        exact congrFun h0 (π i)
      rw [Pi.single_eq_same]
      exact mul_left_cancel₀ hne0 (by rw [hidem, mul_one])
    · rw [Pi.single_eq_of_ne hj]
      by_contra hne0
      have hmem : j ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne0⟩
      rw [hπFun i] at hmem
      exact hj (Finset.mem_singleton.mp hmem)
  -- Explicit unit `u = ∑ i, Φ (e_i) * e'_{π i}` conjugating `Φ (e_i)` to `e'_{π i}`.
  let u : A₂.carrier := ∑ i : Fin A₁.n, Φ (A₁.e i) * A₂.e (π i)
  have hdu : diagProj A₂ u = 1 := by
    rw [map_sum]
    ext j
    simp only [Finset.sum_apply, map_mul, Pi.mul_apply, hproj_f, diagProj_e, Pi.one_apply]
    rw [Finset.sum_eq_single (π.symm j)]
    · simp
    · intro i _ hi
      have hne' : j ≠ π i := fun h => hi (by subst h; simp)
      simp [Pi.single_eq_of_ne hne']
    · intro h; exact (h (Finset.mem_univ _)).elim
  let z : A₂.carrier := 1 - u
  have hdz : diagProj A₂ z = 0 := by simp [z, hdu]
  have hzn : z ^ A₂.n = 0 := pow_eq_zero_of_diagProj_eq_zero A₂ hdz
  let uInv : A₂.carrier := ∑ r ∈ Finset.range A₂.n, z ^ r
  have hu_inv : u * uInv = 1 := by
    have h1 : u = 1 - z := by simp [z]
    rw [h1, mul_geom_sum, hzn, sub_zero]
  have hinv_u : uInv * u = 1 := by
    have h1 : u = 1 - z := by simp [z]
    rw [h1, geom_sum_mul, hzn, sub_zero]
  have hconj : ∀ i : Fin A₁.n, Φ (A₁.e i) * u = u * A₂.e (π i) := fun i => by
    have hL : Φ (A₁.e i) * u = Φ (A₁.e i) * A₂.e (π i) := by
      simp only [u, Finset.mul_sum]
      rw [Finset.sum_eq_single i]
      · rw [← mul_assoc, ← map_mul, A₁.idem]
      · intro j _ hji
        rw [← mul_assoc, ← map_mul, A₁.orth i j (Ne.symm hji), map_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hR : u * A₂.e (π i) = Φ (A₁.e i) * A₂.e (π i) := by
      simp only [u, Finset.sum_mul]
      rw [Finset.sum_eq_single i]
      · rw [mul_assoc, A₂.idem]
      · intro j _ hji
        rw [mul_assoc, A₂.orth (π j) (π i) (fun h => hji (π.injective h)), mul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    exact hL.trans hR.symm
  refine ⟨π, fun i j => ?_⟩
  unfold CombinatorialAlgebra.cartanMatrix
  have heq : LinearEquiv (RingHom.id k) (A₁.peirce j i) (A₂.peirce (π j) (π i)) :=
    { toFun := fun x =>
        ⟨uInv * Φ x.1 * u, by
          change A₂.e (π j) * (uInv * Φ x.1 * u) * A₂.e (π i) = uInv * Φ x.1 * u
          have hx : A₁.e j * x.1 * A₁.e i = x.1 := x.2
          have hl : A₂.e (π j) * uInv = uInv * Φ (A₁.e j) := by
            calc A₂.e (π j) * uInv = (uInv * u) * A₂.e (π j) * uInv := by rw [hinv_u, one_mul]
              _ = uInv * (u * A₂.e (π j)) * uInv := by simp only [mul_assoc]
              _ = uInv * (Φ (A₁.e j) * u) * uInv := by rw [← hconj j]
              _ = uInv * Φ (A₁.e j) * (u * uInv) := by simp only [mul_assoc]
              _ = uInv * Φ (A₁.e j) := by rw [hu_inv, mul_one]
          calc A₂.e (π j) * (uInv * Φ x.1 * u) * A₂.e (π i)
              = (A₂.e (π j) * uInv) * Φ x.1 * (u * A₂.e (π i)) := by simp only [mul_assoc]
            _ = (uInv * Φ (A₁.e j)) * Φ x.1 * (Φ (A₁.e i) * u) := by rw [hl, ← hconj i]
            _ = uInv * Φ (A₁.e j * x.1 * A₁.e i) * u := by simp only [map_mul, mul_assoc]
            _ = uInv * Φ x.1 * u := by rw [hx]⟩
      invFun := fun y =>
        ⟨Φ.symm (u * y.1 * uInv), by
          change A₁.e j * Φ.symm (u * y.1 * uInv) * A₁.e i = Φ.symm (u * y.1 * uInv)
          have hy : A₂.e (π j) * y.1 * A₂.e (π i) = y.1 := y.2
          have hr : uInv * Φ (A₁.e i) = A₂.e (π i) * uInv := by
            calc uInv * Φ (A₁.e i) = uInv * Φ (A₁.e i) * (u * uInv) := by rw [hu_inv, mul_one]
              _ = uInv * (Φ (A₁.e i) * u) * uInv := by simp only [mul_assoc]
              _ = uInv * (u * A₂.e (π i)) * uInv := by rw [hconj i]
              _ = (uInv * u) * A₂.e (π i) * uInv := by simp only [mul_assoc]
              _ = A₂.e (π i) * uInv := by rw [hinv_u, one_mul]
          apply Φ.injective
          simp only [map_mul, AlgEquiv.apply_symm_apply]
          calc Φ (A₁.e j) * (u * y.1 * uInv) * Φ (A₁.e i)
              = (Φ (A₁.e j) * u) * y.1 * (uInv * Φ (A₁.e i)) := by simp only [mul_assoc]
            _ = (u * A₂.e (π j)) * y.1 * (A₂.e (π i) * uInv) := by rw [hconj j, hr]
            _ = u * (A₂.e (π j) * y.1 * A₂.e (π i)) * uInv := by simp only [mul_assoc]
            _ = u * y.1 * uInv := by rw [hy]⟩
      map_add' := fun x y => by ext; simp [mul_add, add_mul]
      map_smul' := fun c x => by ext; simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      left_inv := fun x => by
        ext; dsimp
        calc Φ.symm (u * (uInv * Φ x.1 * u) * uInv)
            = Φ.symm ((u * uInv) * Φ x.1 * (u * uInv)) := by simp only [mul_assoc]
          _ = x.1 := by rw [hu_inv, one_mul, mul_one, AlgEquiv.symm_apply_apply]
      right_inv := fun y => by
        ext; dsimp
        calc uInv * Φ (Φ.symm (u * y.1 * uInv)) * u
            = (uInv * u) * y.1 * (uInv * u) := by
              rw [AlgEquiv.apply_symm_apply]; simp only [mul_assoc]
          _ = y.1 := by rw [hinv_u, one_mul, mul_one] }
  exact heq.finrank_eq.symm

/-! ### Part 2 (`←`): Canonical basis via telescoping 2-cocycle trivialization -/

lemma exists_canonical_basis (A : CombinatorialAlgebra k) :
    ∃ q : Fin A.n → Fin A.n → A.carrier,
      (∀ i j, q i j ∈ A.peirce i j) ∧
      (∀ i, q i i = A.e i) ∧
      (∀ i j, A.cartanMatrix j i = 1 → q i j ≠ 0) ∧
      (∀ i j, A.cartanMatrix j i = 0 → q i j = 0) ∧
      (∀ i j l, q i j * q j l =
        if A.cartanMatrix j i = 1 ∧ A.cartanMatrix l j = 1 ∧ A.cartanMatrix l i = 1
        then q i l else 0) := by
  classical
  obtain ⟨σ, hσ⟩ := A.acyclic
  let edge (u v : Fin A.n) : Prop := A.cartanMatrix (σ v) (σ u) = 1
  have hedge_le : ∀ {u v : Fin A.n}, edge u v → u ≤ v := fun {u v} huv => by
    by_contra hlt; push Not at hlt
    obtain ⟨x, hx, hx0⟩ := (cartan_eq_one_iff A (σ u) (σ v)).mp huv
    change A.e (σ u) * x * A.e (σ v) = x at hx
    rw [hσ u v hlt x] at hx
    exact hx0 hx.symm
  have hedge_refl : ∀ u : Fin A.n, edge u u := fun u =>
    (cartan_eq_one_iff A (σ u) (σ u)).mpr ⟨A.e (σ u), e_mem_peirce A (σ u), e_ne_zero A (σ u)⟩
  -- Pick initial basis `p u v` in sorted coordinates, with `p u u = e (σ u)`.
  let p (u v : Fin A.n) : A.carrier :=
    if h : u = v then A.e (σ u)
    else if huv : edge u v then Classical.choose ((cartan_eq_one_iff A (σ u) (σ v)).mp huv)
    else 0
  have hp_mem : ∀ u v, p u v ∈ A.peirce (σ u) (σ v) := fun u v => by
    dsimp only [p]
    split_ifs with h1 h2
    · subst h1; exact e_mem_peirce A (σ u)
    · exact (Classical.choose_spec ((cartan_eq_one_iff A (σ u) (σ v)).mp h2)).1
    · exact Submodule.zero_mem _
  have hp_diag : ∀ u, p u u = A.e (σ u) := fun u => by simp [p]
  have hp_ne : ∀ {u v}, edge u v → p u v ≠ 0 := fun {u v} huv => by
    dsimp only [p]
    by_cases h1 : u = v
    · rw [dif_pos h1]; exact e_ne_zero A (σ u)
    · rw [dif_neg h1, dif_pos huv]
      exact (Classical.choose_spec ((cartan_eq_one_iff A (σ u) (σ v)).mp huv)).2
  have hp_zero : ∀ {u v}, ¬ edge u v → p u v = 0 := fun {u v} huv => by
    dsimp only [p]
    by_cases h1 : u = v
    · subst h1; exact (huv (hedge_refl u)).elim
    · rw [dif_neg h1, dif_neg huv]
  -- Choose socle map `s : Fin A.n → Fin A.n` from `right_qf2`.
  have hqf2 : ∀ u : Fin A.n, ∃ s : Fin A.n, ∀ v : Fin A.n, ∀ x : A.carrier,
      x ∈ A.peirce (σ u) (σ v) → x ≠ 0 → ∃ y ∈ A.peirce (σ v) (σ s), x * y ≠ 0 := fun u => by
    obtain ⟨s', hs'⟩ := A.right_qf2 (σ u)
    refine ⟨σ.symm s', fun v x hx hx0 => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hs' (σ v) x hx hx0
    exact ⟨y, by change A.e (σ v) * y * A.e (σ (σ.symm s')) = y; simpa using hy, hxy⟩
  choose s hs using hqf2
  -- Step 2: `edge u v → edge v (s u) ∧ edge (s u) (s v)`, and `s^[A.n]` collapses every edge.
  have hstep2a : ∀ {u v}, edge u v → edge v (s u) := fun {u v} huv => by
    obtain ⟨y, hy, hxy⟩ := hs u v (p u v) (hp_mem u v) (hp_ne huv)
    exact (cartan_eq_one_iff A (σ v) (σ (s u))).mpr ⟨y, hy, fun hy0 => hxy (by simp [hy0])⟩
  have hstep2b : ∀ {u v}, edge u v → edge (s u) (s v) := fun {u v} huv =>
    hstep2a (hstep2a huv)
  have hs_ge : ∀ u, u ≤ s u := fun u => hedge_le (hstep2a (hedge_refl u))
  have hs_sink : ∀ {u v}, s u = u → edge u v → v = u := fun {u v} hsu huv =>
    le_antisymm (hsu ▸ hedge_le (hstep2a huv)) (hedge_le huv)
  have hstep2_iter : ∀ (m : ℕ) {u v}, edge u v → edge (s^[m] u) (s^[m] v) := by
    intro m; induction m with
    | zero => intro u v huv; exact huv
    | succ m ih =>
      intro u v huv
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hstep2b (ih huv)
  have hs_fix : ∀ u : Fin A.n, s (s^[A.n] u) = s^[A.n] u := fun u => by
    have hprog : ∀ m : ℕ, s (s^[m] u) = s^[m] u ∨ u.1 + m ≤ (s^[m] u).1 := by
      intro m; induction m with
      | zero => right; simp
      | succ m ih =>
        rcases ih with hfix | hle
        · left
          rw [Function.iterate_succ_apply', hfix, hfix]
        · rcases (hs_ge (s^[m] u)).eq_or_lt with heq | hlt
          · left; rw [Function.iterate_succ_apply', ← heq, ← heq]
          · right
            rw [Function.iterate_succ_apply']
            have : (s^[m] u).1 < (s (s^[m] u)).1 := hlt
            omega
    rcases hprog A.n with hfix | hle
    · exact hfix
    · exfalso; have := (s^[A.n] u).2; omega
  have hiter_eq : ∀ {u v}, edge u v → s^[A.n] u = s^[A.n] v := fun {u v} huv =>
    (hs_sink (hs_fix u) (hstep2_iter A.n huv)).symm
  -- Step 1: Backward induction on `u` shows `p u v * p v w ≠ 0` on every `C`-triangle.
  have hstep1 : ∀ (d : ℕ) (u v w : Fin A.n), A.n - u.1 = d →
      edge u v → edge v w → edge u w → p u v * p v w ≠ 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u v w hd huv hvw huw
      by_cases huv_eq : u = v
      · subst huv_eq; rw [hp_diag, peirce_mul_e_left A (hp_mem u w)]; exact hp_ne huw
      · have huv_lt : u.1 < v.1 := lt_of_le_of_ne (hedge_le huv) (fun h => huv_eq (Fin.ext h))
        have hvsu : edge v (s u) := hstep2a huv
        have hwsu : edge w (s u) := hstep2a huw
        have h_vw_su : p v w * p w (s u) ≠ 0 :=
          ih (A.n - v.1) (by omega) v w (s u) rfl hvw hwsu hvsu
        obtain ⟨β, hβ⟩ := exists_smul_of_mem_peirce A (hp_mem v (s u)) (hp_ne hvsu)
          (mul_mem_peirce A (hp_mem v w) (hp_mem w (s u)))
        have hβ0 : β ≠ 0 := fun h0 => h_vw_su (by rw [hβ, h0, zero_smul])
        obtain ⟨y, hy, hpy⟩ := hs u v (p u v) (hp_mem u v) (hp_ne huv)
        obtain ⟨α, hα⟩ := exists_smul_of_mem_peirce A (hp_mem v (s u)) (hp_ne hvsu) hy
        have hp_uv_su : p u v * p v (s u) ≠ 0 := fun h0 => hpy (by
          rw [hα, Algebra.mul_smul_comm, h0, smul_zero])
        intro hzero
        have h1 : (p u v * p v w) * p w (s u) = 0 := by rw [hzero, zero_mul]
        rw [mul_assoc, hβ, Algebra.mul_smul_comm] at h1
        exact hp_uv_su ((smul_eq_zero.mp h1).resolve_left hβ0)
  -- Structure constants `c u v w ∈ kˣ` for triangles `(u, v, w)`.
  have hc_ex : ∀ u v w : Fin A.n, ∃ c : k, c ≠ 0 ∧
      (edge u v → edge v w → edge u w → p u v * p v w = c • p u w) := fun u v w => by
    by_cases h : edge u v ∧ edge v w ∧ edge u w
    · obtain ⟨huv, hvw, huw⟩ := h
      obtain ⟨c, hc⟩ := exists_smul_of_mem_peirce A (hp_mem u w) (hp_ne huw)
        (mul_mem_peirce A (hp_mem u v) (hp_mem v w))
      have hc0 : c ≠ 0 := fun h0 => hstep1 (A.n - u.1) u v w rfl huv hvw huw (by rw [hc, h0, zero_smul])
      exact ⟨c, hc0, fun _ _ _ => hc⟩
    · exact ⟨1, one_ne_zero, fun huv hvw huw => (h ⟨huv, hvw, huw⟩).elim⟩
  choose c hc_ne hc_eq using hc_ex
  have hc_left : ∀ {u v}, edge u v → c u u v = 1 := fun {u v} huv => by
    have h1 := hc_eq u u v (hedge_refl u) huv huv
    rw [hp_diag, peirce_mul_e_left A (hp_mem u v)] at h1
    exact (smul_eq_iff A (hp_ne huv)).mp (by rw [← h1, one_smul])
  have hc_right : ∀ {u v}, edge u v → c u v v = 1 := fun {u v} huv => by
    have h1 := hc_eq u v v huv (hedge_refl v) huv
    rw [hp_diag, peirce_mul_e_right A (hp_mem u v)] at h1
    exact (smul_eq_iff A (hp_ne huv)).mp (by rw [← h1, one_smul])
  have hcocycle : ∀ {a b d e : Fin A.n},
      edge a b → edge b d → edge d e → edge a d → edge b e → edge a e →
      c a b d * c a d e = c b d e * c a b e := fun {a b d e} hab hbd hde had hbe hae => by
    have h1 : (p a b * p b d) * p d e = (c a b d * c a d e) • p a e := by
      rw [hc_eq a b d hab hbd had, Algebra.smul_mul_assoc, hc_eq a d e had hde hae, smul_smul]
    have h2 : p a b * (p b d * p d e) = (c b d e * c a b e) • p a e := by
      rw [hc_eq b d e hbd hde hbe, Algebra.mul_smul_comm, hc_eq a b e hab hbe hae, smul_smul]
    rw [mul_assoc] at h1
    exact (smul_eq_iff A (hp_ne hae)).mp (h1.symm.trans h2)
  -- Step 3: Telescoping coboundary trivialization.
  let f (u v : Fin A.n) : k := c u v (s u) / c v (s u) (s v)
  have hf_ne : ∀ u v, f u v ≠ 0 := fun u v => div_ne_zero (hc_ne _ _ _) (hc_ne _ _ _)
  have hf_diag : ∀ u, f u u = 1 := fun u => by
    dsimp only [f]
    rw [hc_left (hstep2a (hedge_refl u)), hc_right (hstep2a (hedge_refl u)), div_one]
  have hstep3 : ∀ {u v w : Fin A.n}, edge u v → edge v w → edge u w →
      c u v w = (f u v * f v w / f u w) * c (s u) (s v) (s w) := fun {u v w} huv hvw huw => by
    have hvsu : edge v (s u) := hstep2a huv
    have hwsu : edge w (s u) := hstep2a huw
    have hwsv : edge w (s v) := hstep2a hvw
    have husu : edge u (s u) := hstep2a (hedge_refl u)
    have hvsv : edge v (s v) := hstep2a (hedge_refl v)
    have hwsw : edge w (s w) := hstep2a (hedge_refl w)
    have hsusv : edge (s u) (s v) := hstep2b huv
    have hsvsw : edge (s v) (s w) := hstep2b hvw
    have hsusw : edge (s u) (s w) := hstep2b huw
    have e1 := hcocycle huv hvw hwsu huw hvsu husu
    have e2 := hcocycle hvw hwsu hsusv hvsu hwsv hvsv
    have e3 := hcocycle hwsu hsusv hsvsw hwsv hsusw hwsw
    dsimp only [f]
    have h1 := hc_ne u v (s u)
    have h2 := hc_ne v (s u) (s v)
    have h3 := hc_ne v w (s v)
    have h4 := hc_ne w (s v) (s w)
    have h5 := hc_ne u w (s u)
    have h6 := hc_ne w (s u) (s w)
    have h7 := hc_ne v w (s u)
    have h8 := hc_ne w (s u) (s v)
    field_simp
    have hprod : (c u v w * c u w (s u)) * (c v w (s u) * c v (s u) (s v)) *
        (c w (s u) (s v) * c w (s v) (s w)) =
        (c v w (s u) * c u v (s u)) * (c w (s u) (s v) * c v w (s v)) *
        (c (s u) (s v) (s w) * c w (s u) (s w)) := by rw [e1, e2, e3]
    apply mul_left_cancel₀ (mul_ne_zero h7 h8)
    linear_combination hprod
  let g (u v : Fin A.n) : k := ∏ m ∈ Finset.range A.n, f (s^[m] u) (s^[m] v)
  have hg_ne : ∀ u v, g u v ≠ 0 := fun u v =>
    Finset.prod_ne_zero_iff.mpr fun m _ => hf_ne _ _
  have hg_diag : ∀ u, g u u = 1 := fun u =>
    Finset.prod_eq_one fun m _ => hf_diag _
  have htele : ∀ (m : ℕ) {u v w : Fin A.n}, edge u v → edge v w → edge u w →
      c u v w = ((∏ r ∈ Finset.range m, f (s^[r] u) (s^[r] v)) *
        (∏ r ∈ Finset.range m, f (s^[r] v) (s^[r] w)) /
        (∏ r ∈ Finset.range m, f (s^[r] u) (s^[r] w))) *
        c (s^[m] u) (s^[m] v) (s^[m] w) := by
    intro m; induction m with
    | zero => intro u v w _ _ _; simp
    | succ m ih =>
      intro u v w huv hvw huw
      rw [ih huv hvw huw,
        hstep3 (hstep2_iter m huv) (hstep2_iter m hvw) (hstep2_iter m huw)]
      simp only [Finset.prod_range_succ, Function.iterate_succ_apply']
      have hne1 : (∏ r ∈ Finset.range m, f (s^[r] u) (s^[r] w)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ => hf_ne _ _
      have hne2 : f (s^[m] u) (s^[m] w) ≠ 0 := hf_ne _ _
      field_simp
  have htriv : ∀ {u v w : Fin A.n}, edge u v → edge v w → edge u w →
      c u v w = g u v * g v w / g u w := fun {u v w} huv hvw huw => by
    have h1 := htele A.n huv hvw huw
    have h_uv : s^[A.n] u = s^[A.n] v := hiter_eq huv
    have h_vw : s^[A.n] v = s^[A.n] w := hiter_eq hvw
    have hc1 : c (s^[A.n] u) (s^[A.n] v) (s^[A.n] w) = 1 := by
      rw [← h_vw, ← h_uv]; exact hc_left (hedge_refl _)
    simpa only [hc1, mul_one] using h1
  -- Rescale `p u v` by `(g u v)⁻¹` and transport back along `σ.symm`.
  let q (i j : Fin A.n) : A.carrier := (g (σ.symm i) (σ.symm j))⁻¹ • p (σ.symm i) (σ.symm j)
  refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hm := hp_mem (σ.symm i) (σ.symm j)
    simp only [Equiv.apply_symm_apply] at hm
    exact Submodule.smul_mem _ _ hm
  · intro i
    simp [q, hg_diag, hp_diag]
  · intro i j hij
    have hedge : edge (σ.symm i) (σ.symm j) := by simpa [edge] using hij
    exact smul_ne_zero (inv_ne_zero (hg_ne _ _)) (hp_ne hedge)
  · intro i j hij
    have hne : ¬ edge (σ.symm i) (σ.symm j) := by
      simp only [edge, Equiv.apply_symm_apply]; omega
    simp [q, hp_zero hne]
  · intro i j l
    set u := σ.symm i; set v := σ.symm j; set w := σ.symm l
    by_cases h : A.cartanMatrix j i = 1 ∧ A.cartanMatrix l j = 1 ∧ A.cartanMatrix l i = 1
    · rw [if_pos h]
      have huv : edge u v := by simpa [edge, u, v] using h.1
      have hvw : edge v w := by simpa [edge, v, w] using h.2.1
      have huw : edge u w := by simpa [edge, u, w] using h.2.2
      dsimp only [q]
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc_eq u v w huv hvw huw,
        smul_smul, smul_smul, htriv huv hvw huw]
      have hguv := hg_ne u v; have hgvw := hg_ne v w; have hguw := hg_ne u w
      congr 1
      change (g u v)⁻¹ * (g v w)⁻¹ * (g u v * g v w / g u w) = (g u w)⁻¹
      field_simp
    · rw [if_neg h]
      by_cases hli : A.cartanMatrix l i = 1
      · have hnot : ¬ (edge u v ∧ edge v w) := fun ⟨h1, h2⟩ =>
          h ⟨by simpa [edge, u, v] using h1, by simpa [edge, v, w] using h2, hli⟩
        rcases not_and_or.mp hnot with h1 | h2
        · change ((g u v)⁻¹ • p u v) * ((g v w)⁻¹ • p v w) = 0
          rw [hp_zero h1, smul_zero, zero_mul]
        · change ((g u v)⁻¹ • p u v) * ((g v w)⁻¹ • p v w) = 0
          rw [hp_zero h2, smul_zero, mul_zero]
      · have hmem : q i j * q j l ∈ A.peirce i l := by
          have hm1 : q i j ∈ A.peirce i j := by
            have := hp_mem u v; simp only [u, v, Equiv.apply_symm_apply] at this
            exact Submodule.smul_mem _ _ this
          have hm2 : q j l ∈ A.peirce j l := by
            have := hp_mem v w; simp only [v, w, Equiv.apply_symm_apply] at this
            exact Submodule.smul_mem _ _ this
          exact mul_mem_peirce A hm1 hm2
        by_contra hne0
        exact hli ((cartan_eq_one_iff A i l).mpr ⟨q i j * q j l, hmem, hne0⟩)

lemma algEquiv_of_equivalentCartan {A₁ A₂ : CombinatorialAlgebra k}
    (hEq : EquivalentCartan A₁ A₂) : Nonempty (A₁.carrier ≃ₐ[k] A₂.carrier) := by
  classical
  obtain ⟨π, hπ⟩ := hEq
  obtain ⟨q₁, hq1_mem, hq1_diag, hq1_ne, hq1_zero, hq1_mul⟩ := exists_canonical_basis A₁
  obtain ⟨q₂, hq2_mem, hq2_diag, hq2_ne, hq2_zero, hq2_mul⟩ := exists_canonical_basis A₂
  -- Coordinate functional for `A₁` in basis `q₁`: `e_i * a * e_j = coord a i j • q₁ i j`.
  have hcoord_ex : ∀ (a : A₁.carrier) (i j : Fin A₁.n), ∃ c : k,
      A₁.e i * a * A₁.e j = c • q₁ i j ∧ (A₁.cartanMatrix j i = 0 → c = 0) := fun a i j => by
    have hmem : A₁.e i * a * A₁.e j ∈ A₁.peirce i j := by
      change A₁.e i * (A₁.e i * a * A₁.e j) * A₁.e j = A₁.e i * a * A₁.e j
      simp only [mul_assoc, A₁.idem]; rw [← mul_assoc (A₁.e i) (A₁.e i), A₁.idem]
    by_cases h1 : A₁.cartanMatrix j i = 1
    · obtain ⟨c, hc⟩ := exists_smul_of_mem_peirce A₁ (hq1_mem i j) (hq1_ne i j h1) hmem
      exact ⟨c, hc, fun h0 => by omega⟩
    · have h0 : A₁.e i * a * A₁.e j = 0 := by
        by_contra hne
        exact h1 ((cartan_eq_one_iff A₁ i j).mpr ⟨_, hmem, hne⟩)
      exact ⟨0, by simp [h0], fun _ => rfl⟩
  choose coord hcoord_eq hcoord_zero using hcoord_ex
  have hcoord_uniq : ∀ (a : A₁.carrier) (i j : Fin A₁.n) (c : k),
      A₁.e i * a * A₁.e j = c • q₁ i j → (A₁.cartanMatrix j i = 0 → c = 0) →
      coord a i j = c := fun a i j c hc hc0 => by
    by_cases h1 : A₁.cartanMatrix j i = 1
    · exact (smul_eq_iff A₁ (hq1_ne i j h1)).mp ((hcoord_eq a i j).symm.trans hc)
    · have hdim : A₁.cartanMatrix j i ≤ 1 := A₁.cond1 i j
      have hz : A₁.cartanMatrix j i = 0 := by omega
      rw [hcoord_zero a i j hz, hc0 hz]
  have hcoord_add : ∀ a b i j, coord (a + b) i j = coord a i j + coord b i j := fun a b i j => by
    refine hcoord_uniq _ i j _ ?_ (fun h0 => by simp [hcoord_zero _ i j h0])
    rw [mul_add, add_mul, hcoord_eq, hcoord_eq, add_smul]
  have hcoord_smul : ∀ (c : k) a i j, coord (c • a) i j = c * coord a i j := fun c a i j => by
    refine hcoord_uniq _ i j _ ?_ (fun h0 => by simp [hcoord_zero _ i j h0])
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hcoord_eq, mul_smul]
  have hcoord_q1 : ∀ i j i' j', coord (q₁ i' j') i j =
      if i = i' ∧ j = j' ∧ A₁.cartanMatrix j i = 1 then 1 else 0 := fun i j i' j' => by
    refine hcoord_uniq _ i j _ ?_ (fun h0 => by simp [h0])
    by_cases h : i = i' ∧ j = j' ∧ A₁.cartanMatrix j i = 1
    · obtain ⟨rfl, rfl, _⟩ := h
      rw [if_pos ⟨rfl, rfl, ‹_›⟩, one_smul]
      exact hq1_mem i j
    · rw [if_neg h, zero_smul]
      by_cases hij : i = i' ∧ j = j'
      · obtain ⟨rfl, rfl⟩ := hij
        have hne1 : A₁.cartanMatrix j i ≠ 1 := fun h1 => h ⟨rfl, rfl, h1⟩
        have hdim : A₁.cartanMatrix j i ≤ 1 := A₁.cond1 i j
        rw [hq1_zero i j (by omega), mul_zero, zero_mul]
      · rcases not_and_or.mp hij with hi | hj
        · have hx : A₁.e i' * q₁ i' j' = q₁ i' j' := peirce_mul_e_left A₁ (hq1_mem i' j')
          calc A₁.e i * q₁ i' j' * A₁.e j = A₁.e i * (A₁.e i' * q₁ i' j') * A₁.e j := by rw [hx]
            _ = (A₁.e i * A₁.e i') * q₁ i' j' * A₁.e j := by simp only [mul_assoc]
            _ = 0 := by rw [A₁.orth i i' hi, zero_mul, zero_mul]
        · have hx : q₁ i' j' * A₁.e j' = q₁ i' j' := peirce_mul_e_right A₁ (hq1_mem i' j')
          calc A₁.e i * q₁ i' j' * A₁.e j = A₁.e i * (q₁ i' j' * A₁.e j') * A₁.e j := by rw [hx]
            _ = A₁.e i * q₁ i' j' * (A₁.e j' * A₁.e j) := by simp only [mul_assoc]
            _ = 0 := by rw [A₁.orth j' j (Ne.symm hj), mul_zero]
  -- Symmetric coordinate functional for `A₂` in basis `q₂`.
  have hcoord2_ex : ∀ (b : A₂.carrier) (i j : Fin A₂.n), ∃ c : k,
      A₂.e i * b * A₂.e j = c • q₂ i j ∧ (A₂.cartanMatrix j i = 0 → c = 0) := fun b i j => by
    have hmem : A₂.e i * b * A₂.e j ∈ A₂.peirce i j := by
      change A₂.e i * (A₂.e i * b * A₂.e j) * A₂.e j = A₂.e i * b * A₂.e j
      simp only [mul_assoc, A₂.idem]; rw [← mul_assoc (A₂.e i) (A₂.e i), A₂.idem]
    by_cases h1 : A₂.cartanMatrix j i = 1
    · obtain ⟨c, hc⟩ := exists_smul_of_mem_peirce A₂ (hq2_mem i j) (hq2_ne i j h1) hmem
      exact ⟨c, hc, fun h0 => by omega⟩
    · have h0 : A₂.e i * b * A₂.e j = 0 := by
        by_contra hne; exact h1 ((cartan_eq_one_iff A₂ i j).mpr ⟨_, hmem, hne⟩)
      exact ⟨0, by simp [h0], fun _ => rfl⟩
  choose coord2 hcoord2_eq hcoord2_zero using hcoord2_ex
  let toFun (a : A₁.carrier) : A₂.carrier :=
    ∑ i : Fin A₁.n, ∑ j : Fin A₁.n, coord a i j • q₂ (π i) (π j)
  let invFun (b : A₂.carrier) : A₁.carrier :=
    ∑ i : Fin A₂.n, ∑ j : Fin A₂.n, coord2 b i j • q₁ (π.symm i) (π.symm j)
  have htoFun_q1 : ∀ i j : Fin A₁.n, toFun (q₁ i j) = q₂ (π i) (π j) := fun i j => by
    dsimp only [toFun]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [hcoord_q1]
        by_cases h1 : A₁.cartanMatrix j i = 1
        · simp [h1]
        · have hdim : A₁.cartanMatrix j i ≤ 1 := A₁.cond1 i j
          have h0 : A₁.cartanMatrix j i = 0 := by omega
          have h0' : A₂.cartanMatrix (π j) (π i) = 0 := by rw [hπ, h0]
          simp [h1, hq2_zero (π i) (π j) h0']
      · intro j' _ hj'; rw [hcoord_q1, if_neg (by tauto), zero_smul]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => ?_
      rw [hcoord_q1, if_neg (by tauto), zero_smul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have htoFun_add : ∀ a b, toFun (a + b) = toFun a + toFun b := fun a b => by
    simp only [toFun, hcoord_add, add_smul, Finset.sum_add_distrib]
  have htoFun_smul : ∀ (c : k) a, toFun (c • a) = c • toFun a := fun c a => by
    simp only [toFun, hcoord_smul, mul_smul, Finset.smul_sum]
  have htoFun_zero : toFun 0 = 0 := by
    simp only [toFun]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have : coord 0 i j = 0 := hcoord_uniq 0 i j 0 (by simp) (fun _ => rfl)
    simp [this]
  have htoFun_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → A₁.carrier),
      toFun (∑ x ∈ s, f x) = ∑ x ∈ s, toFun (f x) := by
    intro ι s f
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty, htoFun_zero]
    | cons x s hx ih => rw [Finset.sum_cons, htoFun_add, ih, Finset.sum_cons]
  have htoFun_mul : ∀ a b : A₁.carrier, toFun (a * b) = toFun a * toFun b := fun a b => by
    have ha : a = ∑ i : Fin A₁.n, ∑ j : Fin A₁.n, coord a i j • q₁ i j := by
      conv_lhs => rw [decomp_sum A₁ a]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcoord_eq a i j
    have hb : b = ∑ i' : Fin A₁.n, ∑ j' : Fin A₁.n, coord b i' j' • q₁ i' j' := by
      conv_lhs => rw [decomp_sum A₁ b]
      exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => hcoord_eq b i' j'
    conv_lhs => rw [ha, hb]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    simp_rw [htoFun_sum, htoFun_smul]
    simp_rw [toFun, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    congr 2
    by_cases hji' : j = i'
    · subst hji'
      rw [hq1_mul i j j', hq2_mul (π i) (π j) (π j')]
      simp only [hπ]
      split_ifs with h
      · exact htoFun_q1 i j'
      · exact htoFun_zero
    · rw [peirce_mul_zero_of_ne A₁ hji' (hq1_mem i j) (hq1_mem i' j'),
        peirce_mul_zero_of_ne A₂ (fun h => hji' (π.injective h)) (hq2_mem (π i) (π j))
          (hq2_mem (π i') (π j'))]
      exact htoFun_zero
  have htoFun_one : toFun 1 = 1 := by
    have h1 : (1 : A₁.carrier) = ∑ i : Fin A₁.n, q₁ i i := by
      rw [← A₁.sum_eq_one]; exact Finset.sum_congr rfl fun i _ => (hq1_diag i).symm
    rw [h1, htoFun_sum]
    calc ∑ i : Fin A₁.n, toFun (q₁ i i) = ∑ i : Fin A₁.n, q₂ (π i) (π i) :=
          Finset.sum_congr rfl fun i _ => htoFun_q1 i i
      _ = ∑ i : Fin A₁.n, A₂.e (π i) := Finset.sum_congr rfl fun i _ => hq2_diag (π i)
      _ = 1 := (Equiv.sum_comp π A₂.e).trans A₂.sum_eq_one
  refine ⟨{
    toFun := toFun
    invFun := invFun
    map_mul' := htoFun_mul
    map_add' := htoFun_add
    commutes' := fun c => by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, htoFun_smul, htoFun_one]
    left_inv := fun a => by
      have ha : a = ∑ i : Fin A₁.n, ∑ j : Fin A₁.n, coord a i j • q₁ i j := by
        conv_lhs => rw [decomp_sum A₁ a]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcoord_eq a i j
      have hpeirce : ∀ u v : Fin A₂.n,
          A₂.e u * toFun a * A₂.e v = coord a (π.symm u) (π.symm v) • q₂ u v := fun u v => by
        dsimp only [toFun]
        simp only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        rw [Finset.sum_eq_single (π.symm u)]
        · rw [Finset.sum_eq_single (π.symm v)]
          · simp only [Equiv.apply_symm_apply]
            have hm : A₂.e u * q₂ u v * A₂.e v = q₂ u v := hq2_mem u v
            rw [hm]
          · intro j _ hj
            have hne : π j ≠ v := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
            have hx := peirce_mul_e_right A₂ (hq2_mem (π (π.symm u)) (π j))
            have h0 : A₂.e u * q₂ (π (π.symm u)) (π j) * A₂.e v = 0 := by
              calc A₂.e u * q₂ (π (π.symm u)) (π j) * A₂.e v
                  = A₂.e u * (q₂ (π (π.symm u)) (π j) * A₂.e (π j)) * A₂.e v := by rw [hx]
                _ = A₂.e u * q₂ (π (π.symm u)) (π j) * (A₂.e (π j) * A₂.e v) := by
                  simp only [mul_assoc]
                _ = 0 := by rw [A₂.orth (π j) v hne, mul_zero]
            rw [h0, smul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : u ≠ π i := fun h => hi (by rw [h, Equiv.symm_apply_apply])
          have hx := peirce_mul_e_left A₂ (hq2_mem (π i) (π j))
          have h0 : A₂.e u * q₂ (π i) (π j) * A₂.e v = 0 := by
            calc A₂.e u * q₂ (π i) (π j) * A₂.e v
                = A₂.e u * (A₂.e (π i) * q₂ (π i) (π j)) * A₂.e v := by rw [hx]
              _ = (A₂.e u * A₂.e (π i)) * q₂ (π i) (π j) * A₂.e v := by simp only [mul_assoc]
              _ = 0 := by rw [A₂.orth u (π i) hne, zero_mul, zero_mul]
          rw [h0, smul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      dsimp only [invFun]
      rw [← Equiv.sum_comp π (fun u : Fin A₂.n =>
        ∑ v : Fin A₂.n, coord2 (toFun a) u v • q₁ (π.symm u) (π.symm v))]
      conv_rhs => rw [ha]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp π (fun v : Fin A₂.n =>
        coord2 (toFun a) (π i) v • q₁ (π.symm (π i)) (π.symm v))]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Equiv.symm_apply_apply]
      by_cases h1 : A₁.cartanMatrix j i = 1
      · have h1' : A₂.cartanMatrix (π j) (π i) = 1 := by rw [hπ, h1]
        have hc := hcoord2_eq (toFun a) (π i) (π j)
        rw [hpeirce (π i) (π j), Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hc
        rw [(smul_eq_iff A₂ (hq2_ne (π i) (π j) h1')).mp hc.symm]
      · have hdim : A₁.cartanMatrix j i ≤ 1 := A₁.cond1 i j
        rw [hq1_zero i j (by omega), smul_zero, smul_zero]
    right_inv := fun b => by
      have hb : b = ∑ u : Fin A₂.n, ∑ v : Fin A₂.n, coord2 b u v • q₂ u v := by
        conv_lhs => rw [decomp_sum A₂ b]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hcoord2_eq b u v
      dsimp only [invFun]
      simp_rw [htoFun_sum, htoFun_smul, htoFun_q1, Equiv.apply_symm_apply]
      exact hb.symm }⟩

end Helpers

end OMA.P_mo_373131

theorem OMA.solution : type_of% @OMA.S_mo_373131.main := by
  intro k _ A₁ A₂
  exact ⟨fun ⟨Φ⟩ => OMA.P_mo_373131.equivalentCartan_of_algEquiv Φ,
    OMA.P_mo_373131.algEquiv_of_equivalentCartan⟩
