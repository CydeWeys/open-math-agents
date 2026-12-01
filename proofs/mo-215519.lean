import OMAStatements.S_mo_215519

namespace OMA.Proof_mo_215519

open OMA.S_mo_215519

section
variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] (m : M)

abbrev BT := AddMonoidAlgebra (OtherPolynomials R m) ℕ

noncomputable def coeff0 (b : OtherPolynomials R m) : BT R M m :=
  AddMonoidAlgebra.single 0 b

noncomputable def varT : BT R M m :=
  AddMonoidAlgebra.single 1 1

omit [AddCommGroup M] [Module R M] in
lemma coeff_mul_varT_zero (p : BT R M m) :
    (p * varT R M m).coeff 0 = 0 := by
  rw [varT, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single]
  refine Finset.sum_eq_zero fun m₁ _ => ?_
  dsimp only
  rw [Finsupp.sum_single_index (by simp)]
  simp

omit [AddCommGroup M] [Module R M] in
lemma coeff_mul_varT_succ (p : BT R M m) (n : ℕ) :
    (p * varT R M m).coeff (n + 1) = p.coeff n := by
  classical
  rw [varT, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single]
  have h1 : ∀ m₁ ∈ p.coeff.support,
      (Finsupp.single (1 : ℕ) (1 : OtherPolynomials R m)).sum
        (fun m₂ r₂ => if m₁ + m₂ = n + 1 then p.coeff m₁ * r₂ else 0) =
      if m₁ = n then p.coeff n else 0 := by
    intro m₁ _
    rw [Finsupp.sum_single_index (by simp)]
    split_ifs with h₁ h₂ h₂
    · subst h₂; exact mul_one _
    · omega
    · omega
    · rfl
  rw [Finsupp.sum, Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hn).symm

omit [AddCommGroup M] [Module R M] in
lemma coeff_coeff0_zero (b : OtherPolynomials R m) :
    (coeff0 R M m b).coeff 0 = b := by
  simp [coeff0, AddMonoidAlgebra.coeff_single]

omit [AddCommGroup M] [Module R M] in
lemma coeff_coeff0_succ (b : OtherPolynomials R m) (n : ℕ) :
    (coeff0 R M m b).coeff (n + 1) = 0 := by
  simp [coeff0, AddMonoidAlgebra.coeff_single]

noncomputable def divT (p : BT R M m) : BT R M m :=
  ⟨p.coeff.comapDomain (· + 1) (Function.Injective.injOn fun _ _ h => Nat.succ.inj h)⟩

omit [AddCommGroup M] [Module R M] in
lemma coeff_divT (p : BT R M m) (n : ℕ) :
    (divT R M m p).coeff n = p.coeff (n + 1) :=
  rfl

omit [AddCommGroup M] [Module R M] in
lemma varT_mul_divT_add_coeff0 (p : BT R M m) :
    divT R M m p * varT R M m + coeff0 R M m (p.coeff 0) = p := by
  apply AddMonoidAlgebra.ext
  ext k
  cases k with
  | zero =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_varT_zero, coeff_coeff0_zero, zero_add]
  | succ n =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_varT_succ, coeff_coeff0_succ,
      add_zero, coeff_divT]

noncomputable def genPoly (x : M) : BT R M m :=
  coeff0 R M m (generator R m x).1 + varT R M m * coeff0 R M m (generator R m x).2

noncomputable def relPoly (i : RelationIndex R M) : BT R M m :=
  coeff0 R M m (relation R m i).1 + varT R M m * coeff0 R M m (relation R m i).2

inductive Rel : BT R M m → BT R M m → Prop
  | rel (i : RelationIndex R M) : Rel (relPoly R M m i) 0

noncomputable def relCon : RingCon (BT R M m) :=
  ringConGen (Rel R M m)

noncomputable def evalTMonoid : Multiplicative ℕ →* SymmetricAlgebra R M where
  toFun n := SymmetricAlgebra.ι R M m ^ n.toAdd
  map_one' := pow_zero _
  map_mul' a b := by
    change SymmetricAlgebra.ι R M m ^ (a.toAdd + b.toAdd) = _
    exact pow_add _ _ _

noncomputable def evalPoly : BT R M m →ₐ[R] SymmetricAlgebra R M :=
  AddMonoidAlgebra.liftNCAlgHom (evaluate R m) (evalTMonoid R M m) fun _ _ => Commute.all _ _

lemma evalPoly_coeff0 (b : OtherPolynomials R m) :
    evalPoly R M m (coeff0 R M m b) = evaluate R m b := by
  simp [evalPoly, coeff0, AddMonoidAlgebra.liftNCAlgHom, evalTMonoid]

lemma evalPoly_varT :
    evalPoly R M m (varT R M m) = SymmetricAlgebra.ι R M m := by
  simp [evalPoly, varT, AddMonoidAlgebra.liftNCAlgHom, evalTMonoid]

lemma evalPoly_genPoly (x : M) :
    evalPoly R M m (genPoly R M m x) = SymmetricAlgebra.ι R M x := by
  classical
  simp only [genPoly, generator, map_add, map_mul, evalPoly_coeff0, evalPoly_varT]
  split_ifs with h
  · simp [h]
  · simp [evaluate]

omit [AddCommGroup M] [Module R M] in
lemma coeff0_add (a b : OtherPolynomials R m) :
    coeff0 R M m (a + b) = coeff0 R M m a + coeff0 R M m b := by
  simp [coeff0, AddMonoidAlgebra.single_add]

omit [AddCommGroup M] [Module R M] in
lemma coeff0_sub (a b : OtherPolynomials R m) :
    coeff0 R M m (a - b) = coeff0 R M m a - coeff0 R M m b := by
  apply AddMonoidAlgebra.ext
  ext k
  cases k with
  | zero => simp [coeff0, AddMonoidAlgebra.coeff_single]
  | succ n => simp [coeff0, AddMonoidAlgebra.coeff_single]

omit [AddCommGroup M] [Module R M] in
lemma coeff0_mul (a b : OtherPolynomials R m) :
    coeff0 R M m (a * b) = coeff0 R M m a * coeff0 R M m b := by
  simp [coeff0, AddMonoidAlgebra.single_mul_single]

lemma evalPoly_relPoly (i : RelationIndex R M) :
    evalPoly R M m (relPoly R M m i) = 0 := by
  rcases i with ⟨x, y⟩ | ⟨r, x⟩
  · have h : relPoly R M m (.inl (x, y)) =
        genPoly R M m (x + y) - genPoly R M m x - genPoly R M m y := by
      simp only [relPoly, genPoly, relation, Prod.fst_sub, Prod.snd_sub]
      rw [coeff0_sub, coeff0_sub, coeff0_sub, coeff0_sub]
      ring
    rw [h, map_sub, map_sub, evalPoly_genPoly, evalPoly_genPoly, evalPoly_genPoly, map_add]
    ring
  · have h : relPoly R M m (.inr (r, x)) =
        genPoly R M m (r • x) - coeff0 R M m (MvPolynomial.C r) * genPoly R M m x := by
      simp only [relPoly, genPoly, relation, Prod.fst_sub, Prod.snd_sub]
      rw [coeff0_sub, coeff0_sub, coeff0_mul, coeff0_mul]
      ring
    rw [h, map_sub, map_mul, evalPoly_genPoly, evalPoly_genPoly, evalPoly_coeff0]
    have hev : evaluate R m (MvPolynomial.C r) = algebraMap R (SymmetricAlgebra R M) r := by
      simp [evaluate]
    rw [hev, map_smul, Algebra.smul_def, sub_self]

noncomputable instance : CommRing (relCon R M m).Quotient where
  mul_comm := Quotient.ind₂ fun a b => by
    change (RingCon.mkₐ R (relCon R M m)) (a * b) = (RingCon.mkₐ R (relCon R M m)) (b * a)
    rw [mul_comm]

noncomputable def fromQ : (relCon R M m).Quotient →ₐ[R] SymmetricAlgebra R M :=
  RingCon.liftₐEquiv (relCon R M m)
    ⟨evalPoly R M m, RingCon.ringConGen_le.2 fun a b h => by
      rcases h with ⟨i⟩
      simp only [RingCon.ker_apply, RingHom.coe_coe, evalPoly_relPoly, map_zero]⟩

noncomputable def toQMap : M →ₗ[R] (relCon R M m).Quotient where
  toFun x := RingCon.mkₐ R (relCon R M m) (genPoly R M m x)
  map_add' x y := by
    rw [← map_add]
    change (Quotient.mk (relCon R M m).toSetoid _ : (relCon R M m).Quotient) =
      Quotient.mk (relCon R M m).toSetoid _
    rw [Quotient.eq]
    have hrel : relCon R M m (relPoly R M m (.inl (x, y))) 0 :=
      RingCon.le_ringConGen (r := Rel R M m) _ _ (.rel (.inl (x, y)))
    have hgen : genPoly R M m (x + y) =
        genPoly R M m x + genPoly R M m y + relPoly R M m (.inl (x, y)) := by
      simp only [relPoly, genPoly, relation, Prod.fst_sub, Prod.snd_sub]
      rw [coeff0_sub, coeff0_sub, coeff0_sub, coeff0_sub]
      ring
    rw [hgen]
    conv_rhs => rw [← add_zero (genPoly R M m x + genPoly R M m y)]
    exact (relCon R M m).add ((relCon R M m).refl (genPoly R M m x + genPoly R M m y)) hrel
  map_smul' r x := by
    simp only [RingHom.id_apply]
    have hsmul : r • RingCon.mkₐ R (relCon R M m) (genPoly R M m x) =
        RingCon.mkₐ R (relCon R M m) (coeff0 R M m (MvPolynomial.C r) * genPoly R M m x) := by
      rw [Algebra.smul_def, ← AlgHom.commutes (RingCon.mkₐ R (relCon R M m)) r, ← map_mul]
      rfl
    rw [hsmul]
    change (Quotient.mk (relCon R M m).toSetoid _ : (relCon R M m).Quotient) =
      Quotient.mk (relCon R M m).toSetoid _
    rw [Quotient.eq]
    have hrel : relCon R M m (relPoly R M m (.inr (r, x))) 0 :=
      RingCon.le_ringConGen (r := Rel R M m) _ _ (.rel (.inr (r, x)))
    have hgen : genPoly R M m (r • x) =
        coeff0 R M m (MvPolynomial.C r) * genPoly R M m x + relPoly R M m (.inr (r, x)) := by
      simp only [relPoly, genPoly, relation, Prod.fst_sub, Prod.snd_sub]
      rw [coeff0_sub, coeff0_sub, coeff0_mul, coeff0_mul]
      ring
    rw [hgen]
    conv_rhs => rw [← add_zero (coeff0 R M m (MvPolynomial.C r) * genPoly R M m x)]
    exact (relCon R M m).add
      ((relCon R M m).refl (coeff0 R M m (MvPolynomial.C r) * genPoly R M m x)) hrel

noncomputable def toQ : SymmetricAlgebra R M →ₐ[R] (relCon R M m).Quotient :=
  SymmetricAlgebra.lift (toQMap R M m)

lemma fromQ_comp_toQ :
    (fromQ R M m).comp (toQ R M m) = AlgHom.id R (SymmetricAlgebra R M) := by
  apply SymmetricAlgebra.algHom_ext
  ext x
  change (fromQ R M m) (SymmetricAlgebra.lift (toQMap R M m) (SymmetricAlgebra.ι R M x)) =
    SymmetricAlgebra.ι R M x
  rw [SymmetricAlgebra.lift_ι_apply]
  dsimp only [toQMap, fromQ]
  change evalPoly R M m (genPoly R M m x) = SymmetricAlgebra.ι R M x
  exact evalPoly_genPoly R M m x

def inSpan {A : Type*} [CommRing A] {ι : Type*} (v : ι → A) (x : A) : Prop :=
  ∃ (s : Finset ι) (q : ι → A), x = ∑ i ∈ s, q i * v i

lemma inSpan_zero {A : Type*} [CommRing A] {ι : Type*} (v : ι → A) : inSpan v 0 :=
  ⟨∅, fun _ => 0, by simp⟩

lemma inSpan_neg {A : Type*} [CommRing A] {ι : Type*} {v : ι → A} {x : A}
    (hx : inSpan v x) : inSpan v (-x) := by
  rcases hx with ⟨s, q, rfl⟩
  refine ⟨s, fun i => -q i, ?_⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma inSpan_add {A : Type*} [CommRing A] {ι : Type*} {v : ι → A} {x y : A}
    (hx : inSpan v x) (hy : inSpan v y) : inSpan v (x + y) := by
  rcases hx with ⟨s₁, q₁, rfl⟩
  rcases hy with ⟨s₂, q₂, rfl⟩
  classical
  refine ⟨s₁ ∪ s₂, fun i => (if i ∈ s₁ then q₁ i else 0) + (if i ∈ s₂ then q₂ i else 0), ?_⟩
  have h1 : ∑ i ∈ s₁, q₁ i * v i = ∑ i ∈ s₁ ∪ s₂, (if i ∈ s₁ then q₁ i else 0) * v i := by
    rw [← Finset.sum_subset Finset.subset_union_left]
    · refine Finset.sum_congr rfl fun i hi => by simp [hi]
    · intro i _ hi; simp [hi]
  have h2 : ∑ i ∈ s₂, q₂ i * v i = ∑ i ∈ s₁ ∪ s₂, (if i ∈ s₂ then q₂ i else 0) * v i := by
    rw [← Finset.sum_subset Finset.subset_union_right]
    · refine Finset.sum_congr rfl fun i hi => by simp [hi]
    · intro i _ hi; simp [hi]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma inSpan_mul_left {A : Type*} [CommRing A] {ι : Type*} {v : ι → A} (c : A) {x : A}
    (hx : inSpan v x) : inSpan v (c * x) := by
  rcases hx with ⟨s, q, rfl⟩
  refine ⟨s, fun i => c * q i, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma relCon_zero_imp (p : BT R M m) (hp : relCon R M m p 0) :
    ∃ (s : Finset (RelationIndex R M)) (q : RelationIndex R M → BT R M m),
      p = ∑ i ∈ s, q i * relPoly R M m i := by
  let cSpan : RingCon (BT R M m) :=
    { r := fun x y => inSpan (relPoly R M m) (x - y)
      iseqv :=
        { refl := fun x => by rw [sub_self]; exact inSpan_zero (relPoly R M m)
          symm := fun {x y} hxy => by
            rw [show y - x = -(x - y) by ring]
            exact inSpan_neg hxy
          trans := fun {x y z} hxy hyz => by
            rw [show x - z = (x - y) + (y - z) by ring]
            exact inSpan_add hxy hyz }
      add' := fun {x₁ y₁ x₂ y₂} h₁ h₂ => by
        rw [show (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) by ring]
        exact inSpan_add h₁ h₂
      mul' := fun {x₁ y₁ x₂ y₂} h₁ h₂ => by
        rw [show x₁ * x₂ - y₁ * y₂ = x₂ * (x₁ - y₁) + y₁ * (x₂ - y₂) by ring]
        exact inSpan_add (inSpan_mul_left x₂ h₁) (inSpan_mul_left y₁ h₂) }
  have hle : relCon R M m ≤ cSpan := RingCon.ringConGen_le.2 fun a b hab => by
    rcases hab with ⟨i⟩
    refine ⟨{i}, fun _ => 1, ?_⟩
    simp
  have hp_sub : inSpan (relPoly R M m) (p - 0) := hle hp
  rw [sub_zero] at hp_sub
  exact hp_sub

end

end OMA.Proof_mo_215519

theorem OMA.solution : type_of% @OMA.S_mo_215519.main := by
  intro R _ M _ _ m a
  constructor
  · intro ha
    obtain ⟨P, hP⟩ := Quotient.mk_surjective (OMA.Proof_mo_215519.toQ R M m a)
    have hmk : RingCon.mkₐ R (OMA.Proof_mo_215519.relCon R M m) P =
        OMA.Proof_mo_215519.toQ R M m a := hP
    have ha_eq : a = OMA.Proof_mo_215519.evalPoly R M m P := by
      have h1 : (OMA.Proof_mo_215519.fromQ R M m).comp (OMA.Proof_mo_215519.toQ R M m) a =
          AlgHom.id R (SymmetricAlgebra R M) a :=
        DFunLike.congr_fun (OMA.Proof_mo_215519.fromQ_comp_toQ R M m) a
      have h2 : OMA.Proof_mo_215519.fromQ R M m (RingCon.mkₐ R (OMA.Proof_mo_215519.relCon R M m) P) =
          OMA.Proof_mo_215519.evalPoly R M m P := rfl
      rw [← h2, hmk]
      exact h1.symm
    have hm_q : OMA.Proof_mo_215519.toQ R M m (SymmetricAlgebra.ι R M m) =
        RingCon.mkₐ R (OMA.Proof_mo_215519.relCon R M m) (OMA.Proof_mo_215519.varT R M m) := by
      have hgen : OMA.Proof_mo_215519.genPoly R M m m = OMA.Proof_mo_215519.varT R M m := by
        rw [OMA.Proof_mo_215519.genPoly, OMA.S_mo_215519.generator, dif_pos rfl]
        have h0 : OMA.Proof_mo_215519.coeff0 R M m 0 = 0 := AddMonoidAlgebra.single_zero 0
        have h1 : OMA.Proof_mo_215519.coeff0 R M m 1 = 1 := rfl
        rw [h0, h1, zero_add, mul_one]
      dsimp only [OMA.Proof_mo_215519.toQ]
      rw [SymmetricAlgebra.lift_ι_apply]
      change RingCon.mkₐ R (OMA.Proof_mo_215519.relCon R M m) (OMA.Proof_mo_215519.genPoly R M m m) = _
      rw [hgen]
    have hPT_rel : OMA.Proof_mo_215519.relCon R M m (P * OMA.Proof_mo_215519.varT R M m) 0 := by
      rw [← RingCon.eq (OMA.Proof_mo_215519.relCon R M m)]
      change RingCon.mkₐ R (OMA.Proof_mo_215519.relCon R M m) (P * OMA.Proof_mo_215519.varT R M m) =
        RingCon.mkₐ R (OMA.Proof_mo_215519.relCon R M m) 0
      rw [map_mul, map_zero, hmk, ← hm_q, ← map_mul, ha, map_zero]
    obtain ⟨s, q, hPT⟩ := OMA.Proof_mo_215519.relCon_zero_imp R M m _ hPT_rel
    have hb1 : ∑ i ∈ s, (q i).coeff 0 * (OMA.S_mo_215519.relation R m i).1 = 0 := by
      have h0 := congr_arg (fun f : OMA.Proof_mo_215519.BT R M m => f.coeff 0) hPT
      rw [OMA.Proof_mo_215519.coeff_mul_varT_zero] at h0
      have hsum0 : (∑ i ∈ s, q i * OMA.Proof_mo_215519.relPoly R M m i).coeff 0 =
          ∑ i ∈ s, (q i).coeff 0 * (OMA.S_mo_215519.relation R m i).1 := by
        have hlin : ∀ (s' : Finset (OMA.S_mo_215519.RelationIndex R M))
            (g : OMA.S_mo_215519.RelationIndex R M → OMA.Proof_mo_215519.BT R M m),
            (∑ i ∈ s', g i).coeff 0 = ∑ i ∈ s', (g i).coeff 0 := by
          intro s' g
          classical
          induction s' using Finset.induction_on with
          | empty => simp
          | insert i s' hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, AddMonoidAlgebra.coeff_add,
              Finsupp.add_apply, ih]
        rw [hlin]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [OMA.Proof_mo_215519.relPoly, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        have hT0 : (q i * (OMA.Proof_mo_215519.varT R M m *
            OMA.Proof_mo_215519.coeff0 R M m (OMA.S_mo_215519.relation R m i).2)).coeff 0 = 0 := by
          rw [show q i * (OMA.Proof_mo_215519.varT R M m *
              OMA.Proof_mo_215519.coeff0 R M m (OMA.S_mo_215519.relation R m i).2) =
              (q i * OMA.Proof_mo_215519.coeff0 R M m (OMA.S_mo_215519.relation R m i).2) *
                OMA.Proof_mo_215519.varT R M m by ring]
          exact OMA.Proof_mo_215519.coeff_mul_varT_zero _ _ _ _
        have hC0 : (q i * OMA.Proof_mo_215519.coeff0 R M m (OMA.S_mo_215519.relation R m i).1).coeff 0 =
            (q i).coeff 0 * (OMA.S_mo_215519.relation R m i).1 := by
          conv_lhs => rw [← OMA.Proof_mo_215519.varT_mul_divT_add_coeff0 R M m (q i), add_mul]
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          have hT1 : (OMA.Proof_mo_215519.divT R M m (q i) * OMA.Proof_mo_215519.varT R M m *
              OMA.Proof_mo_215519.coeff0 R M m (OMA.S_mo_215519.relation R m i).1).coeff 0 = 0 := by
            rw [show OMA.Proof_mo_215519.divT R M m (q i) * OMA.Proof_mo_215519.varT R M m *
                OMA.Proof_mo_215519.coeff0 R M m (OMA.S_mo_215519.relation R m i).1 =
                (OMA.Proof_mo_215519.divT R M m (q i) *
                  OMA.Proof_mo_215519.coeff0 R M m (OMA.S_mo_215519.relation R m i).1) *
                  OMA.Proof_mo_215519.varT R M m by ring]
            exact OMA.Proof_mo_215519.coeff_mul_varT_zero _ _ _ _
          rw [hT1, zero_add, ← OMA.Proof_mo_215519.coeff0_mul, OMA.Proof_mo_215519.coeff_coeff0_zero]
        rw [hT0, add_zero, hC0]
      rw [hsum0] at h0
      exact h0.symm
    refine ⟨s, fun i => (q i).coeff 0, hb1, ?_⟩
    · have h0_eq :
          OMA.Proof_mo_215519.coeff0 R M m
            (∑ i ∈ s, (q i).coeff 0 * (OMA.S_mo_215519.relation R m i).1) = 0 := by
        rw [hb1]
        simp [OMA.Proof_mo_215519.coeff0]
      have hPT_factor :
          P * OMA.Proof_mo_215519.varT R M m =
            (∑ i ∈ s,
              (OMA.Proof_mo_215519.coeff0 R M m ((q i).coeff 0 * (OMA.S_mo_215519.relation R m i).2) +
                OMA.Proof_mo_215519.divT R M m (q i) * OMA.Proof_mo_215519.relPoly R M m i)) *
              OMA.Proof_mo_215519.varT R M m := by
        rw [hPT]
        calc
          ∑ i ∈ s, q i * OMA.Proof_mo_215519.relPoly R M m i
            = ∑ i ∈ s,
                (OMA.Proof_mo_215519.divT R M m (q i) * OMA.Proof_mo_215519.varT R M m +
                  OMA.Proof_mo_215519.coeff0 R M m ((q i).coeff 0)) *
                  OMA.Proof_mo_215519.relPoly R M m i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [OMA.Proof_mo_215519.varT_mul_divT_add_coeff0]
          _ = ∑ i ∈ s,
                (OMA.Proof_mo_215519.coeff0 R M m ((q i).coeff 0 * (OMA.S_mo_215519.relation R m i).1) +
                  (OMA.Proof_mo_215519.coeff0 R M m ((q i).coeff 0 * (OMA.S_mo_215519.relation R m i).2) +
                    OMA.Proof_mo_215519.divT R M m (q i) * OMA.Proof_mo_215519.relPoly R M m i) *
                    OMA.Proof_mo_215519.varT R M m) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                dsimp only [OMA.Proof_mo_215519.relPoly]
                rw [OMA.Proof_mo_215519.coeff0_mul, OMA.Proof_mo_215519.coeff0_mul]
                ring
          _ = OMA.Proof_mo_215519.coeff0 R M m
                (∑ i ∈ s, (q i).coeff 0 * (OMA.S_mo_215519.relation R m i).1) +
              (∑ i ∈ s,
                (OMA.Proof_mo_215519.coeff0 R M m ((q i).coeff 0 * (OMA.S_mo_215519.relation R m i).2) +
                  OMA.Proof_mo_215519.divT R M m (q i) * OMA.Proof_mo_215519.relPoly R M m i)) *
                OMA.Proof_mo_215519.varT R M m := by
                have hsum_coeff0 :
                    ∀ (s' : Finset (OMA.S_mo_215519.RelationIndex R M))
                      (g : OMA.S_mo_215519.RelationIndex R M → OMA.S_mo_215519.OtherPolynomials R m),
                      ∑ i ∈ s', OMA.Proof_mo_215519.coeff0 R M m (g i) =
                        OMA.Proof_mo_215519.coeff0 R M m (∑ i ∈ s', g i) := by
                  intro s' g
                  classical
                  induction s' using Finset.induction_on with
                  | empty => simp [OMA.Proof_mo_215519.coeff0]
                  | insert i s' hi ih =>
                    rw [Finset.sum_insert hi, Finset.sum_insert hi, OMA.Proof_mo_215519.coeff0_add, ih]
                rw [Finset.sum_add_distrib, Finset.sum_mul, hsum_coeff0]
          _ = (∑ i ∈ s,
                (OMA.Proof_mo_215519.coeff0 R M m ((q i).coeff 0 * (OMA.S_mo_215519.relation R m i).2) +
                  OMA.Proof_mo_215519.divT R M m (q i) * OMA.Proof_mo_215519.relPoly R M m i)) *
                OMA.Proof_mo_215519.varT R M m := by
                rw [h0_eq, zero_add]
      have hP_eq :
          P = ∑ i ∈ s,
            (OMA.Proof_mo_215519.coeff0 R M m ((q i).coeff 0 * (OMA.S_mo_215519.relation R m i).2) +
              OMA.Proof_mo_215519.divT R M m (q i) * OMA.Proof_mo_215519.relPoly R M m i) := by
        apply AddMonoidAlgebra.ext
        refine Finsupp.ext fun n => ?_
        have hn := congr_arg (fun f : OMA.Proof_mo_215519.BT R M m => f.coeff (n + 1)) hPT_factor
        rwa [OMA.Proof_mo_215519.coeff_mul_varT_succ, OMA.Proof_mo_215519.coeff_mul_varT_succ] at hn
      rw [ha_eq, hP_eq, map_sum]
      have hterm : ∀ i, OMA.Proof_mo_215519.evalPoly R M m
          (OMA.Proof_mo_215519.coeff0 R M m ((q i).coeff 0 * (OMA.S_mo_215519.relation R m i).2) +
            OMA.Proof_mo_215519.divT R M m (q i) * OMA.Proof_mo_215519.relPoly R M m i) =
          OMA.S_mo_215519.evaluate R m ((q i).coeff 0 * (OMA.S_mo_215519.relation R m i).2) := by
        intro i
        rw [map_add, map_mul, OMA.Proof_mo_215519.evalPoly_coeff0,
          OMA.Proof_mo_215519.evalPoly_relPoly, mul_zero, add_zero]
      simp_rw [hterm, ← map_sum]
  · rintro ⟨s, b, hb1, rfl⟩
    have hrel_eval : ∀ i,
        OMA.S_mo_215519.evaluate R m (OMA.S_mo_215519.relation R m i).1 +
          OMA.S_mo_215519.evaluate R m (OMA.S_mo_215519.relation R m i).2 *
            SymmetricAlgebra.ι R M m = 0 := by
      intro i
      have h := OMA.Proof_mo_215519.evalPoly_relPoly R M m i
      simpa [OMA.Proof_mo_215519.relPoly, OMA.Proof_mo_215519.evalPoly_coeff0,
        OMA.Proof_mo_215519.evalPoly_varT, mul_comm] using h
    calc
      OMA.S_mo_215519.evaluate R m (∑ i ∈ s, b i * (OMA.S_mo_215519.relation R m i).2) *
          SymmetricAlgebra.ι R M m
        = ∑ i ∈ s, OMA.S_mo_215519.evaluate R m (b i) *
            (OMA.S_mo_215519.evaluate R m (OMA.S_mo_215519.relation R m i).2 *
              SymmetricAlgebra.ι R M m) := by
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, mul_assoc]
      _ = ∑ i ∈ s, OMA.S_mo_215519.evaluate R m (b i) *
            (- OMA.S_mo_215519.evaluate R m (OMA.S_mo_215519.relation R m i).1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [eq_neg_of_add_eq_zero_right (hrel_eval i)]
      _ = - OMA.S_mo_215519.evaluate R m (∑ i ∈ s, b i * (OMA.S_mo_215519.relation R m i).1) := by
            rw [map_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, mul_neg]
      _ = 0 := by rw [hb1, map_zero, neg_zero]
