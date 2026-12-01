import OMAStatements.S_mo_430662

namespace OMA.P_mo_430662

noncomputable section

open WeakDual Topology Filter

private structure WSeq where
  ofBCF : BoundedContinuousFunction ℕ ℂ

private theorem WSeq.ext {x y : WSeq} (h : ∀ n, x.ofBCF n = y.ofBCF n) : x = y := by
  cases x
  cases y
  congr 1
  ext n
  exact h n

private noncomputable def weightBCF : BoundedContinuousFunction ℕ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℕ => ((2 : ℂ)⁻¹) ^ n)
    1
    (fun n => by
      simp only [norm_pow, norm_inv, Complex.norm_ofNat]
      exact pow_le_one₀ (by positivity) (by norm_num))

private lemma weightBCF_norm_le : ‖weightBCF‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).mpr fun n => by
    change ‖((2 : ℂ)⁻¹) ^ n‖ ≤ 1
    simp only [norm_pow, norm_inv, Complex.norm_ofNat]
    exact pow_le_one₀ (by positivity) (by norm_num)

private noncomputable instance : NonUnitalNormedCommRing WSeq where
  add x y := ⟨x.ofBCF + y.ofBCF⟩
  zero := ⟨0⟩
  neg x := ⟨-x.ofBCF⟩
  sub x y := ⟨x.ofBCF - y.ofBCF⟩
  nsmul k x := ⟨k • x.ofBCF⟩
  zsmul k x := ⟨k • x.ofBCF⟩
  mul x y := ⟨weightBCF * (x.ofBCF * y.ofBCF)⟩
  norm x := ‖x.ofBCF‖
  dist x y := dist x.ofBCF y.ofBCF
  add_assoc x y z := by apply WSeq.ext; intro n; exact add_assoc (x.ofBCF n) (y.ofBCF n) (z.ofBCF n)
  zero_add x := by apply WSeq.ext; intro n; exact zero_add (x.ofBCF n)
  add_zero x := by apply WSeq.ext; intro n; exact add_zero (x.ofBCF n)
  nsmul_zero x := by apply WSeq.ext; intro n; change (0 : ℕ) • x.ofBCF n = 0; simp
  nsmul_succ k x := by
    apply WSeq.ext; intro n
    change (k + 1) • x.ofBCF n = k • x.ofBCF n + x.ofBCF n
    simp [add_smul]
  zsmul_zero' x := by apply WSeq.ext; intro n; change (0 : ℤ) • x.ofBCF n = 0; simp
  zsmul_succ' k x := by
    apply WSeq.ext; intro n
    change (k.succ : ℤ) • x.ofBCF n = (k : ℤ) • x.ofBCF n + x.ofBCF n
    simp [add_smul]
  zsmul_neg' k x := by
    apply WSeq.ext; intro n
    change (Int.negSucc k) • x.ofBCF n = -(((k + 1 : ℕ) : ℤ) • x.ofBCF n)
    simp [Int.negSucc_eq]
    ring
  neg_add_cancel x := by apply WSeq.ext; intro n; exact neg_add_cancel (x.ofBCF n)
  add_comm x y := by apply WSeq.ext; intro n; exact add_comm (x.ofBCF n) (y.ofBCF n)
  sub_eq_add_neg x y := by apply WSeq.ext; intro n; exact sub_eq_add_neg (x.ofBCF n) (y.ofBCF n)
  left_distrib x y z := by
    apply WSeq.ext; intro n
    change weightBCF n * (x.ofBCF n * (y.ofBCF n + z.ofBCF n)) =
      weightBCF n * (x.ofBCF n * y.ofBCF n) + weightBCF n * (x.ofBCF n * z.ofBCF n)
    ring
  right_distrib x y z := by
    apply WSeq.ext; intro n
    change weightBCF n * ((x.ofBCF n + y.ofBCF n) * z.ofBCF n) =
      weightBCF n * (x.ofBCF n * z.ofBCF n) + weightBCF n * (y.ofBCF n * z.ofBCF n)
    ring
  zero_mul x := by
    apply WSeq.ext; intro n
    change weightBCF n * (0 * x.ofBCF n) = 0
    ring
  mul_zero x := by
    apply WSeq.ext; intro n
    change weightBCF n * (x.ofBCF n * 0) = 0
    ring
  mul_assoc x y z := by
    apply WSeq.ext; intro n
    change weightBCF n * (weightBCF n * (x.ofBCF n * y.ofBCF n) * z.ofBCF n) =
      weightBCF n * (x.ofBCF n * (weightBCF n * (y.ofBCF n * z.ofBCF n)))
    ring
  mul_comm x y := by
    apply WSeq.ext; intro n
    change weightBCF n * (x.ofBCF n * y.ofBCF n) = weightBCF n * (y.ofBCF n * x.ofBCF n)
    ring
  dist_self x := dist_self x.ofBCF
  dist_comm x y := dist_comm x.ofBCF y.ofBCF
  dist_triangle x y z := dist_triangle x.ofBCF y.ofBCF z.ofBCF
  eq_of_dist_eq_zero h := by
    have h' := eq_of_dist_eq_zero h
    apply WSeq.ext; intro n
    exact congrArg (fun f : BoundedContinuousFunction ℕ ℂ => f n) h'
  dist_eq x y := dist_eq_norm_neg_add x.ofBCF y.ofBCF
  norm_mul_le x y := by
    change ‖weightBCF * (x.ofBCF * y.ofBCF)‖ ≤ ‖x.ofBCF‖ * ‖y.ofBCF‖
    calc ‖weightBCF * (x.ofBCF * y.ofBCF)‖
        ≤ ‖weightBCF‖ * ‖x.ofBCF * y.ofBCF‖ := norm_mul_le weightBCF (x.ofBCF * y.ofBCF)
      _ ≤ 1 * (‖x.ofBCF‖ * ‖y.ofBCF‖) :=
          mul_le_mul weightBCF_norm_le (norm_mul_le x.ofBCF y.ofBCF) (norm_nonneg _) zero_le_one
      _ = ‖x.ofBCF‖ * ‖y.ofBCF‖ := one_mul _

private lemma WSeq.mul_ofBCF (x y : WSeq) :
    (x * y).ofBCF = weightBCF * (x.ofBCF * y.ofBCF) := rfl

private lemma WSeq.norm_eq (x : WSeq) : ‖x‖ = ‖x.ofBCF‖ := rfl

private lemma WSeq.sub_ofBCF (x y : WSeq) : (x - y).ofBCF = x.ofBCF - y.ofBCF := rfl

private instance : SMul ℂ WSeq := ⟨fun c x => ⟨c • x.ofBCF⟩⟩

private instance : Module ℂ WSeq where
  one_smul x := by apply WSeq.ext; intro n; exact one_smul ℂ (x.ofBCF n)
  mul_smul a b x := by apply WSeq.ext; intro n; exact mul_smul a b (x.ofBCF n)
  smul_zero a := by apply WSeq.ext; intro n; change a * (0 : ℂ) = 0; simp
  smul_add a x y := by apply WSeq.ext; intro n; exact smul_add a (x.ofBCF n) (y.ofBCF n)
  add_smul a b x := by apply WSeq.ext; intro n; exact add_smul a b (x.ofBCF n)
  zero_smul x := by apply WSeq.ext; intro n; exact zero_smul ℂ (x.ofBCF n)

private noncomputable instance : NormedSpace ℂ WSeq :=
  ⟨fun c x => norm_smul_le c x.ofBCF⟩

private noncomputable instance : CompleteSpace WSeq := by
  let e : WSeq ≃ BoundedContinuousFunction ℕ ℂ := ⟨WSeq.ofBCF, WSeq.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩
  have hiso : Isometry e := fun _ _ => rfl
  exact (completeSpace_congr hiso.isUniformEmbedding).mpr (inferInstance : CompleteSpace (BoundedContinuousFunction ℕ ℂ))

private instance : IsScalarTower ℂ WSeq WSeq where
  smul_assoc c x y := by
    apply WSeq.ext; intro n
    change weightBCF n * ((c * x.ofBCF n) * y.ofBCF n) =
      c * (weightBCF n * (x.ofBCF n * y.ofBCF n))
    ring

private instance : SMulCommClass ℂ WSeq WSeq where
  smul_comm c x y := by
    apply WSeq.ext; intro n
    change c * (weightBCF n * (x.ofBCF n * y.ofBCF n)) =
      weightBCF n * (x.ofBCF n * (c * y.ofBCF n))
    ring

private instance : IsScalarTower ℂ ℂ WSeq where
  smul_assoc a b x := by
    apply WSeq.ext; intro n
    change (a * b) * x.ofBCF n = a * (b * x.ofBCF n)
    ring

private abbrev CounterAlg := WithLp 1 (Unitization ℂ WSeq)

private lemma counterAlg_ext {x y : CounterAlg}
    (hf : (WithLp.ofLp x).fst = (WithLp.ofLp y).fst)
    (hs : ∀ n, (WithLp.ofLp x).snd.ofBCF n = (WithLp.ofLp y).snd.ofBCF n) : x = y := by
  apply (WithLp.equiv 1 (Unitization ℂ WSeq)).injective
  apply Unitization.ext
  · exact hf
  · exact WSeq.ext hs

private lemma counterAlg_norm_one : ‖(1 : CounterAlg)‖ = 1 := by
  rw [WithLp.unitization_norm_def]
  change ‖(1 : ℂ)‖ + ‖(0 : WSeq)‖ = 1
  simp

private def mkInr (y : WSeq) : CounterAlg :=
  WithLp.toLp 1 (y : Unitization ℂ WSeq)

private abbrev sndBCF (x : CounterAlg) : BoundedContinuousFunction ℕ ℂ := (WithLp.ofLp x).snd.ofBCF

private noncomputable def evInftyCLM : CounterAlg →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => (WithLp.ofLp x).fst
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by
      rw [one_mul, WithLp.unitization_norm_def]
      exact le_add_of_nonneg_right (norm_nonneg _))

private noncomputable def evInfty : characterSpace ℂ CounterAlg :=
  ⟨StrongDual.toWeakDual evInftyCLM, by
    refine ⟨?_, fun x y => ?_⟩
    · intro h
      have h1 : (StrongDual.toWeakDual evInftyCLM) 1 = (0 : WeakDual ℂ CounterAlg) 1 :=
        DFunLike.congr_fun h 1
      change (1 : ℂ) = 0 at h1
      exact one_ne_zero h1
    · change (WithLp.ofLp (x * y)).fst = (WithLp.ofLp x).fst * (WithLp.ofLp y).fst
      rw [WithLp.unitization_mul, Unitization.fst_mul]⟩

private noncomputable def evNatCLM (n : ℕ) : CounterAlg →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => (WithLp.ofLp x).fst + ((2 : ℂ)⁻¹ ^ n) * (WithLp.ofLp x).snd.ofBCF n
      map_add' := fun x y => by
        change (WithLp.ofLp x).fst + (WithLp.ofLp y).fst +
          ((2 : ℂ)⁻¹ ^ n) * ((WithLp.ofLp x).snd.ofBCF n + (WithLp.ofLp y).snd.ofBCF n) = _
        ring
      map_smul' := fun c x => by
        change c * (WithLp.ofLp x).fst +
          ((2 : ℂ)⁻¹ ^ n) * (c * (WithLp.ofLp x).snd.ofBCF n) = _
        simp only [RingHom.id_apply, smul_eq_mul]
        ring }
    1
    (fun x => by
      rw [one_mul, WithLp.unitization_norm_def]
      refine (norm_add_le _ _).trans ?_
      gcongr
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
      have hpow : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      calc (2 : ℝ)⁻¹ ^ n * ‖(WithLp.ofLp x).snd.ofBCF n‖
          ≤ 1 * ‖(WithLp.ofLp x).snd.ofBCF‖ :=
            mul_le_mul hpow (BoundedContinuousFunction.norm_coe_le_norm (WithLp.ofLp x).snd.ofBCF n)
              (norm_nonneg _) zero_le_one
        _ = ‖(WithLp.ofLp x).snd‖ := one_mul _)

private noncomputable def evNat (n : ℕ) : characterSpace ℂ CounterAlg :=
  ⟨StrongDual.toWeakDual (evNatCLM n), by
    refine ⟨?_, fun x y => ?_⟩
    · intro h
      have h1 : (StrongDual.toWeakDual (evNatCLM n)) 1 = (0 : WeakDual ℂ CounterAlg) 1 :=
        DFunLike.congr_fun h 1
      change (1 : ℂ) + (2 : ℂ)⁻¹ ^ n * (0 : ℂ) = 0 at h1
      simp at h1
    · change (WithLp.ofLp (x * y)).fst + ((2 : ℂ)⁻¹ ^ n) * (WithLp.ofLp (x * y)).snd.ofBCF n =
        ((WithLp.ofLp x).fst + ((2 : ℂ)⁻¹ ^ n) * (WithLp.ofLp x).snd.ofBCF n) *
        ((WithLp.ofLp y).fst + ((2 : ℂ)⁻¹ ^ n) * (WithLp.ofLp y).snd.ofBCF n)
      rw [WithLp.unitization_mul, Unitization.fst_mul, Unitization.snd_mul]
      have hw : weightBCF n = (2 : ℂ)⁻¹ ^ n := rfl
      change (WithLp.ofLp x).fst * (WithLp.ofLp y).fst +
        (2 : ℂ)⁻¹ ^ n * ((WithLp.ofLp x).fst * (WithLp.ofLp y).snd.ofBCF n +
          (WithLp.ofLp y).fst * (WithLp.ofLp x).snd.ofBCF n +
          weightBCF n * ((WithLp.ofLp x).snd.ofBCF n * (WithLp.ofLp y).snd.ofBCF n)) = _
      rw [hw]
      ring⟩

private lemma evInfty_apply (x : CounterAlg) :
    evInfty x = (WithLp.ofLp x).fst := rfl

private lemma evNat_apply (n : ℕ) (x : CounterAlg) :
    evNat n x = (WithLp.ofLp x).fst + ((2 : ℂ)⁻¹ ^ n) * (WithLp.ofLp x).snd.ofBCF n := rfl

private noncomputable def tElem : CounterAlg :=
  mkInr ⟨BoundedContinuousFunction.const ℕ (1 : ℂ)⟩

private lemma tElem_fst : (WithLp.ofLp tElem).fst = 0 := by simp [tElem, mkInr]

private lemma tElem_snd (n : ℕ) : (WithLp.ofLp tElem).snd.ofBCF n = 1 := by simp [tElem, mkInr]

private noncomputable def eBCF (n : ℕ) : BoundedContinuousFunction ℕ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun m : ℕ => if m = n then (2 : ℂ) ^ n else 0)
    ((2 : ℝ) ^ n)
    (fun m => by
      split_ifs
      · simp
      · simp only [norm_zero]; positivity)

private noncomputable def eElem (n : ℕ) : CounterAlg :=
  mkInr ⟨eBCF n⟩

private lemma eElem_mul_self (n : ℕ) : eElem n * eElem n = eElem n := by
  refine counterAlg_ext ?_ (fun m => ?_)
  · simp [eElem, mkInr, Unitization.fst_mul]
  · rw [WithLp.unitization_mul, Unitization.snd_mul]
    have h0 : (WithLp.ofLp (eElem n)).fst = 0 := rfl
    have hs : (WithLp.ofLp (eElem n)).snd = ⟨eBCF n⟩ := rfl
    rw [h0, hs, zero_smul, zero_add, zero_add]
    change weightBCF m * (eBCF n m * eBCF n m) = eBCF n m
    have hw : weightBCF m = (2 : ℂ)⁻¹ ^ m := rfl
    have he : eBCF n m = if m = n then (2 : ℂ) ^ n else 0 := rfl
    rw [hw, he]
    split_ifs with h
    · subst h
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
    · ring

private lemma eElem_mul_any (n : ℕ) (x : CounterAlg) :
    eElem n * x = (evNat n x) • eElem n := by
  refine counterAlg_ext ?_ (fun m => ?_)
  · simp [eElem, mkInr, Unitization.fst_mul]
  · rw [WithLp.unitization_mul, Unitization.snd_mul]
    have h0 : (WithLp.ofLp (eElem n)).fst = 0 := rfl
    have hs : (WithLp.ofLp (eElem n)).snd = ⟨eBCF n⟩ := rfl
    rw [h0, hs, zero_smul, zero_add]
    have hw : weightBCF m = (2 : ℂ)⁻¹ ^ m := rfl
    have he : eBCF n m = if m = n then (2 : ℂ) ^ n else 0 := rfl
    change (WithLp.ofLp x).fst * eBCF n m +
      weightBCF m * (eBCF n m * (WithLp.ofLp x).snd.ofBCF m) =
      evNat n x * eBCF n m
    rw [hw, he, evNat_apply]
    split_ifs with h
    · subst h
      have hc : (2 : ℂ)⁻¹ ^ m * ((2 : ℂ) ^ m * (WithLp.ofLp x).snd.ofBCF m) =
          (2 : ℂ) ^ m * ((2 : ℂ)⁻¹ ^ m * (WithLp.ofLp x).snd.ofBCF m) := by ring
      rw [hc]
      ring
    · ring

private noncomputable def tailBCF (N : ℕ) : BoundedContinuousFunction ℕ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun m : ℕ => if m < N then (0 : ℂ) else 1)
    1
    (fun m => by split_ifs <;> simp)

private noncomputable def tTail (N : ℕ) : CounterAlg :=
  mkInr ⟨tailBCF N⟩

private lemma tElem_eq_sum_add_tail (N : ℕ) :
    tElem = (∑ n ∈ Finset.range N, ((2 : ℂ)⁻¹ ^ n) • eElem n) + tTail N := by
  have hfst_sum : ∀ (S : Finset ℕ) (g : ℕ → CounterAlg),
      (WithLp.ofLp (∑ n ∈ S, g n)).fst = ∑ n ∈ S, (WithLp.ofLp (g n)).fst := by
    intro S g
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (WithLp.ofLp (g a)).fst + (WithLp.ofLp (∑ n ∈ s, g n)).fst = _
      rw [ih]
  refine counterAlg_ext ?_ (fun m => ?_)
  · change (0 : ℂ) = (WithLp.ofLp (∑ n ∈ Finset.range N, ((2 : ℂ)⁻¹ ^ n) • eElem n)).fst + 0
    rw [hfst_sum]
    have he_fst : ∀ n, (WithLp.ofLp (eElem n)).fst = 0 := fun _ => rfl
    simp [he_fst]
  · have hsum : ∀ (S : Finset ℕ),
        (WithLp.ofLp (∑ n ∈ S, ((2 : ℂ)⁻¹ ^ n) • eElem n)).snd.ofBCF m =
        ∑ n ∈ S, ((2 : ℂ)⁻¹ ^ n) * eBCF n m := by
      intro S
      induction S using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (WithLp.ofLp (((2 : ℂ)⁻¹ ^ a) • eElem a)).snd.ofBCF m +
          (WithLp.ofLp (∑ n ∈ s, ((2 : ℂ)⁻¹ ^ n) • eElem n)).snd.ofBCF m = _
        rw [ih]
        rfl
    change (1 : ℂ) = (WithLp.ofLp (∑ n ∈ Finset.range N, ((2 : ℂ)⁻¹ ^ n) • eElem n)).snd.ofBCF m +
      tailBCF N m
    rw [hsum]
    have hterm : ∀ n, ((2 : ℂ)⁻¹ ^ n) * eBCF n m = if m = n then 1 else 0 := by
      intro n
      have he : eBCF n m = if m = n then (2 : ℂ) ^ n else 0 := rfl
      rw [he]
      split_ifs with h
      · subst h; rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      · ring
    simp_rw [hterm]
    have ht : tailBCF N m = if m < N then 0 else 1 := rfl
    rw [ht]
    by_cases hm : m < N
    · rw [if_pos hm, add_zero, Finset.sum_eq_single m]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro hm'
        exact absurd (Finset.mem_range.mpr hm) hm'
    · rw [if_neg hm, Finset.sum_eq_zero]
      · ring
      · intro b hb
        rw [Finset.mem_range] at hb
        simp [show m ≠ b by omega]

private lemma tTail_sq_norm_le (N : ℕ) :
    ‖tTail N * tTail N‖ ≤ (2 : ℝ)⁻¹ ^ N := by
  rw [WithLp.unitization_norm_def]
  have hfst : (WithLp.ofLp (tTail N * tTail N)).fst = 0 := by
    simp [tTail, mkInr, Unitization.fst_mul]
  rw [hfst, norm_zero, zero_add]
  change ‖(WithLp.ofLp (tTail N * tTail N)).snd.ofBCF‖ ≤ (2 : ℝ)⁻¹ ^ N
  refine (BoundedContinuousFunction.norm_le (pow_nonneg (by norm_num) N)).mpr ?_
  intro m
  change ‖(0 : ℂ) * tailBCF N m + 0 * tailBCF N m + weightBCF m * (tailBCF N m * tailBCF N m)‖ ≤
    (2 : ℝ)⁻¹ ^ N
  have hw : weightBCF m = (2 : ℂ)⁻¹ ^ m := rfl
  have ht : tailBCF N m = if m < N then 0 else 1 := rfl
  rw [hw, ht]
  split_ifs with hm
  · simp only [mul_zero, add_zero, norm_zero]
    positivity
  · simp only [zero_add, mul_one, norm_pow, norm_inv, Complex.norm_ofNat]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_of_not_lt hm)

private lemma character_classify (χ : characterSpace ℂ CounterAlg) :
    χ = evInfty ∨ ∃ n : ℕ, χ = evNat n := by
  by_cases h : ∃ n : ℕ, χ (eElem n) ≠ 0
  · obtain ⟨n, hn⟩ := h
    right
    refine ⟨n, ?_⟩
    have hidem : χ (eElem n) * χ (eElem n) = χ (eElem n) := by
      rw [← map_mul, eElem_mul_self]
    have h1 : χ (eElem n) = 1 := by
      have : χ (eElem n) * (χ (eElem n) - 1) = 0 := by linear_combination hidem
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hn
      · exact sub_eq_zero.mp h0
    ext x
    have hx := congrArg χ (eElem_mul_any n x)
    rw [map_mul, map_smul, h1, one_mul, smul_eq_mul, mul_one] at hx
    exact hx
  · push Not at h
    left
    have ht0 : χ tElem = 0 := by
      have hbound : ∀ N : ℕ, ‖χ tElem‖ ^ 2 ≤ (2 : ℝ)⁻¹ ^ N := by
        intro N
        have hN : χ tElem = χ (tTail N) := by
          have := congrArg χ (tElem_eq_sum_add_tail N)
          simp only [map_add, map_sum, map_smul, h, smul_zero, Finset.sum_const_zero,
            zero_add] at this
          exact this
        calc ‖χ tElem‖ ^ 2
            = ‖χ (tTail N)‖ ^ 2 := by rw [hN]
          _ = ‖χ (tTail N * tTail N)‖ := by rw [map_mul, norm_mul, sq]
          _ ≤ ‖StrongDual.toWeakDual.symm (χ : WeakDual ℂ CounterAlg)‖ * ‖tTail N * tTail N‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖(1 : CounterAlg)‖ * ‖tTail N * tTail N‖ := by
              gcongr
              exact WeakDual.CharacterSpace.norm_le_norm_one χ
          _ ≤ 1 * (2 : ℝ)⁻¹ ^ N := by
              rw [counterAlg_norm_one]
              gcongr
              exact tTail_sq_norm_le N
          _ = (2 : ℝ)⁻¹ ^ N := one_mul _
      have htend : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have hle0 : ‖χ tElem‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound
      have heq0 : ‖χ tElem‖ ^ 2 = 0 := le_antisymm hle0 (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp heq0)
    have hinr : ∀ y : WSeq, χ (mkInr y) = 0 := by
      intro y
      let y2 : WSeq := ⟨y.ofBCF * y.ofBCF⟩
      have hsq : mkInr y * mkInr y = tElem * mkInr y2 := by
        refine counterAlg_ext ?_ (fun m => ?_)
        · simp [WithLp.unitization_mul, mkInr, tElem, Unitization.fst_mul]
        · rw [WithLp.unitization_mul, WithLp.unitization_mul, Unitization.snd_mul, Unitization.snd_mul]
          have h0y : (WithLp.ofLp (mkInr y)).fst = 0 := rfl
          have hsy : (WithLp.ofLp (mkInr y)).snd = y := rfl
          have h0t : (WithLp.ofLp tElem).fst = 0 := rfl
          have hst : (WithLp.ofLp tElem).snd = ⟨BoundedContinuousFunction.const ℕ (1 : ℂ)⟩ := rfl
          have h02 : (WithLp.ofLp (mkInr y2)).fst = 0 := rfl
          have hs2 : (WithLp.ofLp (mkInr y2)).snd = y2 := rfl
          rw [h0y, hsy, h0t, hst, h02, hs2]
          simp only [zero_smul, zero_add, WSeq.mul_ofBCF]
          change weightBCF m * (y.ofBCF m * y.ofBCF m) =
            weightBCF m * (1 * (y.ofBCF m * y.ofBCF m))
          ring
      have h0 : χ (mkInr y) * χ (mkInr y) = 0 := by
        rw [← map_mul, hsq, map_mul, ht0, zero_mul]
      exact mul_self_eq_zero.mp h0
    ext x
    have h1_fst : (WithLp.ofLp (1 : CounterAlg)).fst = 1 := rfl
    have h1_snd : (WithLp.ofLp (1 : CounterAlg)).snd = 0 := rfl
    have hx : x = (WithLp.ofLp x).fst • (1 : CounterAlg) + mkInr (WithLp.ofLp x).snd := by
      refine counterAlg_ext ?_ (fun m => ?_)
      · simp [WithLp.ofLp_add, WithLp.ofLp_smul, mkInr, h1_fst]
      · simp [WithLp.ofLp_add, WithLp.ofLp_smul, mkInr, h1_snd]
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_one, hinr, add_zero, smul_eq_mul, mul_one]
    rfl

private noncomputable def charMap : OnePoint ℕ → characterSpace ℂ CounterAlg
  | OnePoint.infty => evInfty
  | OnePoint.some n => evNat n

private lemma charMap_bijective : Function.Bijective charMap := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    cases a with
    | infty =>
      cases b with
      | infty => rfl
      | coe m =>
        have ht := congrArg (fun φ : characterSpace ℂ CounterAlg => φ tElem) hab
        change evInfty tElem = evNat m tElem at ht
        rw [evInfty_apply, evNat_apply, tElem_fst, tElem_snd] at ht
        have hne : ((2 : ℂ)⁻¹ ^ m) ≠ 0 := pow_ne_zero m (inv_ne_zero (by norm_num))
        exfalso
        simp only [zero_add, mul_one] at ht
        exact hne ht.symm
    | coe n =>
      cases b with
      | infty =>
        have ht := congrArg (fun φ : characterSpace ℂ CounterAlg => φ tElem) hab
        change evNat n tElem = evInfty tElem at ht
        rw [evInfty_apply, evNat_apply, tElem_fst, tElem_snd] at ht
        have hne : ((2 : ℂ)⁻¹ ^ n) ≠ 0 := pow_ne_zero n (inv_ne_zero (by norm_num))
        exfalso
        simp only [zero_add, mul_one] at ht
        exact hne ht
      | coe m =>
        have he := congrArg (fun φ : characterSpace ℂ CounterAlg => φ (eElem n)) hab
        change evNat n (eElem n) = evNat m (eElem n) at he
        rw [evNat_apply, evNat_apply] at he
        have he_n : (WithLp.ofLp (eElem n)).snd.ofBCF n = (2 : ℂ) ^ n := by
          change (if n = n then (2 : ℂ) ^ n else 0) = (2 : ℂ) ^ n
          simp
        have hf0 : (WithLp.ofLp (eElem n)).fst = 0 := rfl
        simp only [hf0, zero_add, he_n] at he
        have h1 : (2 : ℂ)⁻¹ ^ m * (WithLp.ofLp (eElem n)).snd.ofBCF m = 1 := by
          calc (2 : ℂ)⁻¹ ^ m * (WithLp.ofLp (eElem n)).snd.ofBCF m
              = (2 : ℂ)⁻¹ ^ n * (2 : ℂ) ^ n := he.symm
            _ = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
        by_contra hne
        have hnm : n ≠ m := fun h => hne (congrArg _ h)
        have he_m : (WithLp.ofLp (eElem n)).snd.ofBCF m = 0 := by
          change (if m = n then (2 : ℂ) ^ n else 0) = 0
          simp only [if_neg hnm.symm]
        rw [he_m, mul_zero] at h1
        exact zero_ne_one h1
  · intro χ
    rcases character_classify χ with rfl | ⟨n, rfl⟩
    · exact ⟨OnePoint.infty, rfl⟩
    · exact ⟨OnePoint.some n, rfl⟩

private lemma charMap_continuous : Continuous charMap := by
  refine continuous_induced_rng.2 ?_
  refine continuous_induced_rng.2 ?_
  refine continuous_pi fun x => ?_
  change Continuous (fun p : OnePoint ℕ => charMap p x)
  rw [OnePoint.continuous_iff]
  refine ⟨?_, continuous_of_discreteTopology⟩
  refine Tendsto.mono_left ?_ (Filter.coclosedCompact_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
  have hnorm : Tendsto (fun n : ℕ => ‖((2 : ℂ)⁻¹ ^ n) * (WithLp.ofLp x).snd.ofBCF n‖) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n : ℕ => (2 : ℝ)⁻¹ ^ n * ‖(WithLp.ofLp x).snd.ofBCF‖)
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm (WithLp.ofLp x).snd.ofBCF n) (by positivity)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by positivity) (by norm_num)).mul_const ‖(WithLp.ofLp x).snd.ofBCF‖
  have hlim : Tendsto (fun n : ℕ => ((2 : ℂ)⁻¹ ^ n) * (WithLp.ofLp x).snd.ofBCF n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  simpa [charMap, OnePoint.infty, evInfty_apply, evNat_apply] using
    tendsto_const_nhds.add hlim

private noncomputable def charHomeo : OnePoint ℕ ≃ₜ characterSpace ℂ CounterAlg :=
  charMap_continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective charMap charMap_bijective)

private lemma onePoint_nat_clopen_basis :
    TopologicalSpace.IsTopologicalBasis {V : Set (OnePoint ℕ) | IsClopen V} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun V hV => hV.isOpen) ?_
  intro x U hxU hU
  cases x with
  | infty =>
    have hcomp : IsCompact (((↑) : ℕ → OnePoint ℕ) ⁻¹' U)ᶜ :=
      ((OnePoint.isOpen_iff_of_mem hxU).mp hU).2
    have hfin : (((↑) : ℕ → OnePoint ℕ) ⁻¹' U)ᶜ.Finite := hcomp.finite_of_discrete
    obtain ⟨N, hN⟩ := hfin.bddAbove
    let S : Set ℕ := {n : ℕ | n ≤ N}
    have hS_fin : S.Finite := Set.finite_le_nat N
    let V : Set (OnePoint ℕ) := ((↑) '' S)ᶜ
    refine ⟨V, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · exact isClosed_compl_iff.mpr (OnePoint.isOpen_image_coe.mpr (isOpen_discrete _))
      · exact OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_discrete _, hS_fin.isCompact⟩
    · exact OnePoint.infty_mem_opensOfCompl (isClosed_discrete _) hS_fin.isCompact
    · intro p hp
      cases p with
      | infty => exact hxU
      | coe n =>
        by_contra hnU
        have hn_compl : n ∈ (((↑) : ℕ → OnePoint ℕ) ⁻¹' U)ᶜ := hnU
        have hn_le : n ≤ N := hN hn_compl
        exact hp ⟨n, hn_le, rfl⟩
  | coe n =>
    refine ⟨{(n : OnePoint ℕ)}, ?_, Set.mem_singleton _, Set.singleton_subset_iff.mpr hxU⟩
    refine ⟨?_, ?_⟩
    · simp
    · rw [← Set.image_singleton, OnePoint.isOpen_image_coe]
      exact isOpen_discrete _

private lemma counterAlg_semi :
    ∀ x : CounterAlg, (∀ χ : characterSpace ℂ CounterAlg, χ x = 0) → x = 0 := by
  intro x hx
  have hfst : (WithLp.ofLp x).fst = 0 := hx evInfty
  refine counterAlg_ext (by simpa [evInfty_apply] using hfst) (fun n => ?_)
  have h0 : evNat n x = 0 := hx (evNat n)
  rw [evNat_apply, hfst, zero_add] at h0
  have hzero : (WithLp.ofLp x).snd.ofBCF n = 0 :=
    (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n (inv_ne_zero (by norm_num)))
  exact hzero

private lemma counterAlg_basis :
    TopologicalSpace.IsTopologicalBasis {V : Set (characterSpace ℂ CounterAlg) | IsClopen V} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun V hV => hV.isOpen) ?_
  intro χ U hχU hU
  have hU0 : IsOpen (charHomeo ⁻¹' U) := hU.preimage charHomeo.continuous
  obtain ⟨V0, hV0_clopen, hmem0, hsub0⟩ :=
    onePoint_nat_clopen_basis.isOpen_iff.mp hU0 (charHomeo.symm χ) (by simpa using hχU)
  refine ⟨charHomeo.symm ⁻¹' V0, hV0_clopen.preimage charHomeo.symm.continuous,
    by simpa using hmem0, ?_⟩
  intro ψ hψ
  have := hsub0 hψ
  simpa using this

private lemma hy2_norm_gt (b0 : CounterAlg) (hb0 : ‖tElem - b0‖ < 1 / 2) (n : ℕ) :
    1 / 2 < ‖sndBCF b0 n‖ := by
  have hcoe := BoundedContinuousFunction.norm_coe_le_norm (sndBCF (tElem - b0)) n
  have hsnd : ‖sndBCF (tElem - b0)‖ < 1 / 2 :=
    calc ‖sndBCF (tElem - b0)‖
        = ‖(WithLp.ofLp (tElem - b0)).snd‖ := (WSeq.norm_eq _).symm
      _ ≤ ‖(WithLp.ofLp (tElem - b0)).fst‖ +
          ‖(WithLp.ofLp (tElem - b0)).snd‖ := le_add_of_nonneg_left (norm_nonneg _)
      _ = ‖tElem - b0‖ := (WithLp.unitization_norm_def _).symm
      _ < 1 / 2 := hb0
  have hsub_lt : ‖sndBCF (tElem - b0) n‖ < 1 / 2 := hcoe.trans_lt hsnd
  have hdiff : sndBCF (tElem - b0) n = 1 - sndBCF b0 n := by
    change ((WithLp.ofLp tElem).snd - (WithLp.ofLp b0).snd).ofBCF n = 1 - sndBCF b0 n
    rw [WSeq.sub_ofBCF, BoundedContinuousFunction.sub_apply, tElem_snd]
  rw [hdiff] at hsub_lt
  have htri : (1 : ℝ) - ‖sndBCF b0 n‖ ≤ ‖1 - sndBCF b0 n‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (sndBCF b0 n)
  linarith

private lemma counterAlg_core (a0 b0 : CounterAlg)
    (hb0 : ‖tElem - b0‖ < 1 / 2)
    (heq : tElem * tElem = a0 * b0)
    (hb0_fst : (WithLp.ofLp b0).fst = 0)
    (ha0_fst : (WithLp.ofLp a0).fst ≠ 0) :
    False := by
  have hy2_norm : ∀ n : ℕ, 1 / 2 < ‖sndBCF b0 n‖ :=
    hy2_norm_gt b0 hb0
  have hc_pos : 0 < ‖(WithLp.ofLp a0).fst‖ := norm_pos_iff.mpr ha0_fst
  have hy1_pos : 0 < ‖sndBCF a0‖ + 1 := by positivity
  have htend : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp htend (‖(WithLp.ofLp a0).fst‖ / 4)
    (div_pos hc_pos (by norm_num))
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp htend
    ((‖(WithLp.ofLp a0).fst‖ / 2) / (‖sndBCF a0‖ + 1))
    (div_pos (div_pos hc_pos (by norm_num)) hy1_pos)
  let n := max N1 N2
  have hn_pow1 : (2 : ℝ)⁻¹ ^ n < ‖(WithLp.ofLp a0).fst‖ / 4 := by
    have h := hN1 n (le_max_left N1 N2)
    simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (by positivity) n)] using h
  have hM1 : (2 : ℝ)⁻¹ ^ n <
      (‖(WithLp.ofLp a0).fst‖ / 2) / (‖sndBCF a0‖ + 1) := by
    have h := hN2 n (le_max_right N1 N2)
    simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (by positivity) n)] using h
  have hn_pow2 : (2 : ℝ)⁻¹ ^ n * ‖sndBCF a0‖ < ‖(WithLp.ofLp a0).fst‖ / 2 := by
    have hy1_le : ‖sndBCF a0‖ < ‖sndBCF a0‖ + 1 := lt_add_one _
    calc (2 : ℝ)⁻¹ ^ n * ‖sndBCF a0‖
        ≤ (2 : ℝ)⁻¹ ^ n * (‖sndBCF a0‖ + 1) :=
          mul_le_mul_of_nonneg_left (le_of_lt hy1_le) (by positivity)
      _ < ((‖(WithLp.ofLp a0).fst‖ / 2) / (‖sndBCF a0‖ + 1)) * (‖sndBCF a0‖ + 1) := by
          gcongr
      _ = ‖(WithLp.ofLp a0).fst‖ / 2 := by field_simp
  have hev : ((2 : ℂ)⁻¹ ^ n) * ((2 : ℂ)⁻¹ ^ n) =
      ((WithLp.ofLp a0).fst + (2 : ℂ)⁻¹ ^ n * sndBCF a0 n) * ((2 : ℂ)⁻¹ ^ n * sndBCF b0 n) := by
    have h := congrArg (fun x => evNat n x) heq
    simpa [map_mul, evNat_apply, tElem_fst, tElem_snd, hb0_fst] using h
  have hmul_eq : (2 : ℂ)⁻¹ ^ n =
      ((WithLp.ofLp a0).fst + (2 : ℂ)⁻¹ ^ n * sndBCF a0 n) * sndBCF b0 n := by
    have hne : ((2 : ℂ)⁻¹ ^ n) ≠ 0 := pow_ne_zero n (inv_ne_zero (by norm_num))
    have hev' : ((2 : ℂ)⁻¹ ^ n) * ((2 : ℂ)⁻¹ ^ n) =
        ((2 : ℂ)⁻¹ ^ n) * (((WithLp.ofLp a0).fst + (2 : ℂ)⁻¹ ^ n * sndBCF a0 n) *
          sndBCF b0 n) := by
      linear_combination hev
    exact mul_left_cancel₀ hne hev'
  have hnorm_a : ‖(WithLp.ofLp a0).fst‖ / 2 ≤
      ‖(WithLp.ofLp a0).fst + (2 : ℂ)⁻¹ ^ n * sndBCF a0 n‖ := by
    have htri := norm_sub_norm_le (WithLp.ofLp a0).fst (-((2 : ℂ)⁻¹ ^ n * sndBCF a0 n))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat] at htri
    have hle : (2 : ℝ)⁻¹ ^ n * ‖sndBCF a0 n‖ ≤ (2 : ℝ)⁻¹ ^ n * ‖sndBCF a0‖ :=
      mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm (sndBCF a0) n)
        (by positivity)
    linarith
  have hnorm_rhs : ‖(WithLp.ofLp a0).fst‖ / 4 <
      ‖((WithLp.ofLp a0).fst + (2 : ℂ)⁻¹ ^ n * sndBCF a0 n) * sndBCF b0 n‖ := by
    rw [norm_mul]
    have h12 : 1 / 2 < ‖sndBCF b0 n‖ := hy2_norm n
    calc ‖(WithLp.ofLp a0).fst‖ / 4
        = (‖(WithLp.ofLp a0).fst‖ / 2) * (1 / 2) := by ring
      _ < ‖(WithLp.ofLp a0).fst + (2 : ℂ)⁻¹ ^ n * sndBCF a0 n‖ * ‖sndBCF b0 n‖ := by
          exact mul_lt_mul' hnorm_a h12 (by positivity) (by linarith)
  have hnorm_lhs : ‖(WithLp.ofLp a0).fst‖ / 4 > ‖(2 : ℂ)⁻¹ ^ n‖ := by
    rw [norm_pow, norm_inv, Complex.norm_ofNat]
    exact hn_pow1
  rw [← hmul_eq] at hnorm_rhs
  linarith

end

end OMA.P_mo_430662

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430662.main) := by
  intro hmain
  let instNCR : NormedCommRing OMA.P_mo_430662.CounterAlg :=
    { toNormedRing := WithLp.instUnitizationNormedRing
      mul_comm := fun x y =>
        (WithLp.equiv 1 (Unitization ℂ OMA.P_mo_430662.WSeq)).injective (mul_comm _ _) }
  obtain ⟨a', b', ha', hb', hab, hdisj⟩ := @hmain
    OMA.P_mo_430662.CounterAlg instNCR inferInstance inferInstance
    OMA.P_mo_430662.counterAlg_semi OMA.P_mo_430662.counterAlg_basis
    OMA.P_mo_430662.tElem OMA.P_mo_430662.tElem (1 / 2) (by norm_num)
  let c1 := (WithLp.ofLp a').fst
  let c2 := (WithLp.ofLp b').fst
  have hc_mul : c1 * c2 = 0 := by
    have h0 := congrArg (fun x => OMA.P_mo_430662.evInfty x) hab
    simp only [map_mul, OMA.P_mo_430662.evInfty_apply] at h0
    change 0 * 0 = c1 * c2 at h0
    simpa using h0.symm
  rcases hdisj OMA.P_mo_430662.evInfty with hca | hcb
  · rw [OMA.P_mo_430662.evInfty_apply] at hca
    have hc2 : c2 = 0 := (mul_eq_zero.mp hc_mul).resolve_left hca
    exact OMA.P_mo_430662.counterAlg_core a' b' hb' hab hc2 hca
  · rw [OMA.P_mo_430662.evInfty_apply] at hcb
    have hc1 : c1 = 0 := (mul_eq_zero.mp hc_mul).resolve_right hcb
    exact OMA.P_mo_430662.counterAlg_core b' a' ha' (by rw [hab, mul_comm]) hc1 hcb
