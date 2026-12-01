import OMAStatements.S_mo_187168
import Mathlib

open OMA.S_mo_187168 MeasureTheory
open scoped InnerProductSpace ENNReal NNReal

private noncomputable def μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private instance : IsFiniteMeasure μ := by
  dsimp [μ]
  infer_instance

private def AllLp (f : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable f μ ∧ ∀ p : ℕ, Integrable (fun t => ‖f t‖ ^ p) μ

private lemma allLp_zero : AllLp (fun _ => 0) := by
  refine ⟨aestronglyMeasurable_zero, fun p => ?_⟩
  by_cases hp : p = 0
  · subst hp; simp
  · simp [hp]

private lemma allLp_of_bounded {f : ℝ → ℂ} (hm : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : ∀ᵐ t ∂μ, ‖f t‖ ≤ C) : AllLp f := by
  refine ⟨hm, fun p => ?_⟩
  refine Integrable.mono' (integrable_const ((max C 0) ^ p)) (hm.norm.pow p) ?_
  filter_upwards [hC] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (ht.trans (le_max_left _ _)) p

private lemma allLp_add {f g : ℝ → ℂ} (hf : AllLp f) (hg : AllLp g) :
    AllLp (fun t => f t + g t) := by
  refine ⟨hf.1.add hg.1, fun p => ?_⟩
  have hint : Integrable (fun t => (2 : ℝ) ^ p * (‖f t‖ ^ p + ‖g t‖ ^ p)) μ :=
    ((hf.2 p).add (hg.2 p)).const_mul _
  refine Integrable.mono' hint ((hf.1.add hg.1).norm.pow p) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have hle : ‖f t + g t‖ ≤ 2 * max ‖f t‖ ‖g t‖ := by
    have h1 := norm_add_le (f t) (g t)
    have h2 : ‖f t‖ ≤ max ‖f t‖ ‖g t‖ := le_max_left _ _
    have h3 : ‖g t‖ ≤ max ‖f t‖ ‖g t‖ := le_max_right _ _
    linarith
  calc
    ‖f t + g t‖ ^ p ≤ (2 * max ‖f t‖ ‖g t‖) ^ p :=
      pow_le_pow_left₀ (norm_nonneg _) hle p
    _ = 2 ^ p * (max ‖f t‖ ‖g t‖) ^ p := mul_pow _ _ _
    _ ≤ 2 ^ p * (‖f t‖ ^ p + ‖g t‖ ^ p) := by
      gcongr
      rcases le_total ‖f t‖ ‖g t‖ with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg (f t)) p]
      · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg (g t)) p]

private lemma allLp_smul (c : ℂ) {f : ℝ → ℂ} (hf : AllLp f) :
    AllLp (fun t => c * f t) := by
  refine ⟨hf.1.const_mul c, fun p => ?_⟩
  simpa [norm_mul, mul_pow] using (hf.2 p).const_mul (‖c‖ ^ p)

private lemma allLp_mul {f g : ℝ → ℂ} (hf : AllLp f) (hg : AllLp g) :
    AllLp (fun t => f t * g t) := by
  refine ⟨hf.1.mul hg.1, fun p => ?_⟩
  have hint : Integrable (fun t => ‖f t‖ ^ (2 * p) + ‖g t‖ ^ (2 * p)) μ :=
    (hf.2 (2 * p)).add (hg.2 (2 * p))
  refine Integrable.mono' hint ((hf.1.mul hg.1).norm.pow p) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), norm_mul, mul_pow]
  have hsq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b ≤ a ^ 2 + b ^ 2 := fun a b ha hb => by
    nlinarith [sq_nonneg (a - b), mul_nonneg ha hb]
  simpa [two_mul, pow_add, ← sq] using
    hsq (‖f t‖ ^ p) (‖g t‖ ^ p) (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)

private lemma allLp_star {f : ℝ → ℂ} (hf : AllLp f) :
    AllLp (fun t => star (f t)) := by
  refine ⟨hf.1.star, fun p => ?_⟩
  simpa [norm_star] using hf.2 p

private lemma allLp_memLp2 {f : ℝ → ℂ} (hf : AllLp f) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf.1).mpr (hf.2 2)

private noncomputable def V₀ : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := { f : Lp ℂ 2 μ | ∀ p : ℕ, Integrable (fun t => ‖f t‖ ^ p) μ }
  zero_mem' p := by
    refine (allLp_zero.2 p).congr ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with t ht
    rw [ht]; simp
  add_mem' {f g} hf hg p := by
    have hfg : AllLp (fun t => f t + g t) :=
      allLp_add ⟨(Lp.memLp f).aestronglyMeasurable, hf⟩ ⟨(Lp.memLp g).aestronglyMeasurable, hg⟩
    exact (hfg.2 p).congr (by filter_upwards [Lp.coeFn_add f g] with t ht; rw [ht]; rfl)
  smul_mem' c {f} hf p := by
    have hcf : AllLp (fun t => c * f t) :=
      allLp_smul c ⟨(Lp.memLp f).aestronglyMeasurable, hf⟩
    exact (hcf.2 p).congr (by filter_upwards [Lp.coeFn_smul c f] with t ht; rw [ht]; rfl)

private abbrev V := ↥V₀

private lemma mem_V₀_of_allLp {f : ℝ → ℂ} (hf : AllLp f) :
    (allLp_memLp2 hf).toLp f ∈ V₀ := by
  intro p
  exact (hf.2 p).congr (by filter_upwards [(allLp_memLp2 hf).coeFn_toLp] with t ht; simp [ht])

private structure A where
  val : V

private lemma A.ext {a b : A} (h : (a.val.1 : ℝ → ℂ) =ᵐ[μ] b.val.1) : a = b := by
  cases a; cases b
  congr 1
  apply Subtype.ext
  exact Lp.ext h

private lemma A.allLp (a : A) : AllLp (a.val.1 : ℝ → ℂ) :=
  ⟨(Lp.memLp a.val.1).aestronglyMeasurable, a.val.2⟩

private noncomputable def ofAllLp {f : ℝ → ℂ} (hf : AllLp f) : A :=
  ⟨⟨(allLp_memLp2 hf).toLp f, mem_V₀_of_allLp hf⟩⟩

private lemma ofAllLp_ae {f : ℝ → ℂ} (hf : AllLp f) :
    ((ofAllLp hf).val.1 : ℝ → ℂ) =ᵐ[μ] f :=
  (allLp_memLp2 hf).coeFn_toLp

private noncomputable instance : Zero A := ⟨⟨0⟩⟩
private noncomputable instance : One A :=
  ⟨ofAllLp (allLp_of_bounded (f := fun _ => (1 : ℂ)) (C := 1)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by norm_num))⟩
private noncomputable instance : Add A := ⟨fun a b => ⟨a.val + b.val⟩⟩
private noncomputable instance : Neg A := ⟨fun a => ⟨-a.val⟩⟩
private noncomputable instance : Sub A := ⟨fun a b => ⟨a.val - b.val⟩⟩
private noncomputable instance : SMul ℕ A := ⟨fun n a => ⟨n • a.val⟩⟩
private noncomputable instance : SMul ℤ A := ⟨fun n a => ⟨n • a.val⟩⟩
private noncomputable instance : SMul ℂ A := ⟨fun c a => ⟨c • a.val⟩⟩
private noncomputable instance : Mul A := ⟨fun a b => ofAllLp (allLp_mul a.allLp b.allLp)⟩
private noncomputable instance : Star A := ⟨fun a => ofAllLp (allLp_star a.allLp)⟩

private lemma val_zero : ((0 : A).val.1 : ℝ → ℂ) =ᵐ[μ] 0 := Lp.coeFn_zero ℂ 2 μ
private lemma val_one : ((1 : A).val.1 : ℝ → ℂ) =ᵐ[μ] fun _ => 1 := ofAllLp_ae _
private lemma val_add (a b : A) : ((a + b).val.1 : ℝ → ℂ) =ᵐ[μ] fun t => a.val.1 t + b.val.1 t :=
  Lp.coeFn_add a.val.1 b.val.1
private lemma val_sub (a b : A) : ((a - b).val.1 : ℝ → ℂ) =ᵐ[μ] fun t => a.val.1 t - b.val.1 t :=
  Lp.coeFn_sub a.val.1 b.val.1
private lemma val_smul (c : ℂ) (a : A) : ((c • a).val.1 : ℝ → ℂ) =ᵐ[μ] fun t => c * a.val.1 t :=
  Lp.coeFn_smul c a.val.1
private lemma val_mul (a b : A) : ((a * b).val.1 : ℝ → ℂ) =ᵐ[μ] fun t => a.val.1 t * b.val.1 t :=
  ofAllLp_ae _
private lemma val_star (a : A) : ((star a).val.1 : ℝ → ℂ) =ᵐ[μ] fun t => star (a.val.1 t) :=
  ofAllLp_ae _

private noncomputable instance : AddCommGroup A :=
  Function.Injective.addCommGroup A.val (fun a b h => by cases a; cases b; congr 1)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private noncomputable instance : NonUnitalCommRing A where
  left_distrib a b c := A.ext <| by
    filter_upwards [val_mul a (b + c), val_add b c, val_add (a * b) (a * c),
      val_mul a b, val_mul a c] with t h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]; ring
  right_distrib a b c := A.ext <| by
    filter_upwards [val_mul (a + b) c, val_add a b, val_add (a * c) (b * c),
      val_mul a c, val_mul b c] with t h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]; ring
  zero_mul a := A.ext <| by
    filter_upwards [val_mul 0 a, val_zero] with t h1 h2
    simp [h1, h2]
  mul_zero a := A.ext <| by
    filter_upwards [val_mul a 0, val_zero] with t h1 h2
    simp [h1, h2]
  mul_assoc a b c := A.ext <| by
    filter_upwards [val_mul (a * b) c, val_mul a b, val_mul a (b * c), val_mul b c]
      with t h1 h2 h3 h4
    rw [h1, h2, h3, h4]; ring
  mul_comm a b := A.ext <| by
    filter_upwards [val_mul a b, val_mul b a] with t h1 h2
    rw [h1, h2]; ring

private noncomputable instance : Module ℂ A where
  one_smul a := A.ext <| by
    filter_upwards [val_smul 1 a] with t h1
    simp [h1]
  mul_smul c d a := A.ext <| by
    filter_upwards [val_smul (c * d) a, val_smul c (d • a), val_smul d a] with t h1 h2 h3
    rw [h1, h2, h3]; ring
  smul_zero c := A.ext <| by
    filter_upwards [val_smul c 0, val_zero] with t h1 h2
    simp [h1, h2]
  smul_add c a b := A.ext <| by
    filter_upwards [val_smul c (a + b), val_add a b, val_add (c • a) (c • b),
      val_smul c a, val_smul c b] with t h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]; ring
  add_smul c d a := A.ext <| by
    filter_upwards [val_smul (c + d) a, val_add (c • a) (d • a),
      val_smul c a, val_smul d a] with t h1 h2 h3 h4
    rw [h1, h2, h3, h4]; ring
  zero_smul a := A.ext <| by
    filter_upwards [val_smul 0 a, val_zero] with t h1 h2
    simp [h1, h2]

private noncomputable instance : IsScalarTower ℂ A A where
  smul_assoc c a b := by
    simp only [smul_eq_mul]
    exact A.ext <| by
      filter_upwards [val_mul (c • a) b, val_smul c a, val_smul c (a * b), val_mul a b]
        with t h1 h2 h3 h4
      rw [h1, h2, h3, h4]; ring

private noncomputable instance : SMulCommClass ℂ A A where
  smul_comm c a b := by
    simp only [smul_eq_mul]
    exact A.ext <| by
      filter_upwards [val_mul a (c • b), val_smul c b, val_smul c (a * b), val_mul a b]
        with t h1 h2 h3 h4
      rw [h1, h2, h3, h4]; ring

private noncomputable instance : StarRing A where
  star_involutive a := A.ext <| by
    filter_upwards [val_star (star a), val_star a] with t h1 h2
    simp [h1, h2]
  star_mul a b := A.ext <| by
    filter_upwards [val_star (a * b), val_mul a b, val_mul (star b) (star a),
      val_star a, val_star b] with t h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, star_mul]
  star_add a b := A.ext <| by
    filter_upwards [val_star (a + b), val_add a b, val_add (star a) (star b),
      val_star a, val_star b] with t h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, star_add]

private noncomputable instance : StarModule ℂ A where
  star_smul c a := A.ext <| by
    filter_upwards [val_star (c • a), val_smul c a, val_smul (star c) (star a), val_star a]
      with t h1 h2 h3 h4
    rw [h1, h2, h3, h4, star_mul']

private lemma one_mul_A (a : A) : 1 * a = a := A.ext <| by
  filter_upwards [val_mul 1 a, val_one] with t h1 h2
  simp [h1, h2]

private lemma mul_one_A (a : A) : a * 1 = a := A.ext <| by
  filter_upwards [val_mul a 1, val_one] with t h1 h2
  simp [h1, h2]

private lemma mk_val (a : A) : (⟨a.val⟩ : A) = a := by cases a; rfl

private noncomputable def π : A →ₙₐ[ℂ] Module.End ℂ V where
  toFun a :=
    { toFun := fun v => (a * ⟨v⟩).val
      map_add' := fun v w => by
        show (a * ⟨v + w⟩).val = (a * ⟨v⟩).val + (a * ⟨w⟩).val
        exact congrArg A.val (mul_add a ⟨v⟩ ⟨w⟩)
      map_smul' := fun c v => by
        show (a * ⟨c • v⟩).val = c • (a * ⟨v⟩).val
        exact congrArg A.val (mul_smul_comm c a ⟨v⟩) }
  map_zero' := by
    apply LinearMap.ext; intro v
    show ((0 : A) * ⟨v⟩).val = (0 : A).val
    exact congrArg A.val (zero_mul (⟨v⟩ : A))
  map_add' a b := by
    apply LinearMap.ext; intro v
    show ((a + b) * ⟨v⟩).val = (a * ⟨v⟩ + b * ⟨v⟩).val
    exact congrArg A.val (add_mul a b ⟨v⟩)
  map_mul' a b := by
    apply LinearMap.ext; intro v
    show ((a * b) * ⟨v⟩).val = (a * ⟨(b * ⟨v⟩).val⟩).val
    rw [mk_val, mul_assoc]
  map_smul' c a := by
    apply LinearMap.ext; intro v
    show ((c • a) * ⟨v⟩).val = (c • (a * ⟨v⟩)).val
    exact congrArg A.val (smul_mul_assoc c a ⟨v⟩)

private lemma π_ne_zero : π ≠ 0 := by
  intro h0
  have h1 := congrFun (congrArg DFunLike.coe (DFunLike.congr_fun h0 1)) (1 : A).val
  have heq : (1 : A).val = 0 := by
    simpa [π, one_mul_A] using h1
  have hval : ((1 : A).val.1 : ℝ → ℂ) =ᵐ[μ] (0 : ℝ → ℂ) := by
    have hz : ((0 : V).1 : ℝ → ℂ) =ᵐ[μ] (0 : ℝ → ℂ) := Lp.coeFn_zero ℂ 2 μ
    rwa [← heq] at hz
  have hae : (fun _ : ℝ => (1 : ℂ)) =ᵐ[μ] (0 : ℝ → ℂ) := val_one.symm.trans hval
  have hzero : μ Set.univ = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae
    rw [← hae]
    congr 1
    ext t
    simp
  have hpos : μ Set.univ = 1 := by
    dsimp [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  rw [hpos] at hzero
  exact one_ne_zero hzero

private lemma π_adj (a : A) (v w : V) : ⟪π a v, w⟫_ℂ = ⟪v, π (star a) w⟫_ℂ := by
  change ⟪(a * ⟨v⟩).val.1, w.1⟫_ℂ = ⟪v.1, (star a * ⟨w⟩).val.1⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [val_mul a ⟨v⟩, val_mul (star a) ⟨w⟩, val_star a] with t h1 h2 h3
  rw [h1, h2, h3, RCLike.inner_apply, RCLike.inner_apply]
  change w.1 t * star (a.val.1 t * v.1 t) = (star (a.val.1 t) * w.1 t) * star (v.1 t)
  rw [star_mul]
  ring

private def Ir (r : ℝ) (k : ℕ) : Set ℝ :=
  {t : ℝ | (1 / 2 : ℝ) ^ (k + 1) ≤ |t - r| ∧ |t - r| < (1 / 2 : ℝ) ^ k}

private lemma measurableSet_Ir (r : ℝ) (k : ℕ) : MeasurableSet (Ir r k) := by
  have hc : Measurable (fun t : ℝ => |t - r|) :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
  exact (measurableSet_le measurable_const hc).inter (measurableSet_lt hc measurable_const)

private lemma Ir_disjoint (r : ℝ) {j k : ℕ} (h : j ≠ k) : Disjoint (Ir r j) (Ir r k) := by
  rw [Set.disjoint_left]
  intro t ht1 ht2
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (j + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
    linarith [ht1.1, ht2.2]
  · have hpow : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
    linarith [ht1.2, ht2.1]

private lemma Ir_subset_Ioo (r : ℝ) (k : ℕ) :
    Ir r k ⊆ Set.Ioo (r - (1 / 2 : ℝ) ^ k) (r + (1 / 2 : ℝ) ^ k) := by
  intro t ht
  have := abs_lt.mp ht.2
  exact ⟨by linarith, by linarith⟩

private lemma exists_Ir_of_lt {r t : ℝ} {N : ℕ} (h0 : t ≠ r) (hlt : |t - r| < (1 / 2 : ℝ) ^ N) :
    ∃ k ≥ N, t ∈ Ir r k := by
  have hpos : 0 < |t - r| := abs_pos.mpr (sub_ne_zero.mpr h0)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
  have hex : ∃ m, (1 / 2 : ℝ) ^ m ≤ |t - r| := ⟨m, hm.le⟩
  classical
  let m₀ := Nat.find hex
  have hm₀ : (1 / 2 : ℝ) ^ m₀ ≤ |t - r| := Nat.find_spec hex
  have hm₀_gt : N < m₀ := by
    by_contra! hle
    have hpow : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ m₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    linarith
  have hmin : ¬ (1 / 2 : ℝ) ^ (m₀ - 1) ≤ |t - r| :=
    Nat.find_min hex (Nat.sub_lt (by omega) zero_lt_one)
  refine ⟨m₀ - 1, by omega, ?_, ?_⟩
  · rwa [Nat.sub_add_cancel (by omega)]
  · exact lt_of_not_ge hmin

private noncomputable def uEnnreal (r : ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, (Ir r k).indicator (fun _ => (k : ℝ≥0∞)) t

private noncomputable def uFunc (r : ℝ) (t : ℝ) : ℂ :=
  ((uEnnreal r t).toReal : ℂ)

private lemma uFunc_eq_on_Ir {r t : ℝ} {k : ℕ} (ht : t ∈ Ir r k) :
    uFunc r t = (k : ℂ) := by
  have htsum : uEnnreal r t = (k : ℝ≥0∞) := by
    dsimp [uEnnreal]
    rw [tsum_eq_single k]
    · simp [ht]
    · intro j hj
      have hdisj : t ∉ Ir r j := (Set.disjoint_left.mp (Ir_disjoint r hj.symm)) ht
      simp [hdisj]
  simp [uFunc, htsum]

private lemma uFunc_measurable (r : ℝ) : Measurable (uFunc r) :=
  Complex.continuous_ofReal.measurable.comp
    (Measurable.tsum fun k =>
      measurable_const.indicator (measurableSet_Ir r k)).ennreal_toReal

private lemma uFunc_allLp (r : ℝ) : AllLp (uFunc r) := by
  have hm : AEStronglyMeasurable (uFunc r) μ := (uFunc_measurable r).aestronglyMeasurable
  refine ⟨hm, fun p => ?_⟩
  by_cases hp : p = 0
  · subst hp
    simp
  have hlt : ∫⁻ t, (‖uFunc r t‖₊ : ℝ≥0∞) ^ p ∂μ < ⊤ := by
    have heq : (fun t => (‖uFunc r t‖₊ : ℝ≥0∞) ^ p) =
        fun t => ∑' k : ℕ, (Ir r k).indicator (fun _ => ((k : ℝ≥0∞) ^ p)) t := by
      ext t
      by_cases hex : ∃ k : ℕ, t ∈ Ir r k
      · obtain ⟨k, hk⟩ := hex
        rw [uFunc_eq_on_Ir hk, tsum_eq_single k]
        · have hnn : (‖(k : ℂ)‖₊ : ℝ≥0∞) = (k : ℝ≥0∞) := by
            have : (‖(k : ℂ)‖₊ : ℝ≥0) = (k : ℝ≥0) := by
              rw [← NNReal.coe_inj]
              simp
            rw [this, ENNReal.coe_natCast]
          rw [hnn]
          simp [hk]
        · intro j hj
          have hdisj : t ∉ Ir r j := (Set.disjoint_left.mp (Ir_disjoint r hj.symm)) hk
          simp [hdisj]
      · push Not at hex
        have hu0 : uEnnreal r t = 0 := by
          dsimp [uEnnreal]
          rw [ENNReal.tsum_eq_zero]
          intro k
          simp [hex k]
        have hf0 : uFunc r t = 0 := by simp [uFunc, hu0]
        rw [hf0, nnnorm_zero, ENNReal.coe_zero, zero_pow hp]
        symm
        rw [ENNReal.tsum_eq_zero]
        intro k
        simp [hex k]
    rw [heq, lintegral_tsum fun k => (measurable_const.indicator (measurableSet_Ir r k)).aemeasurable]
    have hsum_le : (∑' k : ℕ, ∫⁻ t, (Ir r k).indicator (fun _ => (k : ℝ≥0∞) ^ p) t ∂μ) ≤
        ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ p * (2 * (1 / 2 : ℝ) ^ k)) := by
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [lintegral_indicator (measurableSet_Ir r k), setLIntegral_const]
      have hμ : μ (Ir r k) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by
        calc
          μ (Ir r k) ≤ volume (Ir r k) := Measure.restrict_le_self _
          _ ≤ volume (Set.Ioo (r - (1 / 2 : ℝ) ^ k) (r + (1 / 2 : ℝ) ^ k)) :=
                measure_mono (Ir_subset_Ioo r k)
          _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by
                rw [Real.volume_Ioo]
                congr 1
                ring
      calc
        (k : ℝ≥0∞) ^ p * μ (Ir r k)
            ≤ (k : ℝ≥0∞) ^ p * ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by gcongr
        _ = ENNReal.ofReal ((k : ℝ) ^ p) * ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by
              simp [ENNReal.ofReal_pow]
        _ = ENNReal.ofReal ((k : ℝ) ^ p * (2 * (1 / 2 : ℝ) ^ k)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
    refine lt_of_le_of_lt hsum_le ?_
    have hs : Summable (fun k : ℕ => (k : ℝ) ^ p * (2 * (1 / 2 : ℝ) ^ k)) := by
      have hbase : Summable (fun k : ℕ => (k : ℝ) ^ p * (1 / 2 : ℝ) ^ k) :=
        summable_pow_mul_geometric_of_norm_lt_one p (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
      simpa [mul_left_comm, mul_comm, mul_assoc] using hbase.mul_right 2
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  refine ⟨(hm.norm.pow p), ?_⟩
  dsimp [HasFiniteIntegral]
  convert hlt using 1
  congr 1
  ext t
  simp [enorm, ← ENNReal.coe_pow]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187168.main) := by
  intro H
  obtain ⟨φ, hφ_ne⟩ := H A V π π_ne_zero π_adj
  have hφ1 : φ 1 = 1 := by
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.mp (show φ ≠ 0 from hφ_ne)
    change φ a ≠ 0 at ha
    have hmul : φ a = φ a * φ 1 := by
      calc
        φ a = φ (a * 1) := by rw [mul_one_A]
        _ = φ a * φ 1 := map_mul φ a 1
    exact mul_left_cancel₀ ha (by simpa [mul_one] using hmul.symm)
  have hφ_smul1 : ∀ c : ℂ, φ (c • (1 : A)) = c := fun c => by
    rw [map_smul, hφ1, smul_eq_mul, mul_one]
  let xFunc : ℝ → ℂ := fun t => (t : ℂ)
  have hx_allLp : AllLp xFunc := by
    refine allLp_of_bounded Complex.continuous_ofReal.aestronglyMeasurable (C := 1) ?_
    dsimp [μ]
    rw [ae_restrict_iff' measurableSet_Icc]
    refine ae_of_all _ fun t ht => ?_
    simp only [xFunc, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  let x : A := ofAllLp hx_allLp
  have hx_star : star x = x := A.ext <| by
    filter_upwards [val_star x, ofAllLp_ae hx_allLp] with t h1 h2
    rw [h1, h2]
    simp [xFunc]
  let c : ℂ := φ x
  have hc_star : star c = c := by
    dsimp [c]
    change star (φ x) = φ x
    rw [← map_star, hx_star]
  let r : ℝ := c.re
  have hcr : c = (r : ℂ) := Complex.ext rfl (by
    have him := congrArg Complex.im hc_star
    simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢
    linarith)
  let e_set (N : ℕ) : Set ℝ := {t : ℝ | |t - r| < (1 / 2 : ℝ) ^ N}
  have he_meas (N : ℕ) : MeasurableSet (e_set N) :=
    measurableSet_lt (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
      measurable_const
  let eFunc (N : ℕ) : ℝ → ℂ := (e_set N).indicator (fun _ => 1)
  have he_allLp (N : ℕ) : AllLp (eFunc N) :=
    allLp_of_bounded (aestronglyMeasurable_const.indicator (he_meas N)) (C := 1)
      (ae_of_all _ fun t => by
        dsimp [eFunc]
        by_cases h : t ∈ e_set N <;> simp [h])
  let hFunc (N : ℕ) : ℝ → ℂ := (e_set N)ᶜ.indicator (fun t => ((t : ℂ) - c)⁻¹)
  have hh_allLp (N : ℕ) : AllLp (hFunc N) := by
    have hm : AEStronglyMeasurable (hFunc N) μ :=
      ((Complex.continuous_ofReal.measurable.sub measurable_const).inv.indicator
        (he_meas N).compl).aestronglyMeasurable
    refine allLp_of_bounded hm (C := (2 : ℝ) ^ N) (ae_of_all _ fun t => ?_)
    dsimp [hFunc]
    by_cases ht : t ∈ (e_set N)ᶜ
    · rw [Set.indicator_of_mem ht, norm_inv]
      have hge : (1 / 2 : ℝ) ^ N ≤ |t - r| := not_lt.mp ht
      have hnorm : ‖(t : ℂ) - c‖ = |t - r| := by
        rw [hcr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm]
      have hpos : 0 < (1 / 2 : ℝ) ^ N := by positivity
      calc
        |t - r|⁻¹ ≤ ((1 / 2 : ℝ) ^ N)⁻¹ := inv_anti₀ hpos hge
        _ = (2 : ℝ) ^ N := by rw [one_div, inv_pow, inv_inv]
    · rw [Set.indicator_of_notMem ht, norm_zero]
      positivity
  have hφ_e (N : ℕ) : φ (ofAllLp (he_allLp N)) = 1 := by
    have heq : (1 : A) - ofAllLp (he_allLp N) = (x - c • (1 : A)) * ofAllLp (hh_allLp N) := by
      apply A.ext
      filter_upwards [val_sub (1 : A) (ofAllLp (he_allLp N)), val_one, ofAllLp_ae (he_allLp N),
        val_mul (x - c • (1 : A)) (ofAllLp (hh_allLp N)),
        val_sub x (c • (1 : A)), ofAllLp_ae hx_allLp, val_smul c (1 : A),
        ofAllLp_ae (hh_allLp N)] with t h1 h2 h3 h4 h5 h6 h7 h8
      rw [h1, h2, h3, h4, h5, h6, h7, h2, h8]
      dsimp [eFunc, hFunc, xFunc]
      by_cases ht : t ∈ e_set N
      · have htc : t ∉ (e_set N)ᶜ := fun h => h ht
        simp [ht, htc]
      · have hne : (t : ℂ) - c ≠ 0 := by
          rw [hcr, ← Complex.ofReal_sub]
          intro h0
          have htr : t = r := sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
          apply ht
          simp only [e_set, Set.mem_ofPred_eq, htr, sub_self, abs_zero]
          positivity
        simp [ht, hne]
    have hmap := congrArg φ heq
    rw [map_sub, map_mul, map_sub, hφ1, hφ_smul1] at hmap
    change 1 - φ (ofAllLp (he_allLp N)) = (c - c) * φ (ofAllLp (hh_allLp N)) at hmap
    rw [sub_self, zero_mul, sub_eq_zero] at hmap
    exact hmap.symm
  let u : A := ofAllLp (uFunc_allLp r)
  let w : ℂ := φ u
  obtain ⟨N, hN⟩ := exists_nat_gt (max (‖w‖ + 1) 1)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN
    exact_mod_cast this.le
  have hNw : ‖w‖ + 1 < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  let v_set : Set ℝ := e_set N ∩ ({r} : Set ℝ)ᶜ
  have hv_meas : MeasurableSet v_set := (he_meas N).inter (measurableSet_singleton r).compl
  let vFunc : ℝ → ℂ := v_set.indicator (fun t => (uFunc r t - w)⁻¹)
  have hv_allLp : AllLp vFunc := by
    have hm : AEStronglyMeasurable vFunc μ :=
      (((uFunc_measurable r).sub measurable_const).inv.indicator hv_meas).aestronglyMeasurable
    refine allLp_of_bounded hm (C := 1) (ae_of_all _ fun t => ?_)
    dsimp [vFunc]
    by_cases ht : t ∈ v_set
    · rw [Set.indicator_of_mem ht, norm_inv]
      obtain ⟨k, hkN, htk⟩ := exists_Ir_of_lt ht.2 ht.1
      rw [uFunc_eq_on_Ir htk]
      have hge1 : 1 ≤ ‖(k : ℂ) - w‖ := by
        have hk_real : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
        have htri := norm_sub_norm_le (k : ℂ) w
        rw [Complex.norm_natCast] at htri
        linarith
      exact inv_le_one_of_one_le₀ hge1
    · rw [Set.indicator_of_notMem ht, norm_zero]
      norm_num
  have hne_r : ∀ᵐ t ∂μ, t ≠ r := by
    rw [ae_iff]
    have hsub : {t : ℝ | ¬ t ≠ r} ⊆ ({r} : Set ℝ) := fun t ht => by simpa using ht
    exact measure_mono_null hsub
      (le_antisymm ((Measure.restrict_le_self _).trans_eq Real.volume_singleton) bot_le)
  have heq_v : (u - w • (1 : A)) * ofAllLp hv_allLp = ofAllLp (he_allLp N) := by
    apply A.ext
    filter_upwards [val_mul (u - w • (1 : A)) (ofAllLp hv_allLp), val_sub u (w • (1 : A)),
      ofAllLp_ae (uFunc_allLp r), val_smul w (1 : A), val_one, ofAllLp_ae hv_allLp,
      ofAllLp_ae (he_allLp N), hne_r] with t h1 h2 h3 h4 h5 h6 h7 htr
    rw [h1, h2, h3, h4, h5, h6, h7]
    dsimp [vFunc, eFunc]
    by_cases ht : t ∈ e_set N
    · have htv : t ∈ v_set := ⟨ht, htr⟩
      obtain ⟨k, hkN, htk⟩ := exists_Ir_of_lt htr ht
      have hne0 : uFunc r t - w ≠ 0 := by
        rw [uFunc_eq_on_Ir htk]
        intro h0
        have hk_real : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
        have hnw : ‖(k : ℂ) - w‖ = 0 := by rw [h0, norm_zero]
        have htri := norm_sub_norm_le (k : ℂ) w
        rw [Complex.norm_natCast, hnw] at htri
        linarith
      simp [ht, htv, hne0]
    · have htv : t ∉ v_set := fun h => ht h.1
      simp [ht, htv]
  have hfin := congrArg φ heq_v
  rw [map_mul, map_sub, hφ_smul1, hφ_e] at hfin
  change (w - w) * φ (ofAllLp hv_allLp) = 1 at hfin
  rw [sub_self, zero_mul] at hfin
  exact zero_ne_one hfin
