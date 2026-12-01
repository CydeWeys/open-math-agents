import OMAStatements.S_mo_368145

namespace OMA.S_mo_368145.Proof

open Set
open scoped ContDiff

section Counterexample

private abbrev E := EuclideanSpace ℝ (Fin 2)

private noncomputable def fLin : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![-x 1, x 0 - x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> (simp; try ring)
      map_smul' := fun c x => by ext i; fin_cases i <;> (simp; try ring) }

private noncomputable def gLin : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![-x 0 + x 1, -x 0]
      map_add' := fun x y => by ext i; fin_cases i <;> (simp; try ring)
      map_smul' := fun c x => by ext i; fin_cases i <;> (simp; try ring) }

@[simp] private lemma fLin_0 (x : E) : fLin x 0 = -x 1 := by simp [fLin]
@[simp] private lemma fLin_1 (x : E) : fLin x 1 = x 0 - x 1 := by simp [fLin]
@[simp] private lemma gLin_0 (x : E) : gLin x 0 = -x 0 + x 1 := by simp [gLin]
@[simp] private lemma gLin_1 (x : E) : gLin x 1 = -x 0 := by simp [gLin]

private lemma gf_eq (x : E) : gLin (fLin x) = x := by
  ext i; fin_cases i <;> simp

private lemma fg_eq (x : E) : fLin (gLin x) = x := by
  ext i; fin_cases i <;> simp

private def Q (x y : ℝ) : ℝ := x ^ 2 - x * y + y ^ 2

private def inT (x y : ℝ) : Prop :=
  0 < x ∧ 11 * x + 20 * y < 20 ∧ -20 < 9 * x + 20 * y

private def inTbar (x y : ℝ) : Prop :=
  0 ≤ x ∧ 11 * x + 20 * y ≤ 20 ∧ -20 ≤ 9 * x + 20 * y

private def U : Set E :=
  {p | Q (p 0) (p 1) < 4 ∨ inT (p 0) (p 1) ∨
    inT (-p 1) (p 0 - p 1) ∨ inT (-p 0 + p 1) (-p 0)}

private def Ubar : Set E :=
  {p | Q (p 0) (p 1) ≤ 4 ∨ inTbar (p 0) (p 1) ∨
    inTbar (-p 1) (p 0 - p 1) ∨ inTbar (-p 0 + p 1) (-p 0)}

private lemma Q_rot (x y : ℝ) : Q (-y) (x - y) = Q x y := by
  simp only [Q]; ring

private lemma isOpen_inT (a b : E → ℝ) (ha : Continuous a) (hb : Continuous b) :
    IsOpen {p : E | inT (a p) (b p)} := by
  have h1 : IsOpen {p : E | 0 < a p} := isOpen_lt continuous_const ha
  have h2 : IsOpen {p : E | 11 * a p + 20 * b p < 20} :=
    isOpen_lt ((continuous_const.mul ha).add (continuous_const.mul hb)) continuous_const
  have h3 : IsOpen {p : E | -20 < 9 * a p + 20 * b p} :=
    isOpen_lt continuous_const ((continuous_const.mul ha).add (continuous_const.mul hb))
  exact h1.inter (h2.inter h3)

private lemma isOpen_U : IsOpen U := by
  have c0 : Continuous (fun p : E => p 0) := PiLp.continuous_apply 2 _ 0
  have c1 : Continuous (fun p : E => p 1) := PiLp.continuous_apply 2 _ 1
  have hQ : IsOpen {p : E | Q (p 0) (p 1) < 4} :=
    isOpen_lt (((c0.pow 2).sub (c0.mul c1)).add (c1.pow 2)) continuous_const
  have hT0 := isOpen_inT _ _ c0 c1
  have hT1 := isOpen_inT _ _ c1.neg (c0.sub c1)
  have hT2 := isOpen_inT _ _ (c0.neg.add c1) c0.neg
  exact hQ.union (hT0.union (hT1.union hT2))

private lemma isClosed_inTbar (a b : E → ℝ) (ha : Continuous a) (hb : Continuous b) :
    IsClosed {p : E | inTbar (a p) (b p)} := by
  have h1 : IsClosed {p : E | 0 ≤ a p} := isClosed_le continuous_const ha
  have h2 : IsClosed {p : E | 11 * a p + 20 * b p ≤ 20} :=
    isClosed_le ((continuous_const.mul ha).add (continuous_const.mul hb)) continuous_const
  have h3 : IsClosed {p : E | -20 ≤ 9 * a p + 20 * b p} :=
    isClosed_le continuous_const ((continuous_const.mul ha).add (continuous_const.mul hb))
  exact h1.inter (h2.inter h3)

private lemma closure_U_subset : closure U ⊆ Ubar := by
  have c0 : Continuous (fun p : E => p 0) := PiLp.continuous_apply 2 _ 0
  have c1 : Continuous (fun p : E => p 1) := PiLp.continuous_apply 2 _ 1
  have hQ : IsClosed {p : E | Q (p 0) (p 1) ≤ 4} :=
    isClosed_le (((c0.pow 2).sub (c0.mul c1)).add (c1.pow 2)) continuous_const
  have hT0 := isClosed_inTbar _ _ c0 c1
  have hT1 := isClosed_inTbar _ _ c1.neg (c0.sub c1)
  have hT2 := isClosed_inTbar _ _ (c0.neg.add c1) c0.neg
  have hcl : IsClosed Ubar := hQ.union (hT0.union (hT1.union hT2))
  refine closure_minimal ?_ hcl
  intro p hp
  rcases hp with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl h.le
  · exact Or.inr (Or.inl ⟨h1.le, h2.le, h3.le⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1.le, h2.le, h3.le⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1.le, h2.le, h3.le⟩))

private lemma isConnected_U : IsConnected U := by
  let D : Set E := {p | Q (p 0) (p 1) < 4}
  let T0 : Set E := {p | inT (p 0) (p 1)}
  let T1 : Set E := {p | inT (-p 1) (p 0 - p 1)}
  let T2 : Set E := {p | inT (-p 0 + p 1) (-p 0)}
  have convex_comb_lt : ∀ {u v a b c : ℝ}, u < c → v < c → 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * u + b * v < c := by
    intro u v a b c hu hv ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have h1 : a * u < a * c := mul_lt_mul_of_pos_left hu ha'
      have h2 : b * v ≤ b * c := mul_le_mul_of_nonneg_left hv.le hb
      have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
  have hD_conv : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    change Q (x 0) (x 1) < 4 at hx
    change Q (y 0) (y 1) < 4 at hy
    change Q ((a • x + b • y) 0) ((a • x + b • y) 1) < 4
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : a * Q (x 0) (x 1) + b * Q (y 0) (y 1) -
        Q (a * x 0 + b * y 0) (a * x 1 + b * y 1) =
        a * b * Q (x 0 - y 0) (x 1 - y 1) := by
      simp only [Q]
      have h1 : a = 1 - b := by linarith
      rw [h1]; ring
    have hQnn : 0 ≤ Q (x 0 - y 0) (x 1 - y 1) := by
      simp only [Q]; nlinarith [sq_nonneg (x 0 - y 0 - (x 1 - y 1)),
        sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    have hmul : a * Q (x 0) (x 1) + b * Q (y 0) (y 1) < 4 :=
      convex_comb_lt hx hy ha hb hab
    nlinarith [mul_nonneg (mul_nonneg ha hb) hQnn]
  have hT0_conv : Convex ℝ T0 := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1, hx2, hx3⟩
    rcases hy with ⟨hy1, hy2, hy3⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · linarith [convex_comb_lt (by linarith : -x 0 < 0) (by linarith : -y 0 < 0) ha hb hab]
    · have := convex_comb_lt hx2 hy2 ha hb hab; linarith
    · have := convex_comb_lt (by linarith : -(9 * x 0 + 20 * x 1) < 20)
        (by linarith : -(9 * y 0 + 20 * y 1) < 20) ha hb hab; linarith
  have hT1_conv : Convex ℝ T1 := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1, hx2, hx3⟩
    rcases hy with ⟨hy1, hy2, hy3⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · linarith [convex_comb_lt (by linarith : x 1 < 0) (by linarith : y 1 < 0) ha hb hab]
    · have := convex_comb_lt hx2 hy2 ha hb hab; linarith
    · have := convex_comb_lt (by linarith : -(9 * (-x 1) + 20 * (x 0 - x 1)) < 20)
        (by linarith : -(9 * (-y 1) + 20 * (y 0 - y 1)) < 20) ha hb hab; linarith
  have hT2_conv : Convex ℝ T2 := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1, hx2, hx3⟩
    rcases hy with ⟨hy1, hy2, hy3⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · linarith [convex_comb_lt (by linarith : x 0 - x 1 < 0) (by linarith : y 0 - y 1 < 0) ha hb hab]
    · have := convex_comb_lt hx2 hy2 ha hb hab; linarith
    · have := convex_comb_lt (by linarith : -(9 * (-x 0 + x 1) + 20 * (-x 0)) < 20)
        (by linarith : -(9 * (-y 0 + y 1) + 20 * (-y 0)) < 20) ha hb hab; linarith
  let p0 : E := WithLp.toLp 2 ![1, 0]
  have hp0D : p0 ∈ D := by simp [D, Q, p0]
  have hp0T0 : p0 ∈ T0 := by simp [T0, inT, p0]; norm_num
  let p1 : E := WithLp.toLp 2 ![-1, -1]
  have hp1D : p1 ∈ D := by simp [D, Q, p1]
  have hp1T1 : p1 ∈ T1 := by simp [T1, inT, p1]; norm_num
  let p2 : E := WithLp.toLp 2 ![0, 1]
  have hp2D : p2 ∈ D := by simp [D, Q, p2]
  have hp2T2 : p2 ∈ T2 := by simp [T2, inT, p2]; norm_num
  have hDT0 : IsPreconnected (D ∪ T0) :=
    hD_conv.isPreconnected.union' ⟨p0, hp0D, hp0T0⟩ hT0_conv.isPreconnected
  have hDT01 : IsPreconnected (D ∪ T0 ∪ T1) :=
    hDT0.union' ⟨p1, Or.inl hp1D, hp1T1⟩ hT1_conv.isPreconnected
  have hDT012 : IsPreconnected (D ∪ T0 ∪ T1 ∪ T2) :=
    hDT01.union' ⟨p2, Or.inl (Or.inl hp2D), hp2T2⟩ hT2_conv.isPreconnected
  have hU_eq : U = D ∪ T0 ∪ T1 ∪ T2 := by
    ext p; simp only [U, D, T0, T1, T2, mem_union, mem_ofPred_eq, or_assoc]
  refine ⟨⟨p0, ?_⟩, ?_⟩
  · exact Or.inl hp0D
  · rw [hU_eq]; exact hDT012

private lemma Dbar_bound {x y : ℝ} (h : Q x y ≤ 4) : x ^ 2 + y ^ 2 ≤ 8 := by
  simp only [Q] at h
  nlinarith [sq_nonneg (x - y)]

private lemma T0bar_bounds {x y : ℝ} (h : inTbar x y) :
    0 ≤ x ∧ x ≤ 20 ∧ -10 ≤ y ∧ y ≤ 1 := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨h1, by linarith, by linarith, by linarith⟩

private lemma T1bar_bounds {x y : ℝ} (h : inTbar (-y) (x - y)) :
    -30 ≤ x ∧ x ≤ 1 ∧ -20 ≤ y ∧ y ≤ 0 := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma T2bar_bounds {x y : ℝ} (h : inTbar (-x + y) (-x)) :
    -1 ≤ x ∧ x ≤ 10 ∧ -1 ≤ y ∧ y ≤ 30 := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma Ubar_norm_sq_bound {p : E} (hp : p ∈ Ubar) :
    p 0 ^ 2 + p 1 ^ 2 ≤ 1300 := by
  rcases hp with hD | h0 | h1 | h2
  · linarith [Dbar_bound hD]
  · obtain ⟨a, b, c, d⟩ := T0bar_bounds h0; nlinarith
  · obtain ⟨a, b, c, d⟩ := T1bar_bounds h1; nlinarith
  · obtain ⟨a, b, c, d⟩ := T2bar_bounds h2; nlinarith

private lemma isBounded_U : Bornology.IsBounded U := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨40, fun p hp => ?_⟩
  have hU : p ∈ Ubar := closure_U_subset (subset_closure hp)
  have hsq : p 0 ^ 2 + p 1 ^ 2 ≤ 1300 := Ubar_norm_sq_bound hU
  have hnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg p]

private lemma g_eq_ff (x : E) : gLin x = fLin (fLin x) := by
  ext i; fin_cases i <;> simp <;> ring

private lemma mapsTo_f : MapsTo (fLin : E → E) U U := by
  intro p hp
  rcases hp with hD | h0 | h1 | h2
  · left; simpa [Q_rot] using hD
  · right; right; right
    have hA0 : -(fLin p 0) + fLin p 1 = p 0 := by simp only [fLin_0, fLin_1]; ring
    have hA1 : -(fLin p 0) = p 1 := by simp only [fLin_0]; ring
    rwa [hA0, hA1]
  · right; left
    simpa only [fLin_0, fLin_1] using h1
  · right; right; left
    have hA0 : -(fLin p 1) = -p 0 + p 1 := by simp only [fLin_1]; ring
    have hA1 : fLin p 0 - fLin p 1 = -p 0 := by simp only [fLin_0, fLin_1]; ring
    rwa [hA0, hA1]

private lemma mapsTo_g : MapsTo (gLin : E → E) U U := by
  intro p hp
  rw [g_eq_ff]
  exact mapsTo_f (mapsTo_f hp)

private lemma mapsTo_closure_of {φ : E → E} (hφc : Continuous φ) (hφU : MapsTo φ U U) :
    MapsTo φ (closure U) (closure U) :=
  fun _ hx => closure_mono hφU.image_subset (image_closure_subset_closure_image hφc ⟨_, hx, rfl⟩)

private noncomputable def v0 : E := WithLp.toLp 2 ![20, -10]
private noncomputable def v1 : E := WithLp.toLp 2 ![-30, -20]
private noncomputable def v2 : E := WithLp.toLp 2 ![10, 30]

@[simp] private lemma v0_0 : v0 0 = 20 := rfl
@[simp] private lemma v0_1 : v0 1 = -10 := rfl
@[simp] private lemma v1_0 : v1 0 = -30 := rfl
@[simp] private lemma v1_1 : v1 1 = -20 := rfl
@[simp] private lemma v2_0 : v2 0 = 10 := rfl
@[simp] private lemma v2_1 : v2 1 = 30 := rfl

private lemma v0_mem_closure : v0 ∈ closure U := by
  let seq : ℕ → E := fun k => (((k : ℝ) + 1) / ((k : ℝ) + 2)) • v0
  have hseq : ∀ k : ℕ, seq k ∈ U := by
    intro k
    right; left
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have ht0 : 0 < ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
    have ht1 : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hk]; linarith
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [seq, PiLp.smul_apply, smul_eq_mul, v0_0, v0_1]
      nlinarith
  have htend : Filter.Tendsto seq Filter.atTop (nhds v0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + 2)) Filter.atTop (nhds 1) := by
      have : (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + 2)) =
          fun k : ℕ => 1 - 1 / ((k : ℝ) + 2) := by
        ext k
        have hk : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp
        ring
      rw [this]
      simpa [add_assoc, one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
    have hv : (1 : ℝ) • v0 = v0 := one_smul ℝ v0
    rw [← hv]
    exact Filter.Tendsto.smul h1 (tendsto_const_nhds (x := v0))
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hseq)

private lemma v2_eq_f_v0 : v2 = fLin v0 := by
  ext i; fin_cases i; simp; (simp; norm_num)

private lemma v1_eq_g_v0 : v1 = gLin v0 := by
  ext i; fin_cases i; (simp; norm_num); simp

private lemma v1_mem_closure : v1 ∈ closure U := by
  rw [v1_eq_g_v0]
  exact mapsTo_closure_of gLin.continuous mapsTo_g v0_mem_closure

private lemma v2_mem_closure : v2 ∈ closure U := by
  rw [v2_eq_f_v0]
  exact mapsTo_closure_of fLin.continuous mapsTo_f v0_mem_closure

private lemma norm_sq_E (p q : E) : ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_le_4100_aux {p q : E} (hp : p ∈ Ubar) (hq : q ∈ Ubar) :
    (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ 4100 ∧
      ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 4100 →
        (p = v1 ∧ q = v2) ∨ (p = v2 ∧ q = v1)) := by
  have h12 : ∀ a b : E, inTbar (-a 1) (a 0 - a 1) → inTbar (-b 0 + b 1) (-b 0) →
      (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 ≤ 4100 ∧
        ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = 4100 → a = v1 ∧ b = v2) := by
    intro a b ha hb
    obtain ⟨ha0, ha1, ha2, ha3⟩ := T1bar_bounds ha
    obtain ⟨hb0, hb1, hb2, hb3⟩ := T2bar_bounds hb
    have hsq1 : (a 0 - b 0) ^ 2 ≤ 1600 := by nlinarith
    have hsq2 : (a 1 - b 1) ^ 2 ≤ 2500 := by nlinarith
    refine ⟨by linarith, fun heq => ?_⟩
    have hx : a 0 - b 0 = -40 := by nlinarith
    have hy : a 1 - b 1 = -50 := by nlinarith
    have ha_0 : a 0 = -30 := by linarith
    have ha_1 : a 1 = -20 := by linarith
    have hb_0 : b 0 = 10 := by linarith
    have hb_1 : b 1 = 30 := by linarith
    constructor <;> ext i <;> fin_cases i <;> simp [ha_0, ha_1, hb_0, hb_1]
  have hlt : ∀ a b : E, a 0 ^ 2 + a 1 ^ 2 ≤ 1300 → b 0 ^ 2 + b 1 ^ 2 ≤ 500 →
      (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 < 4100 := by
    intro a b ha hb
    have hcs : ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) ≤ 2 * (a 0 ^ 2 + a 1 ^ 2) + 2 * (b 0 ^ 2 + b 1 ^ 2) := by
      nlinarith [sq_nonneg (a 0 + b 0), sq_nonneg (a 1 + b 1)]
    linarith
  rcases hp with hpD | hp0 | hp1 | hp2 <;> rcases hq with hqD | hq0 | hq1 | hq2
  · have := Dbar_bound hpD; have := Dbar_bound hqD
    have : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < 4100 := by nlinarith [sq_nonneg (p 0 + q 0), sq_nonneg (p 1 + q 1)]
    exact ⟨this.le, fun h => by linarith⟩
  · have ha : p 0 ^ 2 + p 1 ^ 2 ≤ 8 := Dbar_bound hpD
    obtain ⟨b1, b2, b3, b4⟩ := T0bar_bounds hq0
    have hb : q 0 ^ 2 + q 1 ^ 2 ≤ 500 := by nlinarith
    have := hlt p q (by linarith) hb
    exact ⟨this.le, fun h => by linarith⟩
  · have ha : p 0 ^ 2 + p 1 ^ 2 ≤ 8 := Dbar_bound hpD
    obtain ⟨b1, b2, b3, b4⟩ := T1bar_bounds hq1
    have hb : q 0 ^ 2 + q 1 ^ 2 ≤ 1300 := by nlinarith
    have := hlt q p hb (by linarith)
    have heq_sym : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by ring
    rw [heq_sym]; exact ⟨this.le, fun h => by linarith⟩
  · have ha : p 0 ^ 2 + p 1 ^ 2 ≤ 8 := Dbar_bound hpD
    obtain ⟨b1, b2, b3, b4⟩ := T2bar_bounds hq2
    have hb : q 0 ^ 2 + q 1 ^ 2 ≤ 1000 := by nlinarith
    have : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < 4100 := by nlinarith [sq_nonneg (p 0 + q 0), sq_nonneg (p 1 + q 1)]
    exact ⟨this.le, fun h => by linarith⟩
  · obtain ⟨a1, a2, a3, a4⟩ := T0bar_bounds hp0
    have ha : p 0 ^ 2 + p 1 ^ 2 ≤ 500 := by nlinarith
    have hb : q 0 ^ 2 + q 1 ^ 2 ≤ 8 := Dbar_bound hqD
    have := hlt q p (by linarith) ha
    have heq_sym : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by ring
    rw [heq_sym]; exact ⟨this.le, fun h => by linarith⟩
  · obtain ⟨a1, a2, a3, a4⟩ := T0bar_bounds hp0
    obtain ⟨b1, b2, b3, b4⟩ := T0bar_bounds hq0
    have : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < 4100 := by nlinarith
    exact ⟨this.le, fun h => by linarith⟩
  · obtain ⟨a1, a2, a3, a4⟩ := T0bar_bounds hp0
    obtain ⟨b1, b2, b3, b4⟩ := T1bar_bounds hq1
    have ha : p 0 ^ 2 + p 1 ^ 2 ≤ 500 := by nlinarith
    have hb : q 0 ^ 2 + q 1 ^ 2 ≤ 1300 := by nlinarith
    have := hlt q p hb ha
    have heq_sym : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by ring
    rw [heq_sym]; exact ⟨this.le, fun h => by linarith⟩
  · obtain ⟨a1, a2, a3, a4⟩ := T0bar_bounds hp0
    obtain ⟨b1, b2, b3, b4⟩ := T2bar_bounds hq2
    have ha : p 0 ^ 2 + p 1 ^ 2 ≤ 500 := by nlinarith
    have hb : q 0 ^ 2 + q 1 ^ 2 ≤ 1000 := by nlinarith
    have : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < 4100 := by nlinarith [sq_nonneg (p 0 + q 0), sq_nonneg (p 1 + q 1)]
    exact ⟨this.le, fun h => by linarith⟩
  · obtain ⟨a1, a2, a3, a4⟩ := T1bar_bounds hp1
    have ha : p 0 ^ 2 + p 1 ^ 2 ≤ 1300 := by nlinarith
    have hb : q 0 ^ 2 + q 1 ^ 2 ≤ 8 := Dbar_bound hqD
    have := hlt p q ha (by linarith)
    exact ⟨this.le, fun h => by linarith⟩
  · obtain ⟨a1, a2, a3, a4⟩ := T1bar_bounds hp1
    obtain ⟨b1, b2, b3, b4⟩ := T0bar_bounds hq0
    have ha : p 0 ^ 2 + p 1 ^ 2 ≤ 1300 := by nlinarith
    have hb : q 0 ^ 2 + q 1 ^ 2 ≤ 500 := by nlinarith
    have := hlt p q ha hb
    exact ⟨this.le, fun h => by linarith⟩
  · obtain ⟨a1, a2, a3, a4⟩ := T1bar_bounds hp1
    obtain ⟨b1, b2, b3, b4⟩ := T1bar_bounds hq1
    have : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < 4100 := by nlinarith
    exact ⟨this.le, fun h => by linarith⟩
  · obtain ⟨h_le, h_eq⟩ := h12 p q hp1 hq2
    exact ⟨h_le, fun h => Or.inl (h_eq h)⟩
  · obtain ⟨a1, a2, a3, a4⟩ := T2bar_bounds hp2
    have ha : p 0 ^ 2 + p 1 ^ 2 ≤ 1000 := by nlinarith
    have hb : q 0 ^ 2 + q 1 ^ 2 ≤ 8 := Dbar_bound hqD
    have : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < 4100 := by nlinarith [sq_nonneg (p 0 + q 0), sq_nonneg (p 1 + q 1)]
    exact ⟨this.le, fun h => by linarith⟩
  · obtain ⟨a1, a2, a3, a4⟩ := T2bar_bounds hp2
    obtain ⟨b1, b2, b3, b4⟩ := T0bar_bounds hq0
    have ha : p 0 ^ 2 + p 1 ^ 2 ≤ 1000 := by nlinarith
    have hb : q 0 ^ 2 + q 1 ^ 2 ≤ 500 := by nlinarith
    have : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < 4100 := by nlinarith [sq_nonneg (p 0 + q 0), sq_nonneg (p 1 + q 1)]
    exact ⟨this.le, fun h => by linarith⟩
  · have heq_sym : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by ring
    obtain ⟨h_le, h_eq⟩ := h12 q p hq1 hp2
    rw [heq_sym]
    exact ⟨h_le, fun h => Or.inr (let ⟨hq', hp'⟩ := h_eq h; ⟨hp', hq'⟩)⟩
  · obtain ⟨a1, a2, a3, a4⟩ := T2bar_bounds hp2
    obtain ⟨b1, b2, b3, b4⟩ := T2bar_bounds hq2
    have : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < 4100 := by nlinarith
    exact ⟨this.le, fun h => by linarith⟩

private lemma isom_U_eq_id (φ : AffineIsometry ℝ E E) (hφ : MapsTo φ U U) :
    ∀ x : E, φ x = x := by
  have hcl : MapsTo φ (closure U) (closure U) := mapsTo_closure_of φ.continuous hφ
  have hφ0 : φ v0 ∈ Ubar := closure_U_subset (hcl v0_mem_closure)
  have hφ1 : φ v1 ∈ Ubar := closure_U_subset (hcl v1_mem_closure)
  have hφ2 : φ v2 ∈ Ubar := closure_U_subset (hcl v2_mem_closure)
  have hd12 : (φ v1 0 - φ v2 0) ^ 2 + (φ v1 1 - φ v2 1) ^ 2 = 4100 := by
    have hd : dist (φ v1) (φ v2) = dist v1 v2 := φ.isometry.dist_eq v1 v2
    have hsq : ‖φ v1 - φ v2‖ ^ 2 = ‖v1 - v2‖ ^ 2 := by
      simpa only [dist_eq_norm] using congrArg (· ^ 2) hd
    rw [norm_sq_E, norm_sq_E] at hsq
    simp only [v1_0, v1_1, v2_0, v2_1] at hsq
    norm_num at hsq
    exact hsq
  have hswap := (dist_sq_le_4100_aux hφ1 hφ2).2 hd12
  have hd01 : (φ v0 0 - φ v1 0) ^ 2 + (φ v0 1 - φ v1 1) ^ 2 = 2600 := by
    have hd : dist (φ v0) (φ v1) = dist v0 v1 := φ.isometry.dist_eq v0 v1
    have hsq : ‖φ v0 - φ v1‖ ^ 2 = ‖v0 - v1‖ ^ 2 := by
      simpa only [dist_eq_norm] using congrArg (· ^ 2) hd
    rw [norm_sq_E, norm_sq_E] at hsq
    simp only [v0_0, v0_1, v1_0, v1_1] at hsq
    norm_num at hsq
    exact hsq
  have hd02 : (φ v0 0 - φ v2 0) ^ 2 + (φ v0 1 - φ v2 1) ^ 2 = 1700 := by
    have hd : dist (φ v0) (φ v2) = dist v0 v2 := φ.isometry.dist_eq v0 v2
    have hsq : ‖φ v0 - φ v2‖ ^ 2 = ‖v0 - v2‖ ^ 2 := by
      simpa only [dist_eq_norm] using congrArg (· ^ 2) hd
    rw [norm_sq_E, norm_sq_E] at hsq
    simp only [v0_0, v0_1, v2_0, v2_1] at hsq
    norm_num at hsq
    exact hsq
  have hfix : φ v0 = v0 ∧ φ v1 = v1 ∧ φ v2 = v2 := by
    rcases hswap with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
    · rw [hv1] at hd01; rw [hv2] at hd02
      simp only [v1_0, v1_1, v2_0, v2_1] at hd01 hd02
      have hlin : 4 * φ v0 0 + 5 * φ v0 1 = 30 := by linarith
      have hw : φ v0 = v0 := by
        rcases hφ0 with hD | h0 | h1 | h2
        · exfalso
          simp only [Q] at hD
          nlinarith [sq_nonneg (20 * φ v0 0 - 10 * φ v0 1), sq_nonneg (φ v0 0), sq_nonneg (φ v0 1)]
        · have hx0 : φ v0 0 = 20 := by linarith [h0.1, h0.2.1, h0.2.2]
          have hy0 : φ v0 1 = -10 := by linarith
          ext i; fin_cases i <;> simp [hx0, hy0]
        · exfalso
          obtain ⟨_, ha2, _, ha4⟩ := T1bar_bounds h1
          linarith
        · exfalso
          obtain ⟨ha1, _, ha3, _⟩ := T2bar_bounds h2
          have hy6 : 199 * φ v0 1 ≤ 1010 := by linarith [h2.1, h2.2.1, h2.2.2]
          nlinarith
      exact ⟨hw, hv1, hv2⟩
    · exfalso
      rw [hv1] at hd01; rw [hv2] at hd02
      simp only [v1_0, v1_1, v2_0, v2_1] at hd01 hd02
      have hlin : 4 * φ v0 0 + 5 * φ v0 1 = -60 := by linarith
      rcases hφ0 with hD | h0 | h1 | h2
      · have := Dbar_bound hD
        nlinarith [sq_nonneg (5 * φ v0 0 - 4 * φ v0 1)]
      · obtain ⟨_, _, hc, _⟩ := T0bar_bounds h0
        linarith [h0.1]
      · obtain ⟨_, hb, hc, hd⟩ := T1bar_bounds h1
        nlinarith
      · obtain ⟨ha, _, hc, _⟩ := T2bar_bounds h2
        linarith
  obtain ⟨hv0, hv1, hv2⟩ := hfix
  have hlin0 : φ.linearIsometry (v0 - v2) = v0 - v2 := by
    have h := φ.map_vsub v0 v2
    simp only [vsub_eq_sub, hv0, hv2] at h
    exact h
  have hlin1 : φ.linearIsometry (v1 - v2) = v1 - v2 := by
    have h := φ.map_vsub v1 v2
    simp only [vsub_eq_sub, hv1, hv2] at h
    exact h
  have he0 : WithLp.toLp 2 ![1, 0] = (5 / 210 : ℝ) • (v0 - v2) + (-4 / 210 : ℝ) • (v1 - v2) := by
    ext i; fin_cases i <;> simp <;> norm_num
  have he1 : WithLp.toLp 2 ![0, 1] = (-4 / 210 : ℝ) • (v0 - v2) + (-1 / 210 : ℝ) • (v1 - v2) := by
    ext i; fin_cases i <;> simp <;> norm_num
  have hl_e0 : φ.linearIsometry (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![1, 0] := by
    rw [he0, map_add, map_smul, map_smul, hlin0, hlin1, ← he0]
  have hl_e1 : φ.linearIsometry (WithLp.toLp 2 ![0, 1]) = WithLp.toLp 2 ![0, 1] := by
    rw [he1, map_add, map_smul, map_smul, hlin0, hlin1, ← he1]
  have hl_id : ∀ y : E, φ.linearIsometry y = y := by
    intro y
    have hy : y = y 0 • WithLp.toLp 2 ![1, 0] + y 1 • WithLp.toLp 2 ![0, 1] := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hy, map_add, map_smul, map_smul, hl_e0, hl_e1, ← hy]
  intro x
  have hsub := φ.map_vsub x v2
  simp only [vsub_eq_sub, hv2, hl_id] at hsub
  calc
    φ x = (φ x - v2) + v2 := (sub_add_cancel _ _).symm
    _ = (x - v2) + v2 := by rw [← hsub]
    _ = x := sub_add_cancel _ _

end Counterexample

private lemma main_proof : type_of% @OMA.S_mo_368145.main := by
  intro h
  let σ₁ : ℝ := (Real.sqrt 5 - 1) / 2
  let σ₂ : ℝ := (Real.sqrt 5 + 1) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt1 : 1 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  obtain ⟨φ₁, φ₂, hφ₁U, hφ₂U, hconj⟩ := h U σ₁ σ₂ fLin gLin
    isOpen_U isConnected_U isBounded_U
    (by dsimp [σ₁]; linarith) (by dsimp [σ₁, σ₂]; linarith) (by dsimp [σ₁, σ₂]; nlinarith)
    mapsTo_f mapsTo_g
    (fun x _ => gf_eq x) (fun x _ => fg_eq x)
    fLin.contDiff.contDiffOn gLin.contDiff.contDiffOn
    (fun x _ => by
      dsimp only
      let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
        fderiv ℝ (fLin : E → E) x (EuclideanSpace.single j (1 : ℝ)) i
      have hA : A = !![(0 : ℝ), -1; 1, -1] := by
        ext i j; fin_cases i <;> fin_cases j <;>
        · simp [A, fLin.fderiv, EuclideanSpace.single]
      change (Matrix.transpose A * A).charpoly = _
      rw [hA]
      have hAtA : (!![(0 : ℝ), -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).transpose *
          !![(0 : ℝ), -1; 1, -1] = !![(1 : ℝ), -1; -1, 2] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp [Matrix.mul_apply, Fin.sum_univ_two]; try norm_num)
      rw [hAtA, Matrix.charpoly_fin_two]
      simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsum : σ₁ ^ 2 + σ₂ ^ 2 = 3 := by dsimp [σ₁, σ₂]; nlinarith
      have hprod : σ₁ ^ 2 * σ₂ ^ 2 = 1 := by dsimp [σ₁, σ₂]; nlinarith
      calc
        Polynomial.X ^ 2 - Polynomial.C (1 + 2 : ℝ) * Polynomial.X + Polynomial.C (1 * 2 - (-1) * (-1) : ℝ)
            = Polynomial.X ^ 2 - Polynomial.C (σ₁ ^ 2 + σ₂ ^ 2) * Polynomial.X + Polynomial.C (σ₁ ^ 2 * σ₂ ^ 2) := by
              rw [hsum, hprod]; norm_num
        _ = (Polynomial.X - Polynomial.C (σ₁ ^ 2)) * (Polynomial.X - Polynomial.C (σ₂ ^ 2)) := by
              simp only [map_add, map_mul]; ring)
  have hp0 : WithLp.toLp 2 ![1, 0] ∈ U := by
    left; simp [Q]
  have hfg := hconj _ hp0
  rw [isom_U_eq_id φ₁ hφ₁U, isom_U_eq_id φ₂ hφ₂U] at hfg
  have h0 := congrArg (fun p : E => p 0) hfg
  simp at h0

end OMA.S_mo_368145.Proof

theorem OMA.solution : type_of% @OMA.S_mo_368145.main :=
  OMA.S_mo_368145.Proof.main_proof