import OMAStatements.S_mo_301494
import Mathlib

namespace Mo301494Proof

private def IsSorgCont (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y ε : ℝ, 0 < ε → ∃ δ > 0, ∀ x' y' : ℝ,
    x ≤ x' → x' < x + δ → y ≤ y' → y' < y + δ → |f (x', y') - f (x, y)| < ε

private def X0 : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {f | IsSorgCont f}
  zero_mem' := fun _ _ _ hε => ⟨1, one_pos, fun _ _ _ _ _ _ => by simpa using hε⟩
  add_mem' {f g} hf hg x y ε hε := by
    obtain ⟨δ1, hδ1, hf'⟩ := hf x y (ε / 2) (half_pos hε)
    obtain ⟨δ2, hδ2, hg'⟩ := hg x y (ε / 2) (half_pos hε)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x' y' hx1 hx2 hy1 hy2 => ?_⟩
    have h1 := hf' x' y' hx1 (lt_of_lt_of_le hx2 (add_le_add_right (min_le_left _ _) x))
      hy1 (lt_of_lt_of_le hy2 (add_le_add_right (min_le_left _ _) y))
    have h2 := hg' x' y' hx1 (lt_of_lt_of_le hx2 (add_le_add_right (min_le_right _ _) x))
      hy1 (lt_of_lt_of_le hy2 (add_le_add_right (min_le_right _ _) y))
    have htri : |f (x', y') + g (x', y') - (f (x, y) + g (x, y))| ≤
        |f (x', y') - f (x, y)| + |g (x', y') - g (x, y)| := by
      have := abs_add_le (f (x', y') - f (x, y)) (g (x', y') - g (x, y))
      simpa [sub_add_sub_comm] using this
    change |f (x', y') + g (x', y') - (f (x, y) + g (x, y))| < ε
    linarith
  smul_mem' c {f} hf x y ε hε := by
    by_cases hc : c = 0
    · subst hc
      refine ⟨1, one_pos, fun _ _ _ _ _ _ => by simpa using hε⟩
    · have hca : 0 < |c| := abs_pos.mpr hc
      obtain ⟨δ, hδ, hf'⟩ := hf x y (ε / |c|) (div_pos hε hca)
      refine ⟨δ, hδ, fun x' y' hx1 hx2 hy1 hy2 => ?_⟩
      have h1 := hf' x' y' hx1 hx2 hy1 hy2
      change |c * f (x', y') - c * f (x, y)| < ε
      rw [← mul_sub, abs_mul]
      exact (lt_div_iff₀' hca).mp h1

private def B (n : ℕ) : ℤ := (n : ℤ) * ((n : ℤ) + 1)

private def clampB (n : ℕ) (z : ℤ) : ℤ := max (-B n) (min (B n) z)

private lemma clampB_mem (n : ℕ) (z : ℤ) : clampB n z ∈ Set.Icc (-B n) (B n) := by
  have hB : 0 ≤ B n := by unfold B; positivity
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private noncomputable def pt (n : ℕ) (k l : ℤ) : ℝ × ℝ :=
  (((k + 1 : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ), ((l + 1 : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ))

private noncomputable def buildFn (n : ℕ)
    (g : Set.Ico (-B n) (B n) × Set.Ico (-B n) (B n) → Set.Icc (-B n) (B n)) : X0 :=
  ⟨fun p =>
    let kx := ⌊((n + 1 : ℕ) : ℝ) * p.1⌋
    let ky := ⌊((n + 1 : ℕ) : ℝ) * p.2⌋
    if hx : kx ∈ Set.Ico (-B n) (B n) then
      if hy : ky ∈ Set.Ico (-B n) (B n) then
        ((g (⟨kx, hx⟩, ⟨ky, hy⟩)).1 : ℝ) / ((n + 1 : ℕ) : ℝ)
      else 0
    else 0,
  by
    intro x y ε hε
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm : 0 < m := by positivity
    let δx := (((⌊m * x⌋ + 1 : ℤ) : ℝ) - m * x) / m
    let δy := (((⌊m * y⌋ + 1 : ℤ) : ℝ) - m * y) / m
    have hδx : 0 < δx := div_pos (sub_pos.mpr ((Int.lt_floor_add_one _).trans_eq (by push_cast; rfl))) hm
    have hδy : 0 < δy := div_pos (sub_pos.mpr ((Int.lt_floor_add_one _).trans_eq (by push_cast; rfl))) hm
    refine ⟨min δx δy, lt_min hδx hδy, fun x' y' hx1 hx2 hy1 hy2 => ?_⟩
    have hfx : ⌊m * x'⌋ = ⌊m * x⌋ := by
      rw [Int.floor_eq_iff]
      have hx2' : x' < x + δx := lt_of_lt_of_le hx2 (add_le_add_right (min_le_left _ _) x)
      have hlo : (⌊m * x⌋ : ℝ) ≤ m * x' :=
        le_trans (Int.floor_le _) (mul_le_mul_of_nonneg_left hx1 hm.le)
      have hhi : m * x' < (⌊m * x⌋ : ℝ) + 1 := by
        have : m * x' < m * (x + δx) := mul_lt_mul_of_pos_left hx2' hm
        have hcalc : m * (x + δx) = (⌊m * x⌋ : ℝ) + 1 := by
          dsimp [δx]
          field_simp
          push_cast
          ring
        linarith
      exact ⟨hlo, hhi⟩
    have hfy : ⌊m * y'⌋ = ⌊m * y⌋ := by
      rw [Int.floor_eq_iff]
      have hy2' : y' < y + δy := lt_of_lt_of_le hy2 (add_le_add_right (min_le_right _ _) y)
      have hlo : (⌊m * y⌋ : ℝ) ≤ m * y' :=
        le_trans (Int.floor_le _) (mul_le_mul_of_nonneg_left hy1 hm.le)
      have hhi : m * y' < (⌊m * y⌋ : ℝ) + 1 := by
        have : m * y' < m * (y + δy) := mul_lt_mul_of_pos_left hy2' hm
        have hcalc : m * (y + δy) = (⌊m * y⌋ : ℝ) + 1 := by
          dsimp [δy]
          field_simp
          push_cast
          ring
        linarith
      exact ⟨hlo, hhi⟩
    dsimp only
    rw [show ⌊((n + 1 : ℕ) : ℝ) * x'⌋ = ⌊((n + 1 : ℕ) : ℝ) * x⌋ from hfx,
        show ⌊((n + 1 : ℕ) : ℝ) * y'⌋ = ⌊((n + 1 : ℕ) : ℝ) * y⌋ from hfy]
    simpa using hε⟩

private noncomputable def extractFn (n : ℕ) (f : X0) :
    Set.Ico (-B n) (B n) × Set.Ico (-B n) (B n) → Set.Icc (-B n) (B n) :=
  fun ⟨⟨k, _⟩, ⟨l, _⟩⟩ =>
    ⟨clampB n ⌊((n + 1 : ℕ) : ℝ) * f.1 (pt n k l)⌋, clampB_mem n _⟩

private lemma buildFn_apply (n : ℕ)
    (g : Set.Ico (-B n) (B n) × Set.Ico (-B n) (B n) → Set.Icc (-B n) (B n))
    (px py : ℝ)
    (hx : ⌊((n + 1 : ℕ) : ℝ) * px⌋ ∈ Set.Ico (-B n) (B n))
    (hy : ⌊((n + 1 : ℕ) : ℝ) * py⌋ ∈ Set.Ico (-B n) (B n)) :
    (buildFn n g).1 (px, py) = ((g (⟨_, hx⟩, ⟨_, hy⟩)).1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  dsimp [buildFn]
  rw [dif_pos hx, dif_pos hy]

private noncomputable def sorgStep (a : ℝ) : X0 :=
  ⟨fun p => if a ≤ p.1 ∧ -a ≤ p.2 then 1 else 0, by
    intro x y ε hε
    let δx : ℝ := if x < a then a - x else 1
    let δy : ℝ := if y < -a then -a - y else 1
    have hδx : 0 < δx := by dsimp [δx]; split_ifs with h <;> linarith
    have hδy : 0 < δy := by dsimp [δy]; split_ifs with h <;> linarith
    refine ⟨min δx δy, lt_min hδx hδy, fun x' y' hx1 hx2 hy1 hy2 => ?_⟩
    have h1 : a ≤ x' ↔ a ≤ x := by
      by_cases hx : x < a
      · have hx2' : x' < x + δx := lt_of_lt_of_le hx2 (add_le_add_right (min_le_left _ _) x)
        dsimp [δx] at hx2'
        rw [if_pos hx] at hx2'
        constructor <;> intro h <;> linarith
      · push Not at hx
        constructor <;> intro _ <;> linarith
    have h2 : -a ≤ y' ↔ -a ≤ y := by
      by_cases hy : y < -a
      · have hy2' : y' < y + δy := lt_of_lt_of_le hy2 (add_le_add_right (min_le_right _ _) y)
        dsimp [δy] at hy2'
        rw [if_pos hy] at hy2'
        constructor <;> intro h <;> linarith
      · push Not at hy
        constructor <;> intro _ <;> linarith
    simp [h1, h2, hε]⟩

universe u v

private def MyK : Type u := ULift.{u} ℝ

private noncomputable instance : Field MyK.{u} :=
  (Equiv.ulift : MyK.{u} ≃ ℝ).field

private instance : TopologicalSpace MyK.{u} := ⊥

private instance : DiscreteTopology MyK.{u} := ⟨rfl⟩

private instance : IsTopologicalDivisionRing MyK.{u} where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology
  continuous_mul := continuous_of_discreteTopology
  continuousAt_inv₀ _ _ := continuous_of_discreteTopology.continuousAt

private def MyX : Type v := ULift.{v} X0

private noncomputable instance : AddCommGroup MyX.{v} :=
  (Equiv.ulift : MyX.{v} ≃ X0).addCommGroup

private noncomputable instance : SMul MyK.{u} MyX.{v} :=
  ⟨fun c x => ULift.up (c.down • x.down)⟩

private noncomputable instance : Module MyK.{u} MyX.{v} where
  smul := (· • ·)
  one_smul x := ULift.ext _ _ (one_smul ℝ x.down)
  mul_smul c d x := ULift.ext _ _ (mul_smul c.down d.down x.down)
  smul_zero c := ULift.ext _ _ (smul_zero c.down)
  smul_add c x y := ULift.ext _ _ (smul_add c.down x.down y.down)
  add_smul c d x := ULift.ext _ _ (add_smul c.down d.down x.down)
  zero_smul x := ULift.ext _ _ (zero_smul ℝ x.down)

private def myDown (x : MyX.{v}) : X0 := x.down

private instance : TopologicalSpace MyX.{v} :=
  TopologicalSpace.induced myDown inferInstance

private instance : MeasurableSpace MyX.{v} := borel MyX.{v}

private instance : BorelSpace MyX.{v} := ⟨rfl⟩

private lemma myX_inducing : Topology.IsInducing (myDown : MyX.{v} → X0) := ⟨rfl⟩

private instance : IsTopologicalAddGroup MyX.{v} where
  continuous_add := by
    rw [myX_inducing.continuous_iff]
    exact continuous_add.comp (myX_inducing.continuous.prodMap myX_inducing.continuous)
  continuous_neg := by
    rw [myX_inducing.continuous_iff]
    exact continuous_neg.comp myX_inducing.continuous

private instance : ContinuousSMul MyK.{u} MyX.{v} where
  continuous_smul := by
    rw [continuous_prod_of_discrete_left]
    intro c
    rw [myX_inducing.continuous_iff]
    exact (continuous_const_smul c.down).comp myX_inducing.continuous

end Mo301494Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301494.main) := by
  intro hmain
  let φ : ℕ → Mo301494Proof.MyX → Mo301494Proof.MyX := fun n x =>
    ULift.up (Mo301494Proof.buildFn n (Mo301494Proof.extractFn n x.down))
  have hfin : ∀ n, Set.Finite (Set.range (φ n)) := by
    intro n
    have : Finite (Set.Ico (-Mo301494Proof.B n) (Mo301494Proof.B n)) :=
      Set.finite_Ico _ _
    have : Finite (Set.Icc (-Mo301494Proof.B n) (Mo301494Proof.B n)) :=
      Set.finite_Icc _ _
    have : Finite (Set.Ico (-Mo301494Proof.B n) (Mo301494Proof.B n) ×
        Set.Ico (-Mo301494Proof.B n) (Mo301494Proof.B n) →
        Set.Icc (-Mo301494Proof.B n) (Mo301494Proof.B n)) := Pi.finite
    refine (Set.finite_range (fun g => (ULift.up (Mo301494Proof.buildFn n g) : Mo301494Proof.MyX))).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨Mo301494Proof.extractFn n x.down, rfl⟩
  have hmeas : ∀ n, @Measurable Mo301494Proof.MyX Mo301494Proof.MyX
      (borel Mo301494Proof.MyX) (borel Mo301494Proof.MyX) (φ n) := by
    intro n
    let T := Set.Ico (-Mo301494Proof.B n) (Mo301494Proof.B n) ×
      Set.Ico (-Mo301494Proof.B n) (Mo301494Proof.B n) →
      Set.Icc (-Mo301494Proof.B n) (Mo301494Proof.B n)
    let mT : MeasurableSpace T := ⊤
    have h1 : @Measurable Mo301494Proof.MyX T (borel Mo301494Proof.MyX) mT
        (fun x => Mo301494Proof.extractFn n x.down) := by
      intro s _
      have hI : Finite (Set.Ico (-Mo301494Proof.B n) (Mo301494Proof.B n) ×
          Set.Ico (-Mo301494Proof.B n) (Mo301494Proof.B n)) := by
        have : Finite (Set.Ico (-Mo301494Proof.B n) (Mo301494Proof.B n)) :=
          Set.finite_Ico _ _
        exact inferInstance
      have hV : Finite (Set.Icc (-Mo301494Proof.B n) (Mo301494Proof.B n)) :=
        Set.finite_Icc _ _
      have hT : Finite T := Pi.finite
      have hs : s = ⋃ g ∈ s, ({g} : Set T) := (Set.biUnion_of_singleton s).symm
      rw [hs, Set.preimage_iUnion₂]
      refine MeasurableSet.biUnion (Set.to_countable s) fun g _ => ?_
      have hpre : (fun x : Mo301494Proof.MyX => Mo301494Proof.extractFn n x.down) ⁻¹' {g} =
          ⋂ p : Set.Ico (-Mo301494Proof.B n) (Mo301494Proof.B n) ×
            Set.Ico (-Mo301494Proof.B n) (Mo301494Proof.B n),
          {x : Mo301494Proof.MyX | Mo301494Proof.clampB n
            ⌊((n + 1 : ℕ) : ℝ) * x.down.1 (Mo301494Proof.pt n p.1.1 p.2.1)⌋ = (g p).1} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq,
          funext_iff, Subtype.ext_iff, Mo301494Proof.extractFn]
      rw [hpre]
      refine MeasurableSet.iInter fun p => ?_
      have heval : Measurable (fun x : Mo301494Proof.MyX =>
          (Mo301494Proof.myDown x).1 (Mo301494Proof.pt n p.1.1 p.2.1)) :=
        ((continuous_apply (Mo301494Proof.pt n p.1.1 p.2.1)).comp
          (continuous_subtype_val.comp Mo301494Proof.myX_inducing.continuous)).borel_measurable
      have hmap : Measurable (fun x : Mo301494Proof.MyX =>
          Mo301494Proof.clampB n
            ⌊((n + 1 : ℕ) : ℝ) * (Mo301494Proof.myDown x).1 (Mo301494Proof.pt n p.1.1 p.2.1)⌋) :=
        (measurable_of_countable (Mo301494Proof.clampB n)).comp
          (Int.measurable_floor.comp (measurable_const.mul heval))
      exact hmap (measurableSet_singleton (g p).1)
    have h2 : @Measurable T Mo301494Proof.MyX mT (borel Mo301494Proof.MyX)
        (fun g => ULift.up (Mo301494Proof.buildFn n g)) :=
      fun _ _ => trivial
    exact h2.comp h1
  have htend : ∀ x : Mo301494Proof.MyX,
      Filter.Tendsto (fun n => φ n x) Filter.atTop (nhds x) := by
    intro x
    rw [Mo301494Proof.myX_inducing.tendsto_nhds_iff, tendsto_subtype_rng, tendsto_pi_nhds]
    intro ⟨px, py⟩
    dsimp only [Function.comp_apply]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := x.down.2 px py (min (ε / 2) 1) (lt_min (half_pos hε) one_pos)
    obtain ⟨N, hN⟩ := exists_nat_gt (max (max (|px| + 1) (|py| + 1))
      (max (|x.down.1 (px, py)| + 1) (max (1 / min δ (ε / 2)) 2)))
    refine ⟨N, fun n hn => ?_⟩
    have hN1 : |px| + 1 < (n : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _))
      (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
    have hN2 : |py| + 1 < (n : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
      (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
    have hN3 : |x.down.1 (px, py)| + 1 < (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
        (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
    have hN4 : 1 / min δ (ε / 2) < (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
    have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hmin_pos : 0 < min δ (ε / 2) := lt_min hδ (half_pos hε)
    have hm_inv : 1 / ((n + 1 : ℕ) : ℝ) < min δ (ε / 2) := by
      rw [div_lt_iff₀ hm]
      have : 1 < (n : ℝ) * min δ (ε / 2) := (div_lt_iff₀ hmin_pos).mp hN4
      nlinarith [Nat.cast_add_one (R := ℝ) n]
    have hkx : ⌊((n + 1 : ℕ) : ℝ) * px⌋ ∈ Set.Ico (-Mo301494Proof.B n) (Mo301494Proof.B n) := by
      have hpx_lo : -(n : ℝ) ≤ px := by linarith [neg_abs_le px]
      have hpx_hi : px < (n : ℝ) - 1 := by linarith [le_abs_self px]
      constructor
      · rw [Int.le_floor]
        push_cast [Mo301494Proof.B]
        nlinarith
      · rw [Int.floor_lt]
        push_cast [Mo301494Proof.B]
        nlinarith
    have hky : ⌊((n + 1 : ℕ) : ℝ) * py⌋ ∈ Set.Ico (-Mo301494Proof.B n) (Mo301494Proof.B n) := by
      have hpy_lo : -(n : ℝ) ≤ py := by linarith [neg_abs_le py]
      have hpy_hi : py < (n : ℝ) - 1 := by linarith [le_abs_self py]
      constructor
      · rw [Int.le_floor]
        push_cast [Mo301494Proof.B]
        nlinarith
      · rw [Int.floor_lt]
        push_cast [Mo301494Proof.B]
        nlinarith
    let pt' := Mo301494Proof.pt n ⌊((n + 1 : ℕ) : ℝ) * px⌋ ⌊((n + 1 : ℕ) : ℝ) * py⌋
    have hpt1_lo : px ≤ pt'.1 := by
      dsimp [pt', Mo301494Proof.pt]
      rw [le_div_iff₀ hm]
      exact (Int.lt_floor_add_one _).le.trans_eq (by push_cast; ring)
    have hpt1_hi : pt'.1 < px + δ := by
      have h1 : ((⌊((n + 1 : ℕ) : ℝ) * px⌋ + 1 : ℤ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * px + 1 := by
        have hfl := Int.floor_le (((n + 1 : ℕ) : ℝ) * px)
        push_cast at hfl ⊢
        linarith
      have h2 : pt'.1 ≤ px + 1 / ((n + 1 : ℕ) : ℝ) := by
        dsimp [pt', Mo301494Proof.pt]
        rw [div_le_iff₀ hm]
        calc ((⌊((n + 1 : ℕ) : ℝ) * px⌋ + 1 : ℤ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * px + 1 := h1
          _ = (px + 1 / ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) := by field_simp
      linarith [lt_of_lt_of_le hm_inv (min_le_left _ _)]
    have hpt2_lo : py ≤ pt'.2 := by
      dsimp [pt', Mo301494Proof.pt]
      rw [le_div_iff₀ hm]
      exact (Int.lt_floor_add_one _).le.trans_eq (by push_cast; ring)
    have hpt2_hi : pt'.2 < py + δ := by
      have h1 : ((⌊((n + 1 : ℕ) : ℝ) * py⌋ + 1 : ℤ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * py + 1 := by
        have hfl := Int.floor_le (((n + 1 : ℕ) : ℝ) * py)
        push_cast at hfl ⊢
        linarith
      have h2 : pt'.2 ≤ py + 1 / ((n + 1 : ℕ) : ℝ) := by
        dsimp [pt', Mo301494Proof.pt]
        rw [div_le_iff₀ hm]
        calc ((⌊((n + 1 : ℕ) : ℝ) * py⌋ + 1 : ℤ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * py + 1 := h1
          _ = (py + 1 / ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) := by field_simp
      linarith [lt_of_lt_of_le hm_inv (min_le_left _ _)]
    have hdiff := hcont pt'.1 pt'.2 hpt1_lo hpt1_hi hpt2_lo hpt2_hi
    have hfx_bd : |x.down.1 pt'| < (n : ℝ) := by
      have : |x.down.1 pt'| ≤ |x.down.1 pt' - x.down.1 (px, py)| + |x.down.1 (px, py)| := by
        simpa using abs_add_le (x.down.1 pt' - x.down.1 (px, py)) (x.down.1 (px, py))
      have : |x.down.1 pt' - x.down.1 (px, py)| < 1 := lt_of_lt_of_le hdiff (min_le_right _ _)
      linarith
    have hclamp : Mo301494Proof.clampB n ⌊((n + 1 : ℕ) : ℝ) * x.down.1 pt'⌋ =
        ⌊((n + 1 : ℕ) : ℝ) * x.down.1 pt'⌋ := by
      have hlo : -Mo301494Proof.B n ≤ ⌊((n + 1 : ℕ) : ℝ) * x.down.1 pt'⌋ := by
        rw [Int.le_floor]
        push_cast [Mo301494Proof.B]
        nlinarith [neg_abs_le (x.down.1 pt')]
      have hhi : ⌊((n + 1 : ℕ) : ℝ) * x.down.1 pt'⌋ ≤ Mo301494Proof.B n := by
        rw [← Int.lt_add_one_iff, Int.floor_lt]
        push_cast [Mo301494Proof.B]
        nlinarith [le_abs_self (x.down.1 pt')]
      rw [Mo301494Proof.clampB, min_eq_right hhi, max_eq_right hlo]
    have hval : (φ n x).down.1 (px, py) =
        ((⌊((n + 1 : ℕ) : ℝ) * x.down.1 pt'⌋ : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      change (Mo301494Proof.buildFn n (Mo301494Proof.extractFn n x.down)).1 (px, py) = _
      rw [Mo301494Proof.buildFn_apply n _ px py hkx hky]
      exact congrArg (fun z : ℤ => (z : ℝ) / ((n + 1 : ℕ) : ℝ)) hclamp
    rw [Real.dist_eq]
    change |(φ n x).down.1 (px, py) - x.down.1 (px, py)| < ε
    rw [hval]
    have hsnap : |((⌊((n + 1 : ℕ) : ℝ) * x.down.1 pt'⌋ : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) -
        x.down.1 pt'| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [abs_le]
      have hfl := Int.floor_le (((n + 1 : ℕ) : ℝ) * x.down.1 pt')
      have hfu := Int.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * x.down.1 pt')
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hm]
        linarith [show (-(1 / ((n + 1 : ℕ) : ℝ)) + x.down.1 pt') * ((n + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * x.down.1 pt' - 1 by field_simp; ring]
      · rw [sub_le_iff_le_add, div_le_iff₀ hm]
        linarith [show (1 / ((n + 1 : ℕ) : ℝ) + x.down.1 pt') * ((n + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * x.down.1 pt' + 1 by field_simp; ring]
    have h1 : |((⌊((n + 1 : ℕ) : ℝ) * x.down.1 pt'⌋ : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) -
        x.down.1 (px, py)| ≤
        |((⌊((n + 1 : ℕ) : ℝ) * x.down.1 pt'⌋ : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) - x.down.1 pt'| +
        |x.down.1 pt' - x.down.1 (px, py)| := by
      simpa using abs_sub_le _ (x.down.1 pt') (x.down.1 (px, py))
    have hdiff2 : |x.down.1 pt' - x.down.1 (px, py)| < ε / 2 :=
      lt_of_lt_of_le hdiff (min_le_left _ _)
    have hm_inv2 : 1 / ((n + 1 : ℕ) : ℝ) < ε / 2 :=
      lt_of_lt_of_le hm_inv (min_le_right _ _)
    linarith
  have hlind := hmain Mo301494Proof.MyK Mo301494Proof.MyX ⟨φ, hfin, hmeas, htend⟩
  let s : Set Mo301494Proof.MyX := Set.range (fun a : ℝ => ULift.up (Mo301494Proof.sorgStep a))
  have hs := hlind s
  let U : ℝ → Set Mo301494Proof.MyX := fun a => {x | 1 / 2 < x.down.1 (a, -a)}
  have hUopen : ∀ a, IsOpen (U a) := fun a =>
    isOpen_lt continuous_const
      ((continuous_apply (a, -a)).comp (continuous_subtype_val.comp Mo301494Proof.myX_inducing.continuous))
  have hUcov : s ⊆ ⋃ a, U a := by
    rintro _ ⟨a, rfl⟩
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    show (1 : ℝ) / 2 < (Mo301494Proof.sorgStep a).1 (a, -a)
    dsimp [Mo301494Proof.sorgStep]
    rw [if_pos ⟨le_rfl, le_rfl⟩]
    norm_num
  obtain ⟨t, htcnt, htsub⟩ := hs.elim_countable_subcover U hUopen hUcov
  have huniv : (Set.univ : Set ℝ) ⊆ t := by
    intro b _
    have hb : (ULift.up (Mo301494Proof.sorgStep b) : Mo301494Proof.MyX) ∈ ⋃ a ∈ t, U a :=
      htsub ⟨b, rfl⟩
    rcases Set.mem_iUnion₂.mp hb with ⟨a, ha, hba⟩
    have hlt : (1 : ℝ) / 2 < (Mo301494Proof.sorgStep b).1 (a, -a) := hba
    have h1 : b ≤ a ∧ -b ≤ -a := by
      by_contra h
      have hz : (Mo301494Proof.sorgStep b).1 (a, -a) = 0 := by
        dsimp [Mo301494Proof.sorgStep]
        exact if_neg h
      linarith
    have heq : b = a := le_antisymm h1.1 (neg_le_neg_iff.mp h1.2)
    subst heq
    exact ha
  have hcnt : (Set.univ : Set ℝ).Countable := htcnt.mono huniv
  exact Cardinal.not_countable_real hcnt
