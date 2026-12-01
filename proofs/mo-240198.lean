import OMAStatements.S_mo_240198

namespace OMA.S_mo_240198.Proof

open Filter

abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def vec2 (x y : ℝ) : E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm ![x, y]

@[simp] lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl
@[simp] lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

lemma eq_vec2 (p : E) : p = vec2 (p 0) (p 1) := by
  ext i
  fin_cases i <;> rfl

lemma norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq (vec2 x y)
  have h0 : (vec2 x y).ofLp 0 = x := rfl
  have h1 : (vec2 x y).ofLp 1 = y := rfl
  rw [Fin.sum_univ_two, h0, h1] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

lemma dist_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (vec2 x₁ y₁) (vec2 x₂ y₂) = √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm]
  have hsub : vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
    ext i; fin_cases i <;> simp
  rw [hsub, ← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2]

lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => vec2 (f s) (g s)) (vec2 f' g') t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
  have hpi : HasDerivAt (fun s => ![f s, g s]) ![f', g'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hf
    · simpa using hg
  exact L.hasFDerivAt.comp_hasDerivAt t hpi

noncomputable def psi (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 then 4 * s ^ 2 - 3 * s ^ 3 else s⁻¹

noncomputable def psi' (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 then 8 * s - 9 * s ^ 2 else -(max 1 s ^ 2)⁻¹

lemma hasDerivAt_psi (s : ℝ) : HasDerivAt psi (psi' s) s := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have hmem : Set.Iio (0 : ℝ) ∈ nhds s := Iio_mem_nhds hs0
    have heq : psi =ᶠ[nhds s] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem hmem fun t ht => by
        simp [psi, le_of_lt (Set.mem_Iio.mp ht)]
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
    have hpsi : psi' s = 0 := by simp [psi', le_of_lt hs0]
    rw [hpsi]
    exact h0.congr_of_eventuallyEq heq
  · have hleft : HasDerivWithinAt psi 0 (Set.Iic 0) 0 := by
      have h0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Iic 0) 0 :=
        hasDerivWithinAt_const 0 (Set.Iic 0) 0
      refine h0.congr (fun t ht => ?_) (by simp [psi])
      simp [psi, Set.mem_Iic.mp ht]
    have hright : HasDerivWithinAt psi 0 (Set.Ici 0) 0 := by
      have hpoly : HasDerivAt (fun t : ℝ => 4 * t ^ 2 - 3 * t ^ 3) 0 0 := by
        refine (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 4).sub
          ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 3)).congr_deriv ?_
        norm_num
      have hmem : Set.Iio (1 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
        nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
      have heq : psi =ᶠ[nhdsWithin 0 (Set.Ici 0)] fun t : ℝ => 4 * t ^ 2 - 3 * t ^ 3 := by
        filter_upwards [hmem, self_mem_nhdsWithin] with t ht1 ht0
        rcases eq_or_lt_of_le (Set.mem_Ici.mp ht0) with rfl | htpos
        · simp [psi]
        · simp [psi, not_le.mpr htpos, le_of_lt (Set.mem_Iio.mp ht1)]
      exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq heq (by simp [psi])
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa [psi'] using hunion
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhds s := Ioo_mem_nhds hs0 hs1
      have heq : psi =ᶠ[nhds s] fun t : ℝ => 4 * t ^ 2 - 3 * t ^ 3 :=
        Filter.eventually_of_mem hmem fun t ht => by
          simp [psi, not_le.mpr ht.1, le_of_lt ht.2]
      have hpoly : HasDerivAt (fun t : ℝ => 4 * t ^ 2 - 3 * t ^ 3) (8 * s - 9 * s ^ 2) s := by
        refine (((hasDerivAt_pow 2 s).const_mul 4).sub
          ((hasDerivAt_pow 3 s).const_mul 3)).congr_deriv ?_
        ring
      have hpsi : psi' s = 8 * s - 9 * s ^ 2 := by simp [psi', not_le.mpr hs0, le_of_lt hs1]
      rw [hpsi]
      exact hpoly.congr_of_eventuallyEq heq
    · have hleft : HasDerivWithinAt psi (-1) (Set.Iic 1) 1 := by
        have hpoly : HasDerivAt (fun t : ℝ => 4 * t ^ 2 - 3 * t ^ 3) (-1) 1 := by
          refine (((hasDerivAt_pow 2 (1 : ℝ)).const_mul 4).sub
            ((hasDerivAt_pow 3 (1 : ℝ)).const_mul 3)).congr_deriv ?_
          norm_num
        have hmem : Set.Ioi (0 : ℝ) ∈ nhdsWithin (1 : ℝ) (Set.Iic 1) :=
          nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
        have heq : psi =ᶠ[nhdsWithin 1 (Set.Iic 1)] fun t : ℝ => 4 * t ^ 2 - 3 * t ^ 3 := by
          filter_upwards [hmem, self_mem_nhdsWithin] with t ht0 ht1
          simp [psi, not_le.mpr (Set.mem_Ioi.mp ht0), Set.mem_Iic.mp ht1]
        exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq heq (by norm_num [psi])
      have hright : HasDerivWithinAt psi (-1) (Set.Ici 1) 1 := by
        have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-1) 1 := by
          simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
        have heq : psi =ᶠ[nhdsWithin 1 (Set.Ici 1)] fun t : ℝ => t⁻¹ := by
          filter_upwards [self_mem_nhdsWithin] with t ht1
          rcases eq_or_lt_of_le (Set.mem_Ici.mp ht1) with rfl | htgt
          · norm_num [psi]
          · have hpos : ¬ t ≤ 0 := not_le.mpr (lt_trans zero_lt_one htgt)
            have hgt : ¬ t ≤ 1 := not_le.mpr htgt
            rw [psi, if_neg hpos, if_neg hgt]
        exact hinv.hasDerivWithinAt.congr_of_eventuallyEq heq (by norm_num [psi])
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      have hpsi : psi' 1 = -1 := by norm_num [psi']
      rw [hpsi]
      exact hunion
    · have hmem : Set.Ioi (1 : ℝ) ∈ nhds s := Ioi_mem_nhds hs1
      have heq : psi =ᶠ[nhds s] fun t : ℝ => t⁻¹ :=
        Filter.eventually_of_mem hmem fun t ht => by
          have hpos : ¬ t ≤ 0 := not_le.mpr (lt_trans zero_lt_one ht)
          have hgt : ¬ t ≤ 1 := not_le.mpr ht
          rw [psi, if_neg hpos, if_neg hgt]
      have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(s ^ 2)⁻¹) s :=
        hasDerivAt_inv (ne_of_gt (lt_trans zero_lt_one hs1))
      have hpsi : psi' s = -(s ^ 2)⁻¹ := by
        have hpos : ¬ s ≤ 0 := not_le.mpr (lt_trans zero_lt_one hs1)
        have hgt : ¬ s ≤ 1 := not_le.mpr hs1
        rw [psi', if_neg hpos, if_neg hgt, max_eq_right (le_of_lt hs1)]
      rw [hpsi]
      exact hinv.congr_of_eventuallyEq heq

lemma continuous_psi' : Continuous psi' := by
  unfold psi'
  refine Continuous.if (fun s hs => ?_) continuous_const ?_
  · have hfr : frontier {x : ℝ | x ≤ 0} = {0} := frontier_Iic
    rw [hfr, Set.mem_singleton_iff] at hs
    subst hs
    simp
  · refine Continuous.if (fun s hs => ?_) (by fun_prop) ?_
    · have hfr : frontier {x : ℝ | x ≤ 1} = {1} := frontier_Iic
      rw [hfr, Set.mem_singleton_iff] at hs
      subst hs
      norm_num
    · refine Continuous.neg (Continuous.inv₀ (by fun_prop) fun s => ?_)
      have hge : (1 : ℝ) ≤ max 1 s := le_max_left 1 s
      positivity

lemma contDiff_psi : ContDiff ℝ 1 psi := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_psi s).differentiableAt, ?_⟩
  have hderiv : deriv psi = psi' := funext fun s => (hasDerivAt_psi s).deriv
  rw [hderiv]
  exact continuous_psi'

noncomputable def X (p : E) : E :=
  let x := p 0
  let y := p 1
  let s := x ^ 2 + y ^ 2
  let u := s - 1
  let rad := -(1 / 2 : ℝ) * u ^ 2 * psi s
  vec2 (rad * x - u * y) (rad * y + u * x)

lemma contDiff_X : ContDiff ℝ 1 X := by
  let p0 : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let p1 : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
  have h0 : ContDiff ℝ 1 p0 := p0.contDiff
  have h1 : ContDiff ℝ 1 p1 := p1.contDiff
  have hs : ContDiff ℝ 1 (fun p : E => p 0 ^ 2 + p 1 ^ 2) := (h0.pow 2).add (h1.pow 2)
  have hu : ContDiff ℝ 1 (fun p : E => p 0 ^ 2 + p 1 ^ 2 - 1) := hs.sub contDiff_const
  have hpsi : ContDiff ℝ 1 (fun p : E => psi (p 0 ^ 2 + p 1 ^ 2)) := contDiff_psi.comp hs
  have hrad : ContDiff ℝ 1 (fun p : E =>
      -(1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2 - 1) ^ 2 * psi (p 0 ^ 2 + p 1 ^ 2)) :=
    ((contDiff_const.mul (hu.pow 2)).mul hpsi)
  have hc0 : ContDiff ℝ 1 (fun p : E =>
      (-(1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2 - 1) ^ 2 * psi (p 0 ^ 2 + p 1 ^ 2)) * p 0 -
      (p 0 ^ 2 + p 1 ^ 2 - 1) * p 1) :=
    (hrad.mul h0).sub (hu.mul h1)
  have hc1 : ContDiff ℝ 1 (fun p : E =>
      (-(1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2 - 1) ^ 2 * psi (p 0 ^ 2 + p 1 ^ 2)) * p 1 +
      (p 0 ^ 2 + p 1 ^ 2 - 1) * p 0) :=
    (hrad.mul h1).add (hu.mul h0)
  have hpi : ContDiff ℝ 1 (fun p : E =>
      ![(-(1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2 - 1) ^ 2 * psi (p 0 ^ 2 + p 1 ^ 2)) * p 0 -
        (p 0 ^ 2 + p 1 ^ 2 - 1) * p 1,
        (-(1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2 - 1) ^ 2 * psi (p 0 ^ 2 + p 1 ^ 2)) * p 1 +
        (p 0 ^ 2 + p 1 ^ 2 - 1) * p 0]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  exact L.contDiff.comp hpi

def S : Set E := {p : E | p 0 ^ 2 + p 1 ^ 2 = 1}

lemma isCompact_S : IsCompact S := by
  have hclosed : IsClosed S := by
    have hcont : Continuous (fun p : E => p 0 ^ 2 + p 1 ^ 2) := by
      let p0 : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
      let p1 : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
      exact (p0.continuous.pow 2).add (p1.continuous.pow 2)
    exact isClosed_eq hcont continuous_const
  have hbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨1, fun p hp => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq p
      rw [Fin.sum_univ_two] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      rw [h]
      exact hp
    nlinarith [norm_nonneg p]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

lemma X_eq_zero_of_mem_S {p : E} (hp : p ∈ S) : X p = 0 := by
  have hp' : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
  have hv : vec2 (0 : ℝ) 0 = 0 := by ext i; fin_cases i <;> rfl
  simp [X, hp', hv]

lemma S_manifold (p : E) (hp : p ∈ S) :
    ∃ (U : Set E) (F : E → EuclideanSpace ℝ (Fin 1)) (g : E → ℝ),
      IsOpen U ∧ p ∈ U ∧ (∀ k : ℕ, ContDiffOn ℝ k F U) ∧
      (∀ k : ℕ, ContDiffOn ℝ k g U) ∧ Function.Surjective (fderiv ℝ F p) ∧
      (g p = 0 → Function.Surjective ((fderiv ℝ F p).prod (fderiv ℝ g p))) ∧
      (∀ q ∈ U, q ∈ S ↔ F q = 0 ∧ 0 ≤ g q) := by
  let L1 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm.toContinuousLinearMap
  let p0 : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let p1 : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  let F : E → EuclideanSpace ℝ (Fin 1) := fun q => L1 ![q 0 ^ 2 + q 1 ^ 2 - 1]
  refine ⟨Set.univ, F, fun _ => 1, isOpen_univ, Set.mem_univ p, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hc : ContDiff ℝ k (fun q : E => ![q 0 ^ 2 + q 1 ^ 2 - 1]) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      exact ((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).sub contDiff_const
    exact (L1.contDiff.comp hc).contDiffOn
  · intro k
    exact contDiffOn_const
  · let df : E →L[ℝ] ℝ := (2 * p 0) • p0 + (2 * p 1) • p1
    have hdf : HasFDerivAt (fun q : E => q 0 ^ 2 + q 1 ^ 2 - 1) df p := by
      have h0 : HasFDerivAt (fun q : E => p0 q ^ 2) ((2 * p 0) • p0) p := by
        refine (p0.hasFDerivAt.pow 2).congr_fderiv ?_
        ext v
        simp [p0]
      have h1 : HasFDerivAt (fun q : E => p1 q ^ 2) ((2 * p 1) • p1) p := by
        refine (p1.hasFDerivAt.pow 2).congr_fderiv ?_
        ext v
        simp [p1]
      exact (h0.add h1).sub_const (1 : ℝ)
    have hpi : HasFDerivAt (fun q : E => ![q 0 ^ 2 + q 1 ^ 2 - 1])
        (ContinuousLinearMap.pi fun _ : Fin 1 => df) p := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      exact hdf
    have hF : HasFDerivAt F (L1.comp (ContinuousLinearMap.pi fun _ : Fin 1 => df)) p :=
      L1.hasFDerivAt.comp p hpi
    rw [hF.fderiv]
    intro w
    refine ⟨(w 0 / 2) • p, ?_⟩
    ext i
    fin_cases i
    change df ((w 0 / 2) • p) = w 0
    simp only [df, map_smul, smul_eq_mul]
    dsimp [p0, p1]
    have hp' : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
    calc
      w 0 / 2 * (2 * p 0 * p 0 + 2 * p 1 * p 1)
          = w 0 * (p 0 ^ 2 + p 1 ^ 2) := by ring
      _ = w 0 * 1 := by rw [hp']
      _ = w 0 := mul_one (w 0)
  · intro h1; norm_num at h1
  · intro q _
    constructor
    · intro hq
      refine ⟨?_, zero_le_one⟩
      ext i
      fin_cases i
      change q 0 ^ 2 + q 1 ^ 2 - 1 = 0
      linarith [show q 0 ^ 2 + q 1 ^ 2 = 1 from hq]
    · rintro ⟨hFq, _⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hFq
      change q 0 ^ 2 + q 1 ^ 2 - 1 = 0 at h0
      change q 0 ^ 2 + q 1 ^ 2 = 1
      linarith

noncomputable def r (t : ℝ) : ℝ := √(1 + (t + 1)⁻¹)
noncomputable def th (t : ℝ) : ℝ := Real.log (t + 1)
noncomputable def gamma (t : ℝ) : E := vec2 (r t * Real.cos (th t)) (r t * Real.sin (th t))

lemma gamma_deriv (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt gamma (X (gamma t)) (Set.Ici 0) t := by
  have ht1 : 0 < t + 1 := by linarith [Set.mem_Ici.mp ht]
  have hr2 : 1 ≤ 1 + (t + 1)⁻¹ := by
    have : 0 ≤ (t + 1)⁻¹ := inv_nonneg.mpr (le_of_lt ht1)
    linarith
  have hr_pos : 0 < r t := Real.sqrt_pos.mpr (by linarith)
  have hsq : r t ^ 2 = 1 + (t + 1)⁻¹ := Real.sq_sqrt (by linarith)
  have hadd : HasDerivAt (fun s : ℝ => s + 1) 1 t :=
    (hasDerivAt_id t).add_const (1 : ℝ)
  have hinner : HasDerivAt (fun s => 1 + (s + 1)⁻¹) (-((t + 1) ^ 2)⁻¹) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s + 1)⁻¹) (-((t + 1) ^ 2)⁻¹) t := by
      refine (hadd.inv ht1.ne').congr_deriv ?_
      ring
    refine ((hasDerivAt_const t (1 : ℝ)).add h1).congr_deriv ?_
    ring
  have hr_deriv : HasDerivAt r (-((t + 1) ^ 2)⁻¹ / (2 * r t)) t :=
    hinner.sqrt (by linarith)
  have hth_deriv : HasDerivAt th (t + 1)⁻¹ t := by
    rw [← one_div]
    exact hadd.log ht1.ne'
  have hcos : HasDerivAt (fun s => r s * Real.cos (th s))
      ((-((t + 1) ^ 2)⁻¹ / (2 * r t)) * Real.cos (th t) +
        r t * (-Real.sin (th t) * (t + 1)⁻¹)) t :=
    hr_deriv.mul (hth_deriv.cos)
  have hsin : HasDerivAt (fun s => r s * Real.sin (th s))
      ((-((t + 1) ^ 2)⁻¹ / (2 * r t)) * Real.sin (th t) +
        r t * (Real.cos (th t) * (t + 1)⁻¹)) t :=
    hr_deriv.mul (hth_deriv.sin)
  have hvec := hasDerivAt_vec2 hcos hsin
  have hs_eq : (gamma t) 0 ^ 2 + (gamma t) 1 ^ 2 = 1 + (t + 1)⁻¹ := by
    simp only [gamma, vec2_zero, vec2_one]
    have hcs : Real.cos (th t) ^ 2 + Real.sin (th t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (th t)
    calc
      (r t * Real.cos (th t)) ^ 2 + (r t * Real.sin (th t)) ^ 2
          = r t ^ 2 * (Real.cos (th t) ^ 2 + Real.sin (th t) ^ 2) := by ring
      _ = r t ^ 2 * 1 := by rw [hcs]
      _ = 1 + (t + 1)⁻¹ := by rw [mul_one, hsq]
  have hpsi_eq : psi ((gamma t) 0 ^ 2 + (gamma t) 1 ^ 2) = (r t ^ 2)⁻¹ := by
    rw [hs_eq, ← hsq]
    have hge1 : 1 ≤ r t ^ 2 := by rw [hsq]; exact hr2
    have hgt0 : ¬ r t ^ 2 ≤ 0 := not_le.mpr (lt_of_lt_of_le zero_lt_one hge1)
    rcases eq_or_lt_of_le hge1 with h1 | h1
    · norm_num [psi, ← h1]
    · simp [psi, hgt0, not_le.mpr h1]
  have hX : X (gamma t) =
      vec2 ((-((t + 1) ^ 2)⁻¹ / (2 * r t)) * Real.cos (th t) +
          r t * (-Real.sin (th t) * (t + 1)⁻¹))
        ((-((t + 1) ^ 2)⁻¹ / (2 * r t)) * Real.sin (th t) +
          r t * (Real.cos (th t) * (t + 1)⁻¹)) := by
    dsimp [X]
    rw [hpsi_eq, hs_eq]
    have hx : gamma t 0 = r t * Real.cos (th t) := rfl
    have hy : gamma t 1 = r t * Real.sin (th t) := rfl
    rw [hx, hy]
    have hne_r : r t ≠ 0 := hr_pos.ne'
    have hne_t : t + 1 ≠ 0 := ht1.ne'
    congr 1 <;> field_simp [hne_r, hne_t] <;> ring
  rw [hX]
  exact hvec.hasDerivWithinAt

lemma gamma_approach :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∃ p ∈ S, dist (gamma t) p < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  rw [eventually_atTop]
  refine ⟨N, fun t ht => ?_⟩
  refine ⟨vec2 (Real.cos (th t)) (Real.sin (th t)), ?_, ?_⟩
  · change Real.cos (th t) ^ 2 + Real.sin (th t) ^ 2 = 1
    exact Real.cos_sq_add_sin_sq (th t)
  · have ht1 : 0 < t + 1 := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    have hr_le : r t - 1 ≤ (t + 1)⁻¹ := by
      have h1 : r t ^ 2 ≤ (1 + (t + 1)⁻¹) ^ 2 := by
        rw [r, Real.sq_sqrt (by positivity)]
        have : 0 ≤ (t + 1)⁻¹ := by positivity
        nlinarith
      have h2 : r t ≤ 1 + (t + 1)⁻¹ := by
        nlinarith [Real.sqrt_nonneg (1 + (t + 1)⁻¹), show 0 ≤ 1 + (t + 1)⁻¹ by positivity]
      linarith
    have hr_ge : 1 ≤ r t := by
      dsimp [r]
      nth_rw 1 [← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      have hinv0 : 0 ≤ (t + 1)⁻¹ := by positivity
      linarith
    have hdist : dist (gamma t) (vec2 (Real.cos (th t)) (Real.sin (th t))) = r t - 1 := by
      rw [gamma, dist_vec2]
      have hcs : Real.cos (th t) ^ 2 + Real.sin (th t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (th t)
      have hsq : (r t * Real.cos (th t) - Real.cos (th t)) ^ 2 +
          (r t * Real.sin (th t) - Real.sin (th t)) ^ 2 = (r t - 1) ^ 2 := by
        calc
          _ = (r t - 1) ^ 2 * (Real.cos (th t) ^ 2 + Real.sin (th t) ^ 2) := by ring
          _ = (r t - 1) ^ 2 * 1 := by rw [hcs]
          _ = (r t - 1) ^ 2 := mul_one _
      rw [hsq, Real.sqrt_sq (by linarith)]
    rw [hdist]
    have htN : (N : ℝ) + 1 ≤ t + 1 := by linarith
    have hinv : (t + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) htN
    rw [one_div] at hN
    linarith

lemma gamma_cluster (α : ℝ) :
    _root_.ClusterPt (vec2 (Real.cos α) (Real.sin α)) (Filter.map gamma atTop) := by
  let seq : ℕ → ℝ := fun k => Real.exp (α + 2 * (k : ℝ) * Real.pi) - 1
  have hseq_top : Tendsto seq atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => α + 2 * (k : ℝ) * Real.pi) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt ((b - α) / (2 * Real.pi))
      refine ⟨N, fun k hk => ?_⟩
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hkR : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      nlinarith [(div_lt_iff₀ h2pi).mp hN]
    exact (Real.tendsto_exp_atTop.comp h1).atTop_add (tendsto_const_nhds (x := -1))
  have hr_tend : Tendsto (fun k : ℕ => r (seq k)) atTop (nhds 1) := by
    have hinv : Tendsto (fun k : ℕ => (seq k + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (hseq_top.atTop_add (tendsto_const_nhds (x := 1)))
    have hadd : Tendsto (fun k : ℕ => 1 + (seq k + 1)⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    simpa [r] using hadd.sqrt
  have hgamma_seq : Tendsto (fun k : ℕ => gamma (seq k)) atTop
      (nhds (vec2 (Real.cos α) (Real.sin α))) := by
    have heq : ∀ k : ℕ, gamma (seq k) = vec2 (r (seq k) * Real.cos α) (r (seq k) * Real.sin α) := by
      intro k
      have hth : th (seq k) = α + 2 * (k : ℝ) * Real.pi := by
        simp [th, seq, Real.log_exp]
      simp only [gamma, hth]
      have hcos : Real.cos (α + 2 * (k : ℝ) * Real.pi) = Real.cos α := by
        rw [show α + 2 * (k : ℝ) * Real.pi = α + (k : ℝ) * (2 * Real.pi) by ring]
        exact Real.cos_add_nat_mul_two_pi α k
      have hsin : Real.sin (α + 2 * (k : ℝ) * Real.pi) = Real.sin α := by
        rw [show α + 2 * (k : ℝ) * Real.pi = α + (k : ℝ) * (2 * Real.pi) by ring]
        exact Real.sin_add_nat_mul_two_pi α k
      rw [hcos, hsin]
    simp_rw [heq]
    have hc := (hr_tend.mul_const (Real.cos α))
    have hs := (hr_tend.mul_const (Real.sin α))
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
    have hpi : Tendsto (fun k : ℕ => ![r (seq k) * Real.cos α, r (seq k) * Real.sin α])
        atTop (nhds ![Real.cos α, Real.sin α]) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · simpa using hc
      · simpa using hs
    change Tendsto (fun k : ℕ => L ![r (seq k) * Real.cos α, r (seq k) * Real.sin α])
      atTop (nhds (L ![Real.cos α, Real.sin α]))
    exact L.continuous.continuousAt.tendsto.comp hpi
  have hle : Filter.map (fun k : ℕ => gamma (seq k)) atTop ≤ Filter.map gamma atTop := by
    change Filter.map (gamma ∘ seq) atTop ≤ Filter.map gamma atTop
    rw [← Filter.map_map]
    exact Filter.map_mono hseq_top
  have hle_inf : Filter.map (fun k : ℕ => gamma (seq k)) atTop ≤
      nhds (vec2 (Real.cos α) (Real.sin α)) ⊓ Filter.map gamma atTop :=
    le_inf hgamma_seq hle
  exact neBot_of_le hle_inf

end OMA.S_mo_240198.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240198.main) := by
  open OMA.S_mo_240198.Proof in
  intro hall
  have H := hall 2 1 (by decide) X S contDiff_X isCompact_S S_manifold
    (fun p hp => ⟨fun _ => p, rfl, fun _ => hp, fun t => by
      rw [X_eq_zero_of_mem_S hp]
      exact hasDerivAt_const t p⟩)
    gamma gamma_deriv gamma_approach
  rcases H with ⟨u, ⟨huS, hu_deriv⟩, hlim⟩
  have hu_const : ∀ t : ℝ, u t = u 0 := by
    intro t
    refine is_const_of_deriv_eq_zero (fun s => (hu_deriv s).differentiableAt) (fun s => ?_) t 0
    rw [(hu_deriv s).deriv, X_eq_zero_of_mem_S (huS s)]
  have hsub_u : ∀ (l : Filter ℝ) (p : E), ClusterPt p (Filter.map u l) → p = u 0 := by
    intro l p hp
    by_contra hne
    have hopen : {u 0}ᶜ ∈ nhds p := isOpen_ne.mem_nhds hne
    have hmap : {u 0} ∈ Filter.map u l := by
      simp only [Filter.mem_map]
      exact Filter.Eventually.of_forall fun t => by simp [hu_const t]
    have hempty : (∅ : Set E) ∈ nhds p ⊓ Filter.map u l := by
      rw [show (∅ : Set E) = {u 0}ᶜ ∩ {u 0} by simp]
      exact Filter.inter_mem (Filter.mem_inf_of_left hopen) (Filter.mem_inf_of_right hmap)
    exact hp.ne (Filter.empty_mem_iff_bot.mp hempty)
  have h1 : ClusterPt (vec2 1 0) (Filter.map gamma Filter.atTop) := by
    simpa using gamma_cluster 0
  have h2 : ClusterPt (vec2 (-1) 0) (Filter.map gamma Filter.atTop) := by
    simpa using gamma_cluster Real.pi
  have hne : vec2 (1 : ℝ) 0 ≠ vec2 (-1) 0 := by
    intro h
    have := congrArg (fun v : E => v 0) h
    norm_num at this
  rcases hlim with htop | hbot
  · dsimp only at htop
    have h1' : vec2 1 0 ∈ {p | ClusterPt p (Filter.map u Filter.atTop)} := by
      rw [← htop]; exact h1
    have h2' : vec2 (-1) 0 ∈ {p | ClusterPt p (Filter.map u Filter.atTop)} := by
      rw [← htop]; exact h2
    exact hne ((hsub_u Filter.atTop _ h1').trans (hsub_u Filter.atTop _ h2').symm)
  · dsimp only at hbot
    have h1' : vec2 1 0 ∈ {p | ClusterPt p (Filter.map u Filter.atBot)} := by
      rw [← hbot]; exact h1
    have h2' : vec2 (-1) 0 ∈ {p | ClusterPt p (Filter.map u Filter.atBot)} := by
      rw [← hbot]; exact h2
    exact hne ((hsub_u Filter.atBot _ h1').trans (hsub_u Filter.atBot _ h2').symm)
