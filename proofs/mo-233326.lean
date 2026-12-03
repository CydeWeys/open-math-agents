import OMAStatements.S_mo_233326

open Set MeasureTheory intervalIntegral Metric

private lemma legendre_hamilton_vec
    {L L_q L_v v H : ℝ → ℝ × ℝ → ℝ} {X_H : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hL_diff : ∀ t q v', HasFDerivAt (L t)
      ((L_q t (q, v')) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (L_v t (q, v')) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (q, v'))
    (hv_inv : ∀ t q p, L_v t (q, v t (q, p)) = p)
    (hv_diff : ∀ t q p, DifferentiableAt ℝ (v t) (q, p))
    (hH_def : ∀ t q p, H t (q, p) = p * v t (q, p) - L t (q, v t (q, p)))
    (hXH : ∀ t q p, HasFDerivAt (H t)
      ((-(X_H t (q, p)).2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (X_H t (q, p)).1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (q, p))
    (t q p : ℝ) :
    X_H t (q, p) = (v t (q, p), L_q t (q, v t (q, p))) := by
  have hvD : HasFDerivAt (v t) (fderiv ℝ (v t) (q, p)) (q, p) := (hv_diff t q p).hasFDerivAt
  have hH_leg : HasFDerivAt (H t)
      ((-L_q t (q, v t (q, p))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        v t (q, p) • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) := by
    have hfun : H t = fun z : ℝ × ℝ => z.2 * v t z - L t (z.1, v t z) := by
      ext z; exact hH_def t z.1 z.2
    rw [hfun]
    refine ((hasFDerivAt_snd.mul hvD).sub
      ((hL_diff t q (v t (q, p))).comp (q, p) (hasFDerivAt_fst.prodMk hvD))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u₁, u₂⟩ => ?_
    simp [hv_inv t q p]
    ring
  have heq := (hXH t q p).unique hH_leg
  refine Prod.ext ?_ ?_
  · have := congrArg (fun f => f (0, 1)) heq
    simpa using this
  · have := congrArg (fun f => f (1, 0)) heq
    simpa using neg_inj.mp (by simpa using this)

private lemma straight_line_momentum_endpoints
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {L L_q L_v : ℝ → ℝ × ℝ → ℝ}
    (hS : ∀ x y, HasFDerivAt S
      ((-y) • ContinuousLinearMap.fst ℝ ℝ ℝ + (F (x, y)).2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x, (F (x, y)).1))
    (hL_cont : Continuous (Function.uncurry L))
    (hLq_cont : Continuous (Function.uncurry L_q))
    (hLv_cont : Continuous (Function.uncurry L_v))
    (hL_diff : ∀ t q v', HasFDerivAt (L t)
      ((L_q t (q, v')) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (L_v t (q, v')) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (q, v'))
    (hEL : ∀ x₀ x₁, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => L_v s (x₀ + s * (x₁ - x₀), x₁ - x₀))
        (L_q t (x₀ + t * (x₁ - x₀), x₁ - x₀)) t)
    (hS_eq : ∀ x₀ x₁, S (x₀, x₁) = ∫ t in (0 : ℝ)..1, L t (x₀ + t * (x₁ - x₀), x₁ - x₀))
    (x₀ y₀ : ℝ) :
    let x₁ := (F (x₀, y₀)).1
    let y₁ := (F (x₀, y₀)).2
    L_v 0 (x₀, x₁ - x₀) = y₀ ∧ L_v 1 (x₁, x₁ - x₀) = y₁ := by
  intro x₁ y₁
  have hS_d1 : HasDerivAt (fun x => S (x, x₁)) (-y₀) x₀ :=
    ((hS x₀ y₀).comp_hasDerivAt x₀ ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ x₁))).congr_deriv
      (by simp)
  have hS_d2 : HasDerivAt (fun X => S (x₀, X)) y₁ x₁ :=
    ((hS x₀ y₀).comp_hasDerivAt x₁ ((hasDerivAt_const x₁ x₀).prodMk (hasDerivAt_id x₁))).congr_deriv
      (by simp [y₁])
  let γ := fun a b t : ℝ => (a + t * (b - a), b - a)
  have hint_d1 : HasDerivAt (fun x => S (x, x₁))
      (∫ t in (0 : ℝ)..1, (1 - t) * L_q t (γ x₀ x₁ t) - L_v t (γ x₀ x₁ t)) x₀ := by
    have hEqS : (fun x => S (x, x₁)) = fun x => ∫ t in (0 : ℝ)..1, L t (γ x x₁ t) := by
      ext x; exact hS_eq x x₁
    rw [hEqS]
    let G : ℝ → ℝ → ℝ := fun x t => L t (γ x x₁ t)
    let G' : ℝ → ℝ → ℝ := fun x t => (1 - t) * L_q t (γ x x₁ t) - L_v t (γ x x₁ t)
    let s : Set ℝ := Icc (x₀ - 1) (x₀ + 1)
    have hs : s ∈ nhds x₀ := Icc_mem_nhds (by linarith) (by linarith)
    have hK_ne : (Icc (0 : ℝ) 1 ×ˢ s).Nonempty :=
      ⟨(0, x₀), ⟨le_rfl, zero_le_one⟩, by linarith, by linarith⟩
    have hG'_cont : Continuous fun p : ℝ × ℝ => ‖G' p.2 p.1‖ := by
      refine Continuous.norm ?_
      change Continuous fun p : ℝ × ℝ =>
        (1 - p.1) * Function.uncurry L_q (p.1, γ p.2 x₁ p.1) - Function.uncurry L_v (p.1, γ p.2 x₁ p.1)
      fun_prop
    rcases (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne hG'_cont.continuousOn with
      ⟨⟨tm, xm⟩, _, hmax⟩
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 1)
      (F := G) (F' := G') (x₀ := x₀) (bound := fun _ => ‖G' xm tm‖) hs ?_ ?_ ?_ ?_ ?_ ?_).2
    · refine Filter.Eventually.of_forall fun x => ?_
      have hc : Continuous (G x) := by
        change Continuous fun t => Function.uncurry L (t, γ x x₁ t)
        fun_prop
      exact hc.aestronglyMeasurable
    · have hc : Continuous (G x₀) := by
        change Continuous fun t => Function.uncurry L (t, γ x₀ x₁ t)
        fun_prop
      exact hc.intervalIntegrable 0 1
    · have hc : Continuous (G' x₀) := by
        change Continuous fun t =>
          (1 - t) * Function.uncurry L_q (t, γ x₀ x₁ t) - Function.uncurry L_v (t, γ x₀ x₁ t)
        fun_prop
      exact hc.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t ht x hx => ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact hmax (Set.mk_mem_prod (Ioc_subset_Icc_self ht) hx)
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun t _ x _ => ?_
      have h1 : HasDerivAt (fun u => u + t * (x₁ - u)) (1 - t) x :=
        ((hasDerivAt_id x).add ((hasDerivAt_const x t).mul ((hasDerivAt_const x x₁).sub (hasDerivAt_id x)))).congr_deriv
          (by simp; ring)
      have h2 : HasDerivAt (fun u => x₁ - u) (-1) x :=
        ((hasDerivAt_const x x₁).sub (hasDerivAt_id x)).congr_deriv (by simp)
      refine ((hL_diff t (x + t * (x₁ - x)) (x₁ - x)).comp_hasDerivAt x (h1.prodMk h2)).congr_deriv ?_
      simp [G', γ]
      ring
  have hint_d2 : HasDerivAt (fun X => S (x₀, X))
      (∫ t in (0 : ℝ)..1, t * L_q t (γ x₀ x₁ t) + L_v t (γ x₀ x₁ t)) x₁ := by
    have hEqS : (fun X => S (x₀, X)) = fun X => ∫ t in (0 : ℝ)..1, L t (γ x₀ X t) := by
      ext X; exact hS_eq x₀ X
    rw [hEqS]
    let G : ℝ → ℝ → ℝ := fun X t => L t (γ x₀ X t)
    let G' : ℝ → ℝ → ℝ := fun X t => t * L_q t (γ x₀ X t) + L_v t (γ x₀ X t)
    let s : Set ℝ := Icc (x₁ - 1) (x₁ + 1)
    have hs : s ∈ nhds x₁ := Icc_mem_nhds (by linarith) (by linarith)
    have hK_ne : (Icc (0 : ℝ) 1 ×ˢ s).Nonempty :=
      ⟨(0, x₁), ⟨le_rfl, zero_le_one⟩, by linarith, by linarith⟩
    have hG'_cont : Continuous fun p : ℝ × ℝ => ‖G' p.2 p.1‖ := by
      refine Continuous.norm ?_
      change Continuous fun p : ℝ × ℝ =>
        p.1 * Function.uncurry L_q (p.1, γ x₀ p.2 p.1) + Function.uncurry L_v (p.1, γ x₀ p.2 p.1)
      fun_prop
    rcases (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne hG'_cont.continuousOn with
      ⟨⟨tm, Xm⟩, _, hmax⟩
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 1)
      (F := G) (F' := G') (x₀ := x₁) (bound := fun _ => ‖G' Xm tm‖) hs ?_ ?_ ?_ ?_ ?_ ?_).2
    · refine Filter.Eventually.of_forall fun X => ?_
      have hc : Continuous (G X) := by
        change Continuous fun t => Function.uncurry L (t, γ x₀ X t)
        fun_prop
      exact hc.aestronglyMeasurable
    · have hc : Continuous (G x₁) := by
        change Continuous fun t => Function.uncurry L (t, γ x₀ x₁ t)
        fun_prop
      exact hc.intervalIntegrable 0 1
    · have hc : Continuous (G' x₁) := by
        change Continuous fun t =>
          t * Function.uncurry L_q (t, γ x₀ x₁ t) + Function.uncurry L_v (t, γ x₀ x₁ t)
        fun_prop
      exact hc.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t ht X hX => ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact hmax (Set.mk_mem_prod (Ioc_subset_Icc_self ht) hX)
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun t _ X _ => ?_
      have h1 : HasDerivAt (fun U => x₀ + t * (U - x₀)) t X :=
        ((hasDerivAt_const X x₀).add ((hasDerivAt_const X t).mul ((hasDerivAt_id X).sub (hasDerivAt_const X x₀)))).congr_deriv
          (by simp)
      have h2 : HasDerivAt (fun U => U - x₀) 1 X :=
        ((hasDerivAt_id X).sub (hasDerivAt_const X x₀)).congr_deriv (by simp)
      refine ((hL_diff t (x₀ + t * (X - x₀)) (X - x₀)).comp_hasDerivAt X (h1.prodMk h2)).congr_deriv ?_
      simp [G', γ]
      ring
  have hv_cont : Continuous (fun t => L_v t (γ x₀ x₁ t)) := by
    change Continuous fun t => Function.uncurry L_v (t, γ x₀ x₁ t)
    fun_prop
  have hq_cont : Continuous (fun t => L_q t (γ x₀ x₁ t)) := by
    change Continuous fun t => Function.uncurry L_q (t, γ x₀ x₁ t)
    fun_prop
  constructor
  · have hftc : (∫ t in (0 : ℝ)..1, (1 - t) * L_q t (γ x₀ x₁ t) - L_v t (γ x₀ x₁ t)) =
        (1 - 1) * L_v 1 (γ x₀ x₁ 1) - (1 - 0) * L_v 0 (γ x₀ x₁ 0) := by
      refine integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (((continuous_const.sub continuous_id).mul hv_cont).continuousOn) ?_ ?_
      · intro t ht
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by simp)
        refine (h1.mul (hEL x₀ x₁ t (Ioo_subset_Icc_self ht))).congr_deriv ?_
        simp [γ]; ring
      · exact ((continuous_const.sub continuous_id).mul hq_cont |>.sub hv_cont).intervalIntegrable 0 1
    have huniq := hS_d1.unique hint_d1
    rw [hftc] at huniq
    simp only [γ, sub_self, zero_mul, sub_zero, one_mul, add_zero] at huniq
    linarith
  · have hftc : (∫ t in (0 : ℝ)..1, t * L_q t (γ x₀ x₁ t) + L_v t (γ x₀ x₁ t)) =
        1 * L_v 1 (γ x₀ x₁ 1) - 0 * L_v 0 (γ x₀ x₁ 0) := by
      refine integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        ((continuous_id.mul hv_cont).continuousOn) ?_ ?_
      · intro t ht
        refine ((hasDerivAt_id t).mul (hEL x₀ x₁ t (Ioo_subset_Icc_self ht))).congr_deriv ?_
        simp [γ]; ring
      · exact ((continuous_id.mul hq_cont).add hv_cont).intervalIntegrable 0 1
    have huniq := hS_d2.unique hint_d2
    rw [hftc] at huniq
    simp only [γ, one_mul, zero_mul, sub_zero, add_sub_cancel] at huniq
    exact huniq.symm

theorem OMA.solution : type_of% @OMA.S_mo_233326.main := by
  intro F S L L_q L_v v H X_H φ _hTwist hS hL_cont hLq_cont hLv_cont hL_diff hEL hS_eq
    hv_inv hv_left hv_diff hH_def hXH hLip hφ0 hφ_deriv z
  rcases z with ⟨x₀, y₀⟩
  set x₁ := (F (x₀, y₀)).1
  set y₁ := (F (x₀, y₀)).2
  obtain ⟨hp0, hp1⟩ := straight_line_momentum_endpoints hS hL_cont hLq_cont hLv_cont hL_diff hEL hS_eq x₀ y₀
  let ψ : ℝ → ℝ × ℝ := fun t => (x₀ + t * (x₁ - x₀), L_v t (x₀ + t * (x₁ - x₀), x₁ - x₀))
  have hψ0 : ψ 0 = φ 0 (x₀, y₀) := by
    rw [hφ0]; simpa [ψ] using hp0
  have hψ1 : ψ 1 = F (x₀, y₀) := by
    simp only [ψ, one_mul, add_sub_cancel]
    exact Prod.ext rfl hp1
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (X_H t (ψ t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => x₀ + s * (x₁ - x₀)) (x₁ - x₀) t :=
      ((hasDerivAt_const t x₀).add ((hasDerivAt_id t).mul (hasDerivAt_const t (x₁ - x₀)))).congr_deriv
        (by simp)
    have h2 := hEL x₀ x₁ t ht
    have hXH_eval : X_H t (ψ t) = (x₁ - x₀, L_q t (x₀ + t * (x₁ - x₀), x₁ - x₀)) := by
      rw [legendre_hamilton_vec hL_diff hv_inv hv_diff hH_def hXH]
      simp only [hv_left t (x₀ + t * (x₁ - x₀)) (x₁ - x₀)]
    rw [hXH_eval]
    exact h1.prodMk h2
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    fun t ht => (hψ_deriv t ht).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn (fun t => φ t (x₀, y₀)) (Icc 0 1) :=
    fun t ht => (hφ_deriv (x₀, y₀) t ht).continuousAt.continuousWithinAt
  have hIcc_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  rcases isCompact_Icc.exists_isMaxOn hIcc_ne hψ_cont.norm with ⟨t₁, _, ht₁⟩
  rcases isCompact_Icc.exists_isMaxOn hIcc_ne hφ_cont.norm with ⟨t₂, _, ht₂⟩
  let R : ℝ := max ‖ψ t₁‖ ‖φ t₂ (x₀, y₀)‖
  rcases hLip R with ⟨K, hK⟩
  have heq : EqOn ψ (fun t => φ t (x₀, y₀)) (Icc 0 1) :=
    ODE_solution_unique_of_mem_Icc_right
      (fun t ht => hK t (Ico_subset_Icc_self ht))
      hψ_cont
      (fun t ht => (hψ_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => mem_closedBall_zero_iff.mpr ((ht₁ (Ico_subset_Icc_self ht)).trans (le_max_left _ _)))
      hφ_cont
      (fun t ht => (hφ_deriv (x₀, y₀) t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => mem_closedBall_zero_iff.mpr ((ht₂ (Ico_subset_Icc_self ht)).trans (le_max_right _ _)))
      hψ0
  exact (heq ⟨zero_le_one, le_rfl⟩).symm.trans hψ1
