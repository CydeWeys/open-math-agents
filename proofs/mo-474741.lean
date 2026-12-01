import OMAStatements.S_mo_474741

open OMA.S_mo_474741
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_474741.main := by
  intro H
  let L₀ : V 1 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  let L₁ : ℝ →L[ℝ] V 1 := ContinuousLinearMap.pi (fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)
  let Lz : V 1 × V 1 × V 1 →L[ℝ] V 1 :=
    (ContinuousLinearMap.snd ℝ (V 1) (V 1)).comp (ContinuousLinearMap.snd ℝ (V 1) (V 1 × V 1))
  let Lx₀ : V 1 × V 1 × V 1 →L[ℝ] ℝ := L₀.comp (ContinuousLinearMap.fst ℝ (V 1) (V 1 × V 1))
  let f : V 1 × V 1 × V 1 → V 1 := fun p => Lz p - L₁ (Lx₀ p ^ 2)
  have hf_an : AnalyticAt ℝ f 0 :=
    (Lz.analyticAt 0).sub ((L₁.analyticAt _).comp ((Lx₀.analyticAt 0).pow 2))
  have hf0 : f 0 = 0 := by simp [f]
  have hX : ∃ X : V 1 →L[ℝ] V 1,
      fderiv ℝ (fun x : V 1 => f (x, 0, 0)) 0 +
        (fderiv ℝ (fun y : V 1 => f (0, y, 0)) 0).comp X +
        (fderiv ℝ (fun z : V 1 => f (0, 0, z)) 0).comp (X.comp X) = 0 := by
    refine ⟨0, ?_⟩
    have hfx : fderiv ℝ (fun x : V 1 => f (x, 0, 0)) 0 = 0 := by
      have h1 : HasFDerivAt (fun x : V 1 => (L₀ x) ^ 2) ((2 * (L₀ 0) ^ 1) • L₀) 0 :=
        (hasDerivAt_pow 2 (L₀ 0)).comp_hasFDerivAt 0 L₀.hasFDerivAt
      have h1' : HasFDerivAt (fun x : V 1 => (L₀ x) ^ 2) (0 : V 1 →L[ℝ] ℝ) 0 := by
        simpa using h1
      have h2 : HasFDerivAt (fun x : V 1 => f (x, 0, 0)) (0 : V 1 →L[ℝ] V 1) 0 := by
        have h_eq : (fun x : V 1 => f (x, 0, 0)) = fun x => (-L₁) ((L₀ x) ^ 2) := by
          ext x i
          simp [f, Lz, Lx₀, L₁, L₀]
        rw [h_eq]
        simpa using (((-L₁ : ℝ →L[ℝ] V 1).hasFDerivAt (x := (L₀ 0) ^ 2)).comp 0 h1')
      exact h2.fderiv
    simp [hfx]
  obtain ⟨φ, hφ_an, hφ0, hφ_eq⟩ := H 1 f hf_an hf0 hX
  let g : ℝ → ℝ := fun t => L₀ (φ (L₁ t))
  have hφ_an' : AnalyticAt ℝ φ (L₁ 0) := by simpa using hφ_an
  have hg_an : AnalyticAt ℝ g 0 := (L₀.analyticAt _).comp (hφ_an'.comp (L₁.analyticAt 0))
  have hg0 : g 0 = 0 := by simp [g, hφ0]
  have hv_eq (v : V 1) : L₁ (L₀ v) = v := by
    ext i
    simp [L₁, L₀, Subsingleton.elim i 0]
  have hgg : ∀ᶠ t in 𝓝 (0 : ℝ), g (g t) = t ^ 2 := by
    have htend : Tendsto L₁ (𝓝 (0 : ℝ)) (𝓝 (0 : V 1)) := by
      simpa [ContinuousAt] using L₁.continuous.continuousAt (x := 0)
    filter_upwards [htend.eventually hφ_eq] with t ht
    have ht0 : f (L₁ t, φ (L₁ t), φ (φ (L₁ t))) 0 = 0 := congrFun ht 0
    have hφL : φ (L₁ t) = L₁ (g t) := (hv_eq (φ (L₁ t))).symm
    change Lz (L₁ t, φ (L₁ t), φ (φ (L₁ t))) 0 - L₁ (Lx₀ (L₁ t, φ (L₁ t), φ (φ (L₁ t))) ^ 2) 0 = 0 at ht0
    rw [hφL] at ht0
    dsimp [Lz, Lx₀, L₁, L₀] at ht0
    simp only [g, L₀, L₁] at ht0 ⊢
    change φ (fun _ => φ (fun _ => t) 0) 0 - t ^ 2 = 0 at ht0
    change φ (fun _ => φ (fun _ => t) 0) 0 = t ^ 2
    linarith
  have hderiv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv g (g t) * deriv g t = 2 * t := by
    have h_ev_an : ∀ᶠ t in 𝓝 (0 : ℝ), AnalyticAt ℝ g t := hg_an.eventually_analyticAt
    have h_ev_an_g : ∀ᶠ t in 𝓝 (0 : ℝ), AnalyticAt ℝ g (g t) := by
      have hg_cont : ContinuousAt g 0 := hg_an.continuousAt
      rw [← hg0] at h_ev_an
      exact hg_cont.eventually h_ev_an
    have h_ev_eq : ∀ᶠ t in 𝓝 (0 : ℝ), (fun s => g (g s)) =ᶠ[𝓝 t] (fun s => s ^ 2) :=
      eventually_eventually_nhds.2 hgg
    filter_upwards [h_ev_an, h_ev_an_g, h_ev_eq] with t h1 h2 heq
    have hd : HasDerivAt (fun s => g (g s)) (deriv g (g t) * deriv g t) t :=
      h2.differentiableAt.hasDerivAt.comp t h1.differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hdeq : deriv (fun s => g (g s)) t = deriv (fun s : ℝ => s ^ 2) t := heq.deriv_eq
    rw [hd.deriv, hd2.deriv] at hdeq
    exact hdeq
  have hg'0 : deriv g 0 = 0 := by
    have h0 := hderiv_ev.self_of_nhds
    rw [hg0] at h0
    nlinarith
  have hg'_an : AnalyticAt ℝ (deriv g) 0 := hg_an.deriv
  have hg'_an' : AnalyticAt ℝ (deriv g) (g 0) := by simpa [hg0] using hg'_an
  have hd_lhs : deriv (fun t => deriv g (g t) * deriv g t) 0 = 0 := by
    have hd_comp : HasDerivAt (fun t => deriv g (g t)) (deriv (deriv g) (g 0) * deriv g 0) 0 :=
      hg'_an'.differentiableAt.hasDerivAt.comp 0 hg_an.differentiableAt.hasDerivAt
    have hd_mul := (hd_comp.mul hg'_an.differentiableAt.hasDerivAt).deriv
    change deriv (fun t => deriv g (g t) * deriv g t) 0 = _ at hd_mul
    rw [hd_mul, hg0, hg'0]
    ring
  have hd_rhs : deriv (fun t : ℝ => 2 * t) 0 = 2 := by
    simp
  have h_final : deriv (fun t => deriv g (g t) * deriv g t) 0 = deriv (fun t : ℝ => 2 * t) 0 :=
    Filter.EventuallyEq.deriv_eq hderiv_ev
  rw [hd_lhs, hd_rhs] at h_final
  norm_num at h_final
