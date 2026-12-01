import OMAStatements.S_mo_90509
import Mathlib

open OMA.S_mo_90509
open scoped ContDiff Topology

private noncomputable def phi (p : Plane) : ℝ :=
  (1 / 2 : ℝ) * p.1 ^ 2 + p.2 ^ 2 + p.1 ^ 2 * p.2

private lemma phi_contDiff : ContDiff ℝ ∞ phi := by
  unfold phi
  fun_prop

private lemma phi_isLocalMin : IsLocalMin phi 0 := by
  have hmem : {p : Plane | |p.2| < 1 / 2} ∈ 𝓝 (0 : Plane) := by
    refine IsOpen.mem_nhds ?_ (by simp)
    exact isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  filter_upwards [hmem] with p hp
  have hp2 : -(1 / 2 : ℝ) < p.2 := (abs_lt.mp hp).1
  simp only [phi, Prod.fst_zero, Prod.snd_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero]
  have h1 : 0 ≤ p.1 ^ 2 * (1 / 2 + p.2) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ p.2 ^ 2 := sq_nonneg _
  linarith

private lemma hasFDerivAt_phi (p : Plane) :
    HasFDerivAt phi
      ((p.1 + 2 * p.1 * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2 + p.1 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : Plane => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : Plane => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h1sq : HasFDerivAt (fun q : Plane => q.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (h1.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have h2sq : HasFDerivAt (fun q : Plane => q.2 ^ 2)
      ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (h2.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have hm1 : HasFDerivAt (fun q : Plane => (1 / 2 : ℝ) * q.1 ^ 2)
      ((1 / 2 : ℝ) • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := h1sq.const_mul (1 / 2)
  have hm2 : HasFDerivAt (fun q : Plane => q.1 ^ 2 * q.2)
      (p.1 ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ +
        p.2 • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := h1sq.mul h2
  refine ((hm1.add h2sq).add hm2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

private lemma grad_phi (p : Plane) :
    grad phi p = (p.1 + 2 * p.1 * p.2, 2 * p.2 + p.1 ^ 2) := by
  simp only [grad, (hasFDerivAt_phi p).fderiv]
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    add_apply, smul_apply]
  ext <;> ring

private noncomputable def A : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_grad_phi_zero : HasFDerivAt (grad phi) A 0 := by
  have hgrad : grad phi = fun q : Plane => (q.1 + 2 * q.1 * q.2, 2 * q.2 + q.1 ^ 2) :=
    funext grad_phi
  rw [hgrad]
  have h1 : HasFDerivAt (fun q : Plane => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : Plane => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := hasFDerivAt_snd
  have hm : HasFDerivAt (fun q : Plane => 2 * q.1 * q.2) 0 0 :=
    ((h1.const_mul (2 : ℝ)).mul h2).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have h1sq : HasFDerivAt (fun q : Plane => q.1 ^ 2) 0 0 :=
    (h1.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have hc1 : HasFDerivAt (fun q : Plane => q.1 + 2 * q.1 * q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
    (h1.add hm).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have hc2 : HasFDerivAt (fun q : Plane => 2 * q.2 + q.1 ^ 2)
      ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
    ((h2.const_mul (2 : ℝ)).add h1sq).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  exact hc1.prodMk hc2

private lemma A_bijective : Function.Bijective A := by
  refine ⟨fun p q hpq => ?_, fun y => ⟨(y.1, y.2 / 2), ?_⟩⟩
  · have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    simp only [A, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul] at h1 h2
    ext <;> linarith
  · simp only [A, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul]
    ext <;> ring

private lemma hasDerivAt_id_mul_of_continuousAt {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun x => x * g x) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Filter.Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  simp only [zero_add, zero_mul, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ hx0]

theorem OMA.solution : type_of% @OMA.S_mo_90509.main := by
  refine ⟨phi, phi_contDiff, phi_isLocalMin, ?_, ?_⟩
  · rw [hasFDerivAt_grad_phi_zero.fderiv]
    exact A_bijective
  · rintro ⟨U, h, hUopen, h0U, hCont, h0, hBij, hEq⟩
    let h₂ : Plane → ℝ := fun p => (h p).2
    have hCont2 : ContDiffOn ℝ ∞ h₂ U :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp_contDiffOn hCont
    let γ : ℝ → Plane := fun x => (x, 0)
    have hγCont : ContDiff ℝ ∞ γ := contDiff_id.prodMk contDiff_const
    have hU0 : U ∈ 𝓝 (γ 0) := by
      change U ∈ 𝓝 (0 : Plane)
      exact hUopen.mem_nhds h0U
    have hγ_nhds : ∀ᶠ x in 𝓝 (0 : ℝ), γ x ∈ U :=
      hγCont.continuous.continuousAt.preimage_mem_nhds hU0
    have hCont2_at : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ h₂ (γ x) := by
      filter_upwards [hγ_nhds] with x hx
      exact hCont2.contDiffAt (hUopen.mem_nhds hx)
    let f : ℝ → ℝ := h₂ ∘ γ
    let ψ : ℝ → ℝ := fun x => fderiv ℝ h₂ (γ x) (0, 1)
    have hfCont : ContDiffAt ℝ ∞ f 0 :=
      ContDiffAt.comp 0 (hCont2.contDiffAt hU0) hγCont.contDiffAt
    have hψCont : ContDiffAt ℝ ∞ ψ 0 := by
      have hfderiv : ContDiffAt ℝ ∞ (fderiv ℝ h₂) (γ 0) :=
        (hCont2.contDiffAt hU0).fderiv_right (m := ∞) (by simp)
      have hcomp := ContDiffAt.comp 0 hfderiv hγCont.contDiffAt
      exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.contDiffAt.comp 0 hcomp
    have hderiv_f : ∀ᶠ x in 𝓝 (0 : ℝ),
        HasDerivAt f (fderiv ℝ h₂ (γ x) (1, 0)) x := by
      filter_upwards [hCont2_at] with x hx
      have hdiff2 : HasFDerivAt h₂ (fderiv ℝ h₂ (γ x)) (γ x) :=
        (hx.differentiableAt (by simp)).hasFDerivAt
      have hdiffγ : HasDerivAt γ (1, 0) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x 0)
      exact hdiff2.comp_hasDerivAt x hdiffγ
    have hode : ∀ᶠ x in 𝓝 (0 : ℝ), x * deriv f x + x ^ 2 * ψ x = 2 * f x := by
      filter_upwards [hγ_nhds, hCont2_at, hderiv_f] with x hx hcx hdx
      have hrel := congrArg Prod.snd (hEq (γ x) hx)
      have hX : grad phi (γ x) = (x, x ^ 2) := by
        simp [grad_phi, γ]
      have hderivX0 : (fderiv ℝ (grad phi) 0 (h (γ x))).2 = 2 * f x := by
        rw [hasFDerivAt_grad_phi_zero.fderiv]
        simp [A, f, h₂]
      have hfderiv_h2 : fderiv ℝ h₂ (γ x) =
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ h (γ x)) := by
        have hch : ContDiffAt ℝ ∞ h (γ x) := (hCont.contDiffAt (hUopen.mem_nhds hx))
        have hdh : HasFDerivAt h (fderiv ℝ h (γ x)) (γ x) :=
          (hch.differentiableAt (by simp)).hasFDerivAt
        exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (γ x) hdh).fderiv
      have hsplit : (fderiv ℝ h (γ x) (x, x ^ 2)).2 =
          x * fderiv ℝ h₂ (γ x) (1, 0) + x ^ 2 * fderiv ℝ h₂ (γ x) (0, 1) := by
        have hvec : (x, x ^ 2) = x • ((1 : ℝ), (0 : ℝ)) + x ^ 2 • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        change ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ h (γ x))) (x, x ^ 2) = _
        rw [← hfderiv_h2, hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hX, hderivX0, hsplit] at hrel
      rwa [← hdx.deriv] at hrel
    have hf_deriv_cont : ContDiffAt ℝ ∞ (deriv f) 0 := by
      have h_eq : deriv f = fun x => fderiv ℝ f x 1 := rfl
      rw [h_eq]
      have hf1 : ContDiffAt ℝ ∞ (fderiv ℝ f) 0 := hfCont.fderiv_right (m := ∞) (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0 hf1
    have hf_dderiv_cont : ContDiffAt ℝ ∞ (deriv (deriv f)) 0 := by
      have h_eq : deriv (deriv f) = fun x => fderiv ℝ (deriv f) x 1 := rfl
      rw [h_eq]
      have hf2 : ContDiffAt ℝ ∞ (fderiv ℝ (deriv f)) 0 :=
        hf_deriv_cont.fderiv_right (m := ∞) (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0 hf2
    have hψ_deriv_cont : ContDiffAt ℝ ∞ (deriv ψ) 0 := by
      have h_eq : deriv ψ = fun x => fderiv ℝ ψ x 1 := rfl
      rw [h_eq]
      have hψ1 : ContDiffAt ℝ ∞ (fderiv ℝ ψ) 0 := hψCont.fderiv_right (m := ∞) (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0 hψ1
    have hderiv_f0 : deriv f 0 = 0 := by
      let g₁ : ℝ → ℝ := fun x => deriv f x + x * ψ x
      have hg₁ : ContinuousAt g₁ 0 :=
        hf_deriv_cont.continuousAt.add (continuousAt_id.mul hψCont.continuousAt)
      have hd1 : HasDerivAt (fun x => x * g₁ x) (g₁ 0) 0 :=
        hasDerivAt_id_mul_of_continuousAt hg₁
      have hd2 : HasDerivAt (fun x => 2 * f x) (2 * deriv f 0) 0 :=
        (hfCont.differentiableAt (by simp)).hasDerivAt.const_mul 2
      have hev : (fun x => x * g₁ x) =ᶠ[𝓝 0] (fun x => 2 * f x) := by
        filter_upwards [hode] with x hx
        dsimp [g₁]
        linarith
      have heq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
      dsimp [g₁] at heq
      linarith
    have hode2 : ∀ᶠ x in 𝓝 (0 : ℝ),
        x * (deriv (deriv f) x + 2 * ψ x + x * deriv ψ x) = deriv f x := by
      have hf_ev : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ f x :=
        ((hfCont.of_le (by simp : (1 : ℕ∞) ≤ ∞)).eventually (by simp)).mono
          fun x hx => hx.differentiableAt (by simp)
      have hfd_ev : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ (deriv f) x :=
        ((hf_deriv_cont.of_le (by simp : (1 : ℕ∞) ≤ ∞)).eventually (by simp)).mono
          fun x hx => hx.differentiableAt (by simp)
      have hψ_ev : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ x :=
        ((hψCont.of_le (by simp : (1 : ℕ∞) ≤ ∞)).eventually (by simp)).mono
          fun x hx => hx.differentiableAt (by simp)
      have hode_eq : (fun t => t * deriv f t + t ^ 2 * ψ t) =ᶠ[𝓝 0] (fun t => 2 * f t) := hode
      have hdeq : ∀ᶠ x in 𝓝 (0 : ℝ),
          deriv (fun t => t * deriv f t + t ^ 2 * ψ t) x = deriv (fun t => 2 * f t) x :=
        hode_eq.eventuallyEq_nhds.mono fun x hx => hx.deriv_eq
      filter_upwards [hf_ev, hfd_ev, hψ_ev, hdeq] with x hfx hfdx hψx hdx
      have hd_lhs : HasDerivAt (fun t => t * deriv f t + t ^ 2 * ψ t)
          (1 * deriv f x + x * deriv (deriv f) x + (2 * x ^ (2 - 1) * 1 * ψ x + x ^ 2 * deriv ψ x))
          x :=
        ((hasDerivAt_id x).mul hfdx.hasDerivAt).add
          (((hasDerivAt_id x).pow 2).mul hψx.hasDerivAt)
      have hd_rhs : HasDerivAt (fun t => 2 * f t) (2 * deriv f x) x :=
        hfx.hasDerivAt.const_mul 2
      rw [hd_lhs.deriv, hd_rhs.deriv] at hdx
      norm_num at hdx
      linarith
    have hψ0 : ψ 0 = 0 := by
      let g₂ : ℝ → ℝ := fun x => deriv (deriv f) x + 2 * ψ x + x * deriv ψ x
      have hg₂ : ContinuousAt g₂ 0 :=
        (hf_dderiv_cont.continuousAt.add (continuousAt_const.mul hψCont.continuousAt)).add
          (continuousAt_id.mul hψ_deriv_cont.continuousAt)
      have hd1 : HasDerivAt (fun x => x * g₂ x) (g₂ 0) 0 :=
        hasDerivAt_id_mul_of_continuousAt hg₂
      have hd2 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
        (hf_deriv_cont.differentiableAt (by simp)).hasDerivAt
      have hode2_eq : (fun x => x * g₂ x) =ᶠ[𝓝 0] deriv f := hode2
      have heq := (hd1.congr_of_eventuallyEq hode2_eq.symm).unique hd2
      dsimp [g₂] at heq
      linarith
    obtain ⟨v, hv⟩ := hBij.2 ((0 : ℝ), (1 : ℝ))
    have hv2 := congrArg Prod.snd hv
    have hfderiv_h2_0 : fderiv ℝ h₂ 0 =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ h 0) := by
      have hch : ContDiffAt ℝ ∞ h 0 := hCont.contDiffAt (hUopen.mem_nhds h0U)
      have hdh : HasFDerivAt h (fderiv ℝ h 0) 0 :=
        (hch.differentiableAt (by simp)).hasFDerivAt
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp 0 hdh).fderiv
    have hder0 : fderiv ℝ h₂ (γ 0) (1, 0) = deriv f 0 := by
      have h0d := hderiv_f.self_of_nhds
      exact h0d.deriv.symm
    have hv_split : (fderiv ℝ h 0 v).2 = v.1 * deriv f 0 + v.2 * ψ 0 := by
      have hvec : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      change ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ h 0)) v = _
      rw [← hfderiv_h2_0]
      conv_lhs => rw [hvec]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change v.1 * fderiv ℝ h₂ (γ 0) (1, 0) + v.2 * ψ 0 = _
      rw [hder0]
    rw [hv_split, hderiv_f0, hψ0] at hv2
    norm_num at hv2
