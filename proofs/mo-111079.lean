import OMAStatements.S_mo_111079

namespace OMA.S_mo_111079.Sol

open OMA.S_mo_111079 NormedSpace

lemma phi_inclusion (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X →L[𝕜] X) (x : X) :
    Phi T (inclusionInDoubleDual 𝕜 X x) = inclusionInDoubleDual 𝕜 X (T x) := by
  ext f
  rfl

lemma range_inclusion_closed (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] :
    IsClosed (Set.range (inclusionInDoubleDual 𝕜 X)) := by
  change @IsClosed _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace
    (Set.range (inclusionInDoubleDual 𝕜 X))
  rw [← @closure_subset_iff_isClosed _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace]
  intro φ hφ
  rw [Metric.mem_closure_iff] at hφ
  have hx_ex : ∀ n : ℕ, ∃ x : X, dist φ (inclusionInDoubleDual 𝕜 X x) < 1 / (n + 1 : ℝ) := by
    intro n
    obtain ⟨b, ⟨x, rfl⟩, hb⟩ := hφ (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨x, hb⟩
  choose x hx using hx_ex
  have hdist_J : ∀ a b : X,
      dist (inclusionInDoubleDual 𝕜 X a) (inclusionInDoubleDual 𝕜 X b) = dist a b := by
    intro a b
    exact (inclusionInDoubleDualLi 𝕜 (E := X)).dist_map a b
  have hcauchy_x : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [← hdist_J (x m) (x n)]
    have h1 : dist φ (inclusionInDoubleDual 𝕜 X (x m)) < ε / 2 := by
      refine (hx m).trans_le (le_trans ?_ hN.le)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
    have h2 : dist φ (inclusionInDoubleDual 𝕜 X (x n)) < ε / 2 := by
      refine (hx n).trans_le (le_trans ?_ hN.le)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    calc dist (inclusionInDoubleDual 𝕜 X (x m)) (inclusionInDoubleDual 𝕜 X (x n))
        ≤ dist (inclusionInDoubleDual 𝕜 X (x m)) φ +
            dist φ (inclusionInDoubleDual 𝕜 X (x n)) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by rw [dist_comm _ φ]; linarith
      _ = ε := by ring
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy_x
  have hzero : dist φ (inclusionInDoubleDual 𝕜 X x₀) = 0 := by
    refine le_antisymm ?_ dist_nonneg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    rw [Metric.tendsto_atTop] at hx₀
    obtain ⟨N₁, hN₁⟩ := hx₀ (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
    let n := max N₁ N₂
    have h1 : dist φ (inclusionInDoubleDual 𝕜 X (x n)) < ε / 2 := by
      refine (hx n).trans_le (le_trans ?_ hN₂.le)
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (le_max_right _ _))
    have h2 : dist (inclusionInDoubleDual 𝕜 X (x n)) (inclusionInDoubleDual 𝕜 X x₀) < ε / 2 := by
      rw [hdist_J]
      exact hN₁ n (le_max_left _ _)
    calc dist φ (inclusionInDoubleDual 𝕜 X x₀)
        ≤ dist φ (inclusionInDoubleDual 𝕜 X (x n)) +
            dist (inclusionInDoubleDual 𝕜 X (x n)) (inclusionInDoubleDual 𝕜 X x₀) :=
          dist_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  exact ⟨x₀, (dist_eq_zero.mp hzero).symm⟩

lemma disproof_core (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (hsurj : ¬ Function.Surjective (inclusionInDoubleDual 𝕜 X)) :
    ¬ (Dense (Set.range fun T : X →L[𝕜] X =>
          ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜)
            (StrongDual 𝕜 (StrongDual 𝕜 X)) (StrongDual 𝕜 (StrongDual 𝕜 X)) (Phi T)) ∨
       Dense (Set.range fun T : X →L[𝕜] X =>
          (ContinuousLinearMapWOT.ofCLM (Phi T) :
            StrongDual 𝕜 (StrongDual 𝕜 X) →WOT[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)))) := by
  intro hdense
  let J : X →ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) := inclusionInDoubleDualLi 𝕜
  have hx0 : ∃ x₀ : X, x₀ ≠ 0 := by
    by_contra h
    have h0 : ∀ x : X, x = 0 := fun x => by_contra fun hx => h ⟨x, hx⟩
    have : Subsingleton X := ⟨fun a b => by rw [h0 a, h0 b]⟩
    have : Subsingleton (StrongDual 𝕜 X) := ⟨fun f g => by ext x; rw [h0 x]; simp⟩
    have : Subsingleton (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
      ⟨fun φ₁ φ₂ => by ext f; rw [Subsingleton.elim f 0]; simp⟩
    exact hsurj fun φ => ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨x₀, hx₀⟩ := hx0
  have hφ₀ : ∃ φ₀ : StrongDual 𝕜 (StrongDual 𝕜 X),
      φ₀ ∉ Set.range (inclusionInDoubleDual 𝕜 X) := by
    by_contra h
    apply hsurj
    intro φ
    by_contra h'
    exact h ⟨φ, h'⟩
  obtain ⟨φ₀, hφ₀⟩ := hφ₀
  let S : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
    LinearMap.range (inclusionInDoubleDual 𝕜 X).toLinearMap
  have hS_set : (S : Set (StrongDual 𝕜 (StrongDual 𝕜 X))) =
      Set.range (inclusionInDoubleDual 𝕜 X) := rfl
  have hS_closed : IsClosed (S : Set (StrongDual 𝕜 (StrongDual 𝕜 X))) := by
    rw [hS_set]
    exact range_inclusion_closed 𝕜 X
  have hS_conv : Convex ℝ (S : Set (StrongDual 𝕜 (StrongDual 𝕜 X))) :=
    (S.restrictScalars ℝ).convex
  have : ContinuousSMul ℝ (StrongDual 𝕜 (StrongDual 𝕜 X)) := IsScalarTower.continuousSMul 𝕜
  obtain ⟨f, u, hfu, hfb⟩ :=
    geometric_hahn_banach_point_closed hS_conv hS_closed (by rwa [hS_set])
  have hf_vanish : ∀ b ∈ S, f b = 0 := by
    intro b hb
    by_contra hfb0
    let r : ℝ := (u - 1) / f b
    have hrb : r • b ∈ S := (S.restrictScalars ℝ).smul_mem r hb
    have h1 := hfb (r • b) hrb
    have h2 : f (r • b) = u - 1 := by
      rw [map_smul, smul_eq_mul]
      dsimp only [r]
      field_simp [hfb0]
    linarith
  have hu_neg : u < 0 := by
    have h0 := hfb 0 S.zero_mem
    simpa using h0
  have hf_phi0 : f φ₀ ≠ 0 := by linarith
  let ψ_lin : StrongDual 𝕜 (StrongDual 𝕜 X) →ₗ[𝕜] 𝕜 :=
    Module.Dual.extendRCLike (𝕜 := 𝕜) (F := StrongDual 𝕜 (StrongDual 𝕜 X)) f.toLinearMap
  let ψ : StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
    { toLinearMap := ψ_lin
      cont := by
        change Continuous (ψ_lin : StrongDual 𝕜 (StrongDual 𝕜 X) → 𝕜)
        have heq : (ψ_lin : StrongDual 𝕜 (StrongDual 𝕜 X) → 𝕜) =
            fun y => (f y : 𝕜) - RCLike.I * (f ((RCLike.I : 𝕜) • y) : 𝕜) := by
          ext y
          exact Module.Dual.extendRCLike_apply (𝕜 := 𝕜) (F := StrongDual 𝕜 (StrongDual 𝕜 X))
            f.toLinearMap y
        rw [heq]
        have h1 : Continuous fun y : StrongDual 𝕜 (StrongDual 𝕜 X) => (f y : 𝕜) :=
          RCLike.continuous_ofReal.comp f.continuous
        have h2 : Continuous fun y : StrongDual 𝕜 (StrongDual 𝕜 X) =>
            RCLike.I * (f ((RCLike.I : 𝕜) • y) : 𝕜) :=
          continuous_const.mul (RCLike.continuous_ofReal.comp
            (f.continuous.comp (continuous_const_smul (RCLike.I : 𝕜))))
        exact h1.sub h2 }
  have hψ_vanish : ∀ x : X, ψ (inclusionInDoubleDual 𝕜 X x) = 0 := by
    intro x
    have hxS : inclusionInDoubleDual 𝕜 X x ∈ S := ⟨x, rfl⟩
    have hIxS : (RCLike.I : 𝕜) • inclusionInDoubleDual 𝕜 X x ∈ S := S.smul_mem _ hxS
    change ψ_lin (inclusionInDoubleDual 𝕜 X x) = 0
    dsimp only [ψ_lin]
    rw [Module.Dual.extendRCLike_apply (𝕜 := 𝕜) (F := StrongDual 𝕜 (StrongDual 𝕜 X))
      f.toLinearMap]
    change (f (inclusionInDoubleDual 𝕜 X x) : 𝕜) -
      RCLike.I * (f ((RCLike.I : 𝕜) • inclusionInDoubleDual 𝕜 X x) : 𝕜) = 0
    rw [hf_vanish _ hxS, hf_vanish _ hIxS]
    simp
  have hψ_phi0 : ψ φ₀ ≠ 0 := by
    intro hzero
    have hre : RCLike.re (ψ φ₀) = 0 := by rw [hzero, map_zero]
    have hre2 : RCLike.re (ψ φ₀) = f φ₀ := by
      change RCLike.re (ψ_lin φ₀) = f φ₀
      dsimp only [ψ_lin]
      rw [Module.Dual.extendRCLike_apply (𝕜 := 𝕜) (F := StrongDual 𝕜 (StrongDual 𝕜 X))
        f.toLinearMap]
      change RCLike.re ((f φ₀ : 𝕜) - RCLike.I * (f ((RCLike.I : 𝕜) • φ₀) : 𝕜)) = f φ₀
      simp [RCLike.mul_re, RCLike.ofReal_im, RCLike.ofReal_re]
    exact hf_phi0 (hre2.symm.trans hre)
  have hJx₀_norm : ‖J x₀‖ ≠ 0 := by
    rw [J.norm_map]
    exact norm_ne_zero_iff.mpr hx₀
  obtain ⟨η, _, hη⟩ := exists_dual_vector 𝕜 (J x₀) hJx₀_norm
  let S₀ : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) := η.smulRight φ₀
  have hS₀_val : ψ (S₀ (inclusionInDoubleDual 𝕜 X x₀)) ≠ 0 := by
    have hJeq : inclusionInDoubleDual 𝕜 X x₀ = J x₀ := rfl
    rw [hJeq]
    simp only [S₀, ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul]
    rw [hη]
    exact mul_ne_zero (by exact_mod_cast hJx₀_norm) hψ_phi0
  rcases hdense with hsot | hwot
  · let U : Set (StrongDual 𝕜 (StrongDual 𝕜 X) →Lₚₜ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)) :=
      {A | ψ (A (inclusionInDoubleDual 𝕜 X x₀)) ≠ 0}
    have hcont : Continuous fun A : StrongDual 𝕜 (StrongDual 𝕜 X) →Lₚₜ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) =>
        ψ (A (inclusionInDoubleDual 𝕜 X x₀)) := by
      refine ψ.continuous.comp ?_
      fun_prop
    have hU_open : IsOpen U := isOpen_ne.preimage hcont
    have hU_ne : U.Nonempty := by
      refine ⟨ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) _ _ S₀, ?_⟩
      change ψ ((ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) _ _ S₀)
        (inclusionInDoubleDual 𝕜 X x₀)) ≠ 0
      rw [ContinuousLinearMap.toPointwiseConvergenceCLM_apply]
      exact hS₀_val
    obtain ⟨A, hAU, ⟨T, rfl⟩⟩ := hsot.inter_open_nonempty U hU_open hU_ne
    have h1 : ψ (Phi T (inclusionInDoubleDual 𝕜 X x₀)) = 0 := by
      rw [phi_inclusion, hψ_vanish]
    exact hAU h1
  · let U : Set (StrongDual 𝕜 (StrongDual 𝕜 X) →WOT[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)) :=
      {A | ψ (A (inclusionInDoubleDual 𝕜 X x₀)) ≠ 0}
    have hcont : Continuous fun A : StrongDual 𝕜 (StrongDual 𝕜 X) →WOT[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) =>
        ψ (A (inclusionInDoubleDual 𝕜 X x₀)) :=
      @ContinuousLinearMapWOT.continuous_dual_apply 𝕜 𝕜 _ _ (RingHom.id 𝕜)
        (StrongDual 𝕜 (StrongDual 𝕜 X)) (StrongDual 𝕜 (StrongDual 𝕜 X))
        ContinuousLinearMap.addCommGroup ContinuousLinearMap.topologicalSpace ContinuousLinearMap.module
        ContinuousLinearMap.addCommGroup ContinuousLinearMap.topologicalSpace ContinuousLinearMap.module
        inferInstance inferInstance (inclusionInDoubleDual 𝕜 X x₀) ψ
    have hU_open : IsOpen U := isOpen_ne.preimage hcont
    let S₀_wot : StrongDual 𝕜 (StrongDual 𝕜 X) →WOT[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
      ContinuousLinearMapWOT.ofCLM S₀
    have hU_ne : U.Nonempty := by
      refine ⟨S₀_wot, ?_⟩
      change ψ (S₀_wot (inclusionInDoubleDual 𝕜 X x₀)) ≠ 0
      rw [ContinuousLinearMapWOT.ofCLM_apply]
      exact hS₀_val
    obtain ⟨A, hAU, ⟨T, rfl⟩⟩ := hwot.inter_open_nonempty U hU_open hU_ne
    have h1 : ψ (Phi T (inclusionInDoubleDual 𝕜 X x₀)) = 0 := by
      rw [phi_inclusion, hψ_vanish]
    exact hAU h1

end OMA.S_mo_111079.Sol

open OMA.S_mo_111079.Sol in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_111079.main) := by
  rintro ⟨𝕜, X, _, _, _, _, hsurj, hdense⟩
  exact disproof_core 𝕜 X hsurj hdense
