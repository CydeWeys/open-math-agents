import OMAStatements.S_mo_461217

open OMA.S_mo_461217

namespace OMA.P_mo_461217

private lemma norm_add_le_max (p : ℕ) [Fact p.Prime] (a b : Cp p) :
    ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  refine UniformSpace.Completion.induction_on₂ a b ?_ ?_
  · exact isClosed_le (continuous_norm.comp continuous_add)
      ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd))
  · intro u v
    rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    change padicAlgClAbs p (WithAbs.equiv (padicAlgClAbs p) (u + v)) ≤
      max (padicAlgClAbs p (WithAbs.equiv (padicAlgClAbs p) u))
        (padicAlgClAbs p (WithAbs.equiv (padicAlgClAbs p) v))
    rw [map_add]
    dsimp [padicAlgClAbs]
    simp only [spectralMulAlgNorm_def]
    exact isNonarchimedean_spectralNorm _ _

private lemma norm_add_eq_left_of_gt {p : ℕ} [Fact p.Prime] {a b : Cp p} (h : ‖b‖ < ‖a‖) :
    ‖a + b‖ = ‖a‖ := by
  apply le_antisymm
  · exact le_trans (norm_add_le_max p a b) (max_le le_rfl h.le)
  · have h1 := norm_add_le_max p (a + b) (-b)
    rw [add_neg_cancel_right, norm_neg] at h1
    rcases le_max_iff.1 h1 with hle | hle
    · exact hle
    · linarith

private noncomputable def algClToCp (p : ℕ) [Fact p.Prime] : AlgebraicClosure ℚ_[p] →+* Cp p :=
  UniformSpace.Completion.coeRingHom.comp (WithAbs.equiv (padicAlgClAbs p)).symm.toRingHom

private lemma norm_algClToCp (p : ℕ) [Fact p.Prime] (x : AlgebraicClosure ℚ_[p]) :
    ‖algClToCp p x‖ = spectralNorm ℚ_[p] (AlgebraicClosure ℚ_[p]) x := by
  change ‖(((WithAbs.equiv (padicAlgClAbs p)).symm x : WithAbs (padicAlgClAbs p)) : Cp p)‖ = _
  rw [UniformSpace.Completion.norm_coe]
  change padicAlgClAbs p (WithAbs.equiv (padicAlgClAbs p) ((WithAbs.equiv (padicAlgClAbs p)).symm x)) = _
  rw [RingEquiv.apply_symm_apply]
  dsimp [padicAlgClAbs]
  exact spectralMulAlgNorm_def x

private lemma norm_intCast_cp (p : ℕ) [Fact p.Prime] (n : ℤ) :
    ‖(n : Cp p)‖ = ‖(n : ℚ_[p])‖ := by
  have hcast : (n : Cp p) = algClToCp p (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (n : ℚ_[p])) := by
    rw [map_intCast, map_intCast]
  rw [hcast, norm_algClToCp, spectralNorm_extends]

private lemma norm_natCast_cp (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ‖(n : Cp p)‖ = ‖(n : ℚ_[p])‖ := by
  have h := norm_intCast_cp p (n : ℤ)
  simpa using h

private lemma norm_p_cp (p : ℕ) [Fact p.Prime] : ‖(p : Cp p)‖ = (p : ℝ)⁻¹ := by
  rw [norm_natCast_cp, Padic.norm_p]

private lemma norm_intCast_cp_le_one (p : ℕ) [Fact p.Prime] (n : ℤ) : ‖(n : Cp p)‖ ≤ 1 := by
  rw [norm_intCast_cp]
  exact Padic.norm_int_le_one n

private lemma norm_intCast_cp_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] {a : ℤ}
    (hndvd : ¬ ((p : ℤ) ∣ a)) : ‖(a : Cp p)‖ = 1 := by
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have hcop : IsCoprime (p : ℤ) a := hp_prime.coprime_iff_not_dvd.2 hndvd
  rcases hcop with ⟨s, t, hst⟩
  have heq : ((s : Cp p) * (p : Cp p)) + ((t : Cp p) * (a : Cp p)) = 1 := by
    have h1 := congrArg (Int.cast : ℤ → Cp p) hst
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using h1
  have h1 : (1 : ℝ) ≤ max ‖(s : Cp p) * (p : Cp p)‖ ‖(t : Cp p) * (a : Cp p)‖ := by
    have hnorm := norm_add_le_max p ((s : Cp p) * (p : Cp p)) ((t : Cp p) * (a : Cp p))
    rwa [heq, norm_one] at hnorm
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Fact.out : Nat.Prime p).two_le
  have hsp : ‖(s : Cp p) * (p : Cp p)‖ < 1 := by
    rw [norm_mul, norm_p_cp]
    have hs := norm_intCast_cp_le_one p s
    have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    calc
      ‖(s : Cp p)‖ * (p : ℝ)⁻¹ ≤ 1 * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hs (by positivity)
      _ < 1 := by linarith
  have hta : 1 ≤ ‖(t : Cp p) * (a : Cp p)‖ := by
    rcases le_max_iff.1 h1 with hle | hle
    · linarith
    · exact hle
  have ha_ge : 1 ≤ ‖(a : Cp p)‖ := by
    rw [norm_mul] at hta
    have ht := norm_intCast_cp_le_one p t
    calc
      1 ≤ ‖(t : Cp p)‖ * ‖(a : Cp p)‖ := hta
      _ ≤ 1 * ‖(a : Cp p)‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ = ‖(a : Cp p)‖ := one_mul _
  exact le_antisymm (norm_intCast_cp_le_one p a) ha_ge

private lemma exists_sqrt_p (p : ℕ) [Fact p.Prime] : ∃ c : Cp p, c ^ 2 = (p : Cp p) := by
  let P : Polynomial (AlgebraicClosure ℚ_[p]) :=
    Polynomial.X ^ 2 - Polynomial.C (p : AlgebraicClosure ℚ_[p])
  have hdeg : P.degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]
    decide
  rcases IsAlgClosed.exists_root P hdeg with ⟨c₀, hc₀⟩
  refine ⟨algClToCp p c₀, ?_⟩
  have hroot : c₀ ^ 2 = (p : AlgebraicClosure ℚ_[p]) := by
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hc₀
    exact hc₀
  calc
    (algClToCp p c₀) ^ 2 = algClToCp p (c₀ ^ 2) := (map_pow _ _ _).symm
    _ = algClToCp p (p : AlgebraicClosure ℚ_[p]) := by rw [hroot]
    _ = (p : Cp p) := map_natCast _ _

private noncomputable abbrev divisible_quot (p : ℕ) [Fact p.Prime] : DivisibleBy (Cp p ⧸ unitBall p) ℤ where
  div q n := if n = 0 then 0 else QuotientAddGroup.mk ((n : Cp p)⁻¹ * Quotient.out q)
  div_zero q := if_pos rfl
  div_cancel {n} q hn := by
    rw [if_neg hn]
    have hn_ne : (n : Cp p) ≠ 0 := by
      intro hzero
      have hnorm : ‖(n : ℚ_[p])‖ = 0 := by
        rw [← norm_intCast_cp p n, hzero, norm_zero]
      have hq : (n : ℚ_[p]) = 0 := norm_eq_zero.1 hnorm
      exact hn (Int.cast_eq_zero.1 hq)
    have hsmul : n • (QuotientAddGroup.mk ((n : Cp p)⁻¹ * Quotient.out q) : Cp p ⧸ unitBall p) =
        QuotientAddGroup.mk (n • ((n : Cp p)⁻¹ * Quotient.out q)) :=
      ((QuotientAddGroup.mk' (unitBall p)).map_zsmul n ((n : Cp p)⁻¹ * Quotient.out q)).symm
    rw [hsmul, zsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
    exact Quotient.out_eq q

private lemma discrete_quot (p : ℕ) [Fact p.Prime] : DiscreteTopology (Cp p ⧸ unitBall p) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro q
  change IsOpen ((QuotientAddGroup.mk : Cp p → Cp p ⧸ unitBall p) ⁻¹' {q})
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨1, zero_lt_one, fun y hy => ?_⟩
  have hdiff : y - x ∈ unitBall p := by
    change ‖y - x‖ ≤ 1
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact hy.le
  have hq : (QuotientAddGroup.mk y : Cp p ⧸ unitBall p) = QuotientAddGroup.mk x := by
    rw [QuotientAddGroup.eq]
    have hneg : -(x - y) ∈ unitBall p := by simpa [neg_sub] using hdiff
    simpa [neg_add_eq_sub] using (unitBall p).neg_mem hneg
  change (QuotientAddGroup.mk y : Cp p ⧸ unitBall p) ∈ ({q} : Set (Cp p ⧸ unitBall p))
  rw [hq]
  exact hx

private lemma not_surjective_pairing (p : ℕ) [Fact p.Prime] (X : Type*) [Nonempty X] :
    letI : TopologicalSpace (CpRestricted p X) := colimitTopology p X
    ¬ ∀ φ : CpRestricted p X →+ Cp p ⧸ unitBall p,
        Continuous φ →
          ∃ ξ : CpRestricted p X, ∀ η : CpRestricted p X, pairing p X ξ η = φ η := by
  let _ : TopologicalSpace (CpRestricted p X) := colimitTopology p X
  intro hsurj
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : Nat.Prime p).pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).two_le
  rcases exists_sqrt_p p with ⟨c, hc2⟩
  have hc_sq : ‖c‖ ^ 2 = (p : ℝ)⁻¹ := by
    rw [← norm_pow, hc2, norm_p_cp]
  have hc_pos : 0 < ‖c‖ := by
    by_contra hle
    push Not at hle
    have hzero : ‖c‖ = 0 := le_antisymm hle (norm_nonneg c)
    rw [hzero, zero_pow two_ne_zero] at hc_sq
    exact (inv_pos.2 hp_pos).ne hc_sq
  have hc_lt_one : ‖c‖ < 1 := by
    nlinarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (p : ℝ))]
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.1 hc_pos.ne'
  have hp_ne : (p : Cp p) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_p_cp]
    exact (inv_pos.2 hp_pos).ne'
  set u : Cp p := (p : Cp p)⁻¹
  set v : Cp p := c⁻¹
  have hu_norm : ‖u‖ = (p : ℝ) := by dsimp [u]; rw [norm_inv, norm_p_cp, inv_inv]
  have hv_norm : ‖v‖ = ‖c‖⁻¹ := by dsimp [v]; rw [norm_inv]
  have hv_gt_one : 1 < ‖v‖ := by
    rw [hv_norm]
    exact one_lt_inv₀ hc_pos |>.2 hc_lt_one
  have hv_lt_p : ‖v‖ < (p : ℝ) := by
    rw [hv_norm, inv_lt_comm₀ hc_pos hp_pos]
    have hpinv_lt : (p : ℝ)⁻¹ < ‖c‖ := by
      have h1 : ((p : ℝ)⁻¹) ^ 2 < ‖c‖ ^ 2 := by
        rw [hc_sq]
        have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        nlinarith [inv_pos.2 hp_pos]
      nlinarith [inv_pos.2 hp_pos]
    exact hpinv_lt
  set uBar : Cp p ⧸ unitBall p := QuotientAddGroup.mk u
  set vBar : Cp p ⧸ unitBall p := QuotientAddGroup.mk v
  have hpu : (p : ℤ) • uBar = 0 := by
    have h1 : (p : ℤ) • uBar = QuotientAddGroup.mk ((p : ℤ) • u) :=
      ((QuotientAddGroup.mk' (unitBall p)).map_zsmul (p : ℤ) u).symm
    rw [h1, QuotientAddGroup.eq_zero_iff]
    change ‖(p : ℤ) • u‖ ≤ 1
    rw [zsmul_eq_mul, Int.cast_natCast]
    dsimp [u]
    rw [mul_inv_cancel₀ hp_ne, norm_one]
  have hpv : (p : ℤ) • vBar = 0 := by
    have h1 : (p : ℤ) • vBar = QuotientAddGroup.mk ((p : ℤ) • v) :=
      ((QuotientAddGroup.mk' (unitBall p)).map_zsmul (p : ℤ) v).symm
    rw [h1, QuotientAddGroup.eq_zero_iff]
    change ‖(p : ℤ) • v‖ ≤ 1
    rw [zsmul_eq_mul, Int.cast_natCast]
    dsimp [v]
    rw [← hc2, sq, mul_assoc, mul_inv_cancel₀ hc_ne, mul_one]
    exact hc_lt_one.le
  let huHom : ℤ →+ Cp p ⧸ unitBall p :=
    { toFun := fun z : ℤ => z • uBar
      map_zero' := zero_zsmul uBar
      map_add' := fun a b => add_zsmul uBar a b }
  let hvHom : ℤ →+ Cp p ⧸ unitBall p :=
    { toFun := fun z : ℤ => z • vBar
      map_zero' := zero_zsmul vBar
      map_add' := fun a b => add_zsmul vBar a b }
  let fu : ZMod p →+ Cp p ⧸ unitBall p := ZMod.lift p ⟨huHom, hpu⟩
  let fv : ZMod p →+ Cp p ⧸ unitBall p := ZMod.lift p ⟨hvHom, hpv⟩
  let ι : (ZMod p × ZMod p) →ₗ[ℤ] (Cp p ⧸ unitBall p) :=
    (fu.comp (AddMonoidHom.fst (ZMod p) (ZMod p)) +
      fv.comp (AddMonoidHom.snd (ZMod p) (ZMod p))).toIntLinearMap
  let g : (ZMod p × ZMod p) →ₗ[ℤ] (Cp p ⧸ unitBall p) :=
    (fu.comp (AddMonoidHom.fst (ZMod p) (ZMod p))).toIntLinearMap
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have hcast_a : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
    have hcast_b : (b.val : ZMod p) = b := ZMod.natCast_zmod_val b
    have hval : ((a.val : ℤ) • uBar) + ((b.val : ℤ) • vBar) = 0 := by
      have h1 : fu a + fv b = 0 := hab
      rw [← hcast_a, ← hcast_b, ← Int.cast_natCast (R := ZMod p) a.val,
        ← Int.cast_natCast (R := ZMod p) b.val] at h1
      have hfu : fu ((a.val : ℤ) : ZMod p) = (a.val : ℤ) • uBar := ZMod.lift_coe p ⟨huHom, hpu⟩ _
      have hfv : fv ((b.val : ℤ) : ZMod p) = (b.val : ℤ) • vBar := ZMod.lift_coe p ⟨hvHom, hpv⟩ _
      rw [hfu, hfv] at h1
      exact h1
    have hmem : (a.val : Cp p) * u + (b.val : Cp p) * v ∈ unitBall p := by
      have hmk : QuotientAddGroup.mk ((a.val : Cp p) * u + (b.val : Cp p) * v) =
          ((a.val : ℤ) • uBar) + ((b.val : ℤ) • vBar) := by
        rw [QuotientAddGroup.mk_add]
        congr 1
        · rw [← Int.cast_natCast, ← zsmul_eq_mul]
          exact (QuotientAddGroup.mk' (unitBall p)).map_zsmul (a.val : ℤ) u
        · rw [← Int.cast_natCast, ← zsmul_eq_mul]
          exact (QuotientAddGroup.mk' (unitBall p)).map_zsmul (b.val : ℤ) v
      rw [← QuotientAddGroup.eq_zero_iff, hmk]
      exact hval
    have hnorm_le : ‖(a.val : Cp p) * u + (b.val : Cp p) * v‖ ≤ 1 := hmem
    have ha0 : a = 0 := by
      by_contra hne
      have hndvd : ¬ ((p : ℤ) ∣ (a.val : ℤ)) := by
        intro hdvd
        have hnat : p ∣ a.val := Int.ofNat_dvd.1 hdvd
        have hlt : a.val < p := ZMod.val_lt a
        have hzero : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hnat hlt
        exact hne (by rw [← hcast_a, hzero, Nat.cast_zero])
      have hna : ‖(a.val : Cp p) * u‖ = (p : ℝ) := by
        rw [norm_mul, ← Int.cast_natCast, norm_intCast_cp_eq_one_of_not_dvd hndvd, one_mul, hu_norm]
      have hnb : ‖(b.val : Cp p) * v‖ < (p : ℝ) := by
        rw [norm_mul, ← Int.cast_natCast]
        calc
          ‖((b.val : ℤ) : Cp p)‖ * ‖v‖ ≤ 1 * ‖v‖ :=
            mul_le_mul_of_nonneg_right (norm_intCast_cp_le_one p (b.val : ℤ)) (norm_nonneg _)
          _ = ‖v‖ := one_mul _
          _ < (p : ℝ) := hv_lt_p
      have hlt_ba : ‖(b.val : Cp p) * v‖ < ‖(a.val : Cp p) * u‖ := by
        rw [hna]
        exact hnb
      have hbig : ‖(a.val : Cp p) * u + (b.val : Cp p) * v‖ = (p : ℝ) := by
        rw [norm_add_eq_left_of_gt hlt_ba, hna]
      linarith
    have hb0 : b = 0 := by
      subst ha0
      simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, zero_add] at hnorm_le
      by_contra hne
      have hndvd : ¬ ((p : ℤ) ∣ (b.val : ℤ)) := by
        intro hdvd
        have hnat : p ∣ b.val := Int.ofNat_dvd.1 hdvd
        have hlt : b.val < p := ZMod.val_lt b
        have hzero : b.val = 0 := Nat.eq_zero_of_dvd_of_lt hnat hlt
        exact hne (by rw [← hcast_b, hzero, Nat.cast_zero])
      have hnb : ‖(b.val : Cp p) * v‖ = ‖v‖ := by
        rw [norm_mul, ← Int.cast_natCast, norm_intCast_cp_eq_one_of_not_dvd hndvd, one_mul]
      linarith
    exact Prod.ext ha0 hb0
  have : DivisibleBy (Cp p ⧸ unitBall p) ℤ := divisible_quot p
  have : Module.Injective ℤ (Cp p ⧸ unitBall p) :=
    (Module.Baer.of_divisible (Cp p ⧸ unitBall p)).injective
  rcases Module.Injective.extension_property ℤ (Cp p ⧸ unitBall p) (ZMod p × ZMod p)
      (Cp p ⧸ unitBall p) ι hι_inj g with ⟨ψ, hψ⟩
  have hfu1 : fu 1 = uBar := by
    have h1 : fu ((1 : ℤ) : ZMod p) = (1 : ℤ) • uBar := ZMod.lift_coe p ⟨huHom, hpu⟩ 1
    rw [Int.cast_one, one_zsmul] at h1
    exact h1
  have hfv1 : fv 1 = vBar := by
    have h1 : fv ((1 : ℤ) : ZMod p) = (1 : ℤ) • vBar := ZMod.lift_coe p ⟨hvHom, hpv⟩ 1
    rw [Int.cast_one, one_zsmul] at h1
    exact h1
  have hψ_u : ψ uBar = uBar := by
    have h1 := LinearMap.congr_fun hψ ((1 : ZMod p), (0 : ZMod p))
    rw [LinearMap.comp_apply] at h1
    have hι1 : ι (1, 0) = uBar := by
      change fu 1 + fv 0 = uBar
      rw [hfu1, map_zero, add_zero]
    have hg1 : g (1, 0) = uBar := hfu1
    rw [hι1, hg1] at h1
    exact h1
  have hψ_v : ψ vBar = 0 := by
    have h1 := LinearMap.congr_fun hψ ((0 : ZMod p), (1 : ZMod p))
    rw [LinearMap.comp_apply] at h1
    have hι1 : ι (0, 1) = vBar := by
      change fu 0 + fv 1 = vBar
      rw [map_zero, zero_add, hfv1]
    have hg1 : g (0, 1) = 0 := map_zero fu
    rw [hι1, hg1] at h1
    exact h1
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let ev : CpRestricted p X →+ Cp p :=
    { toFun := fun η => η.1 x₀
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ : CpRestricted p X →+ Cp p ⧸ unitBall p :=
    ψ.toAddMonoidHom.comp ((QuotientAddGroup.mk' (unitBall p)).comp ev)
  have hφ_cont : Continuous φ := by
    have : DiscreteTopology (Cp p ⧸ unitBall p) := discrete_quot p
    have hev_cont : Continuous ev := by
      rw [continuous_iSup_dom]
      intro F
      rw [continuous_coinduced_dom, continuous_def]
      intro s hs
      exact ⟨(fun f : X → Cp p => f x₀) ⁻¹' s, hs.preimage (continuous_apply x₀), rfl⟩
    have hψ_cont : Continuous ψ := continuous_of_discreteTopology
    have hmk_cont : Continuous (QuotientAddGroup.mk' (unitBall p)) := continuous_quot_mk
    exact hψ_cont.comp (hmk_cont.comp hev_cont)
  rcases hsurj φ hφ_cont with ⟨ξ, hξ⟩
  classical
  let single : Cp p → CpRestricted p X := fun t =>
    ⟨Function.update 0 x₀ t, by
      refine (Set.finite_singleton x₀).subset fun x hx => ?_
      by_contra hne
      have hne' : x ≠ x₀ := hne
      simp only [Set.mem_ofPred_eq, Function.update_of_ne hne', Pi.zero_apply, norm_zero] at hx
      linarith⟩
  have hpair_single : ∀ t : Cp p, pairing p X ξ (single t) = QuotientAddGroup.mk (ξ.1 x₀ * t) := by
    intro t
    dsimp [pairing, single]
    rw [finsum_eq_single _ x₀]
    · simp
    · intro x hne
      simp [Function.update_of_ne hne]
  have hφ_single : ∀ t : Cp p, φ (single t) = ψ (QuotientAddGroup.mk t) := by
    intro t
    simp [φ, ev, single]
  have hv_eq : QuotientAddGroup.mk (ξ.1 x₀ * v) = (0 : Cp p ⧸ unitBall p) := by
    rw [← hpair_single v, hξ (single v), hφ_single v]
    exact hψ_v
  have hξ_le_c : ‖ξ.1 x₀‖ ≤ ‖c‖ := by
    have hmem : ξ.1 x₀ * v ∈ unitBall p := (QuotientAddGroup.eq_zero_iff _).1 hv_eq
    have hnorm : ‖ξ.1 x₀ * v‖ ≤ 1 := hmem
    rw [norm_mul, hv_norm] at hnorm
    calc
      ‖ξ.1 x₀‖ = (‖ξ.1 x₀‖ * ‖c‖⁻¹) * ‖c‖ := by field_simp [hc_pos.ne']
      _ ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right hnorm hc_pos.le
      _ = ‖c‖ := one_mul _
  have hu_eq : QuotientAddGroup.mk (ξ.1 x₀ * u) = uBar := by
    rw [← hpair_single u, hξ (single u), hφ_single u]
    exact hψ_u
  have hξ_sub : ‖ξ.1 x₀ - 1‖ ≤ (p : ℝ)⁻¹ := by
    have hmem : ξ.1 x₀ * u - u ∈ unitBall p := by
      have h1 : -(ξ.1 x₀ * u) + u ∈ unitBall p := QuotientAddGroup.eq.1 hu_eq
      have h2 : -(-(ξ.1 x₀ * u) + u) ∈ unitBall p := (unitBall p).neg_mem h1
      have h3 : -(-(ξ.1 x₀ * u) + u) = ξ.1 x₀ * u - u := by ring
      rwa [h3] at h2
    have hnorm : ‖(ξ.1 x₀ - 1) * u‖ ≤ 1 := by
      have hfac : (ξ.1 x₀ - 1) * u = ξ.1 x₀ * u - u := by ring
      rw [hfac]
      exact hmem
    rw [norm_mul, hu_norm] at hnorm
    rw [← one_div, le_div_iff₀ hp_pos]
    exact hnorm
  have hξ_norm_one : ‖ξ.1 x₀‖ = 1 := by
    have hlt : ‖ξ.1 x₀ - 1‖ < ‖(1 : Cp p)‖ := by
      rw [norm_one]
      exact lt_of_le_of_lt hξ_sub (inv_lt_one_of_one_lt₀ (by linarith))
    have heq := norm_add_eq_left_of_gt hlt
    rw [norm_one] at heq
    have hsum : (1 : Cp p) + (ξ.1 x₀ - 1) = ξ.1 x₀ := by ring
    rwa [hsum] at heq
  linarith

end OMA.P_mo_461217

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461217.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact OMA.P_mo_461217.not_surjective_pairing 2 PUnit (hmain 2 PUnit)
