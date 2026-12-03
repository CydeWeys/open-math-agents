import OMAStatements.S_mo_357575

namespace OMA.P_mo_357575

open Complex Real Filter Topology Classical OMA.S_mo_357575

private noncomputable instance : DivisibleBy (Additive Circle) ℤ where
  div z n := Additive.ofMul (Circle.exp (Complex.arg ((Additive.toMul z : Circle) : ℂ) / n))
  div_zero z := by simp
  div_cancel {n} z hn := by
    apply Additive.toMul.injective; simp only [toMul_zsmul]
    change (Circle.exp (Complex.arg ((Additive.toMul z : Circle) : ℂ) / n)) ^ n = Additive.toMul z
    have hmul : (Circle.exp (Complex.arg ((Additive.toMul z : Circle) : ℂ) / n)) ^ n =
        Circle.exp (Complex.arg ((Additive.toMul z : Circle) : ℂ)) := by
      rw [Circle.ext_iff, Circle.coe_zpow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_int_mul]
      have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      congr 1; push_cast; field_simp [hn']
    rw [hmul]; exact Circle.exp_arg (Additive.toMul z)

private structure ExtGrp (V : Type*) (τ : V → V → Circle) where
  z : Circle
  v : V

private lemma extGrp_ext {V : Type*} {τ : V → V → Circle} {a b : ExtGrp V τ}
    (hz : a.z = b.z) (hv : a.v = b.v) : a = b := by cases a; cases b; cases hz; cases hv; rfl

private lemma symmetric_cocycle_splits {V : Type*} [AddCommGroup V] (τ : V → V → Circle)
    (hτ0 : ∀ v, τ 0 v = 1) (hτsymm : ∀ u v, τ u v = τ v u)
    (hτcoc : ∀ u v w, τ u v * τ (u + v) w = τ v w * τ u (v + w)) :
    ∃ r : V → Circle, ∀ v w, τ v w = r v * r w * (r (v + w))⁻¹ := by
  let addFn : ExtGrp V τ → ExtGrp V τ → ExtGrp V τ := fun a b => ⟨a.z * b.z * τ a.v b.v, a.v + b.v⟩
  let zeroEl : ExtGrp V τ := ⟨1, 0⟩
  let negFn : ExtGrp V τ → ExtGrp V τ := fun a => ⟨(a.z * τ a.v (-a.v))⁻¹, -a.v⟩
  let _instAdd : AddCommGroup (ExtGrp V τ) :=
    { add := addFn
      add_assoc := fun a b c => extGrp_ext (by
        show a.z * b.z * τ a.v b.v * c.z * τ (a.v + b.v) c.v =
          a.z * (b.z * c.z * τ b.v c.v) * τ a.v (b.v + c.v)
        calc a.z * b.z * τ a.v b.v * c.z * τ (a.v + b.v) c.v
            = a.z * b.z * c.z * (τ a.v b.v * τ (a.v + b.v) c.v) := by ac_rfl
          _ = a.z * b.z * c.z * (τ b.v c.v * τ a.v (b.v + c.v)) := by rw [hτcoc]
          _ = a.z * (b.z * c.z * τ b.v c.v) * τ a.v (b.v + c.v) := by ac_rfl) (add_assoc a.v b.v c.v)
      zero := zeroEl
      zero_add := fun a => extGrp_ext (by show 1 * a.z * τ 0 a.v = a.z; simp [hτ0]) (zero_add a.v)
      add_zero := fun a => extGrp_ext
        (by show a.z * 1 * τ a.v 0 = a.z; rw [← hτsymm, hτ0, mul_one, mul_one]) (add_zero a.v)
      nsmul := @nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩
      neg := negFn
      zsmul := @zsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩ ⟨negFn⟩ (@nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩)
      neg_add_cancel := fun a => extGrp_ext (by
        show (a.z * τ a.v (-a.v))⁻¹ * a.z * τ (-a.v) a.v = 1
        rw [hτsymm (-a.v) a.v, mul_assoc, mul_comm a.z (τ a.v (-a.v)), inv_mul_cancel])
        (neg_add_cancel a.v)
      add_comm := fun a b => extGrp_ext
        (by show a.z * b.z * τ a.v b.v = b.z * a.z * τ b.v a.v; rw [hτsymm a.v b.v, mul_comm a.z b.z])
        (add_comm a.v b.v) }
  let inclAdd : Additive Circle →+ ExtGrp V τ :=
    { toFun := fun z => ⟨Additive.toMul z, 0⟩
      map_zero' := rfl
      map_add' := fun z₁ z₂ => extGrp_ext
        (by show Additive.toMul (z₁ + z₂) = Additive.toMul z₁ * Additive.toMul z₂ * τ 0 0; simp [hτ0])
        (zero_add 0).symm }
  let incl : Additive Circle →ₗ[ℤ] ExtGrp V τ := inclAdd.toIntLinearMap
  have hinj : Function.Injective incl := fun _ _ h => Additive.toMul.injective (congr_arg ExtGrp.z h)
  have _instInj : Module.Injective ℤ (Additive Circle) := (Module.Baer.of_divisible (Additive Circle)).injective
  obtain ⟨hsplit, hhsplit⟩ := Module.Injective.extension_property ℤ (Additive Circle)
    (Additive Circle) (ExtGrp V τ) incl hinj LinearMap.id
  let R : ExtGrp V τ → Circle := fun e => Additive.toMul (hsplit e)
  have hR_incl : ∀ z : Circle, R ⟨z, 0⟩ = z := fun z => by
    simpa [R, incl, inclAdd] using congr_arg Additive.toMul (DFunLike.congr_fun hhsplit (Additive.ofMul z))
  have hR_add : ∀ a b : ExtGrp V τ, R (a + b) = R a * R b := fun a b => by simp [R, map_add]
  refine ⟨fun v => R ⟨1, v⟩, fun v w => ?_⟩
  have hsum : (⟨1, v⟩ + ⟨1, w⟩ : ExtGrp V τ) = ⟨τ v w, 0⟩ + ⟨1, v + w⟩ :=
    extGrp_ext (by show 1 * 1 * τ v w = τ v w * 1 * τ 0 (v + w); simp [hτ0]) (by show v + w = 0 + (v + w); simp)
  have hmul : R ⟨1, v⟩ * R ⟨1, w⟩ = τ v w * R ⟨1, v + w⟩ := by rw [← hR_add, hsum, hR_add, hR_incl]
  rw [← mul_inv_eq_iff_eq_mul] at hmul; exact hmul.symm

private lemma rat_mul_lt_pi (a b : ℝ) : ∃ q : ℚ, 0 < (q : ℝ) ∧ |a * q| < π ∧ |b * q| < π := by
  let n : ℕ := ⌈|a| + |b|⌉₊ + 1
  have hn : (0 : ℝ) < n := by positivity
  have hbd : ∀ x : ℝ, |x| ≤ |a| + |b| → |x * ((1 / (n : ℚ) : ℚ) : ℝ)| < π := fun x hx => by
    rw [abs_mul, abs_of_pos (by simp [hn] : (0 : ℝ) < (1 / (n : ℚ) : ℚ))]
    have hle : |x| ≤ n := hx.trans ((Nat.le_ceil _).trans (by norm_cast; omega))
    have h1 : |x| * ((1 / (n : ℚ) : ℚ) : ℝ) ≤ 1 := by simpa [div_eq_mul_inv] using div_le_one_of_le₀ hle hn.le
    linarith [Real.pi_gt_three]
  exact ⟨1 / (n : ℚ), by simp [hn], hbd a (le_add_of_nonneg_right (abs_nonneg b)),
    hbd b (le_add_of_nonneg_left (abs_nonneg a))⟩

private lemma circle_exp_eq_of_forall {a b : ℝ} (h : ∀ t : ℝ, Circle.exp (a * t) = Circle.exp (b * t)) : a = b := by
  obtain ⟨q, hq, ha, hb⟩ := rat_mul_lt_pi a b
  have h1 := abs_lt.mp ha; have h2 := abs_lt.mp hb
  have harg := congr_arg Complex.arg (congr_arg Subtype.val (h q))
  simp only [Circle.arg_exp h1.1 h1.2.le, Circle.arg_exp h2.1 h2.2.le] at harg
  exact mul_right_cancel₀ hq.ne' harg

private lemma continuous_circle_hom_eq (f : Multiplicative ℝ →* Circle)
    (hf : Continuous (fun t : ℝ => f (Multiplicative.ofAdd t))) :
    ∃! c : ℝ, ∀ t : ℝ, f (Multiplicative.ofAdd t) = Circle.exp (c * t) := by
  have hfc : Continuous (fun t : ℝ => (f (Multiplicative.ofAdd t) : ℂ)) := continuous_subtype_val.comp hf
  have h0 : (f (Multiplicative.ofAdd 0) : ℂ) = 1 := by simp
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (hfc.continuousAt (x := 0)) 1 one_pos
  have hre_pos : ∀ t, |t| < δ → 0 < ((f (Multiplicative.ofAdd t) : ℂ)).re := fun t ht => by
    have hd : ‖(f (Multiplicative.ofAdd t) : ℂ) - 1‖ < 1 := by
      simpa [h0, Real.dist_eq, Complex.dist_eq] using hδ (by simpa [Real.dist_eq] using ht)
    have h1 : 1 - ((f (Multiplicative.ofAdd t) : ℂ)).re ≤ ‖(f (Multiplicative.ofAdd t) : ℂ) - 1‖ := by
      have := Complex.abs_re_le_norm (1 - (f (Multiplicative.ofAdd t) : ℂ))
      rw [norm_sub_rev] at this; simpa using (le_abs_self _).trans this
    linarith
  let θ : ℝ → ℝ := fun t => Complex.arg (f (Multiplicative.ofAdd t) : ℂ)
  have hθ_lt : ∀ t, |t| < δ → |θ t| < π / 2 := fun t ht =>
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre_pos t ht))
  let δ' : ℝ := δ / 3
  have hδ'0 : 0 < δ' := by positivity
  have hδ'_lt : ∀ t, |t| ≤ δ' → |t| < δ := fun t ht => by dsimp [δ'] at ht; linarith
  have hθ_add : ∀ t s, |t| ≤ δ' → |s| ≤ δ' → θ (t + s) = θ t + θ s := fun t s ht hs => by
    have hts : |t + s| < δ := by have := abs_add_le t s; dsimp [δ'] at ht hs; linarith
    have ht_lt := abs_lt.mp (hθ_lt t (hδ'_lt t ht)); have hs_lt := abs_lt.mp (hθ_lt s (hδ'_lt s hs))
    have hts_lt := abs_lt.mp (hθ_lt (t + s) hts)
    have hexp : Circle.exp (θ t + θ s) = Circle.exp (θ (t + s)) := by
      rw [Circle.exp_add]; change Circle.exp (Complex.arg _) * Circle.exp (Complex.arg _) = Circle.exp (Complex.arg _)
      rw [Circle.exp_arg, Circle.exp_arg, Circle.exp_arg, ← map_mul]; rfl
    have harg := congr_arg Complex.arg (congr_arg Subtype.val hexp)
    rw [Circle.arg_exp (by linarith) (by linarith),
      Circle.arg_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at harg
    exact harg.symm
  have hθ_neg : ∀ t, |t| ≤ δ' → θ (-t) = -θ t := fun t ht => by
    have h := hθ_add t (-t) ht (by simpa using ht); have h0' : θ 0 = 0 := by simp [θ]
    rw [add_neg_cancel, h0'] at h; linarith
  have hθ_nat_mul : ∀ (k n : ℕ), 0 < n → k ≤ n → θ ((k : ℝ) * (δ' / n)) = (k : ℝ) * θ (δ' / n) := by
    intro k n hn hk; have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    induction k with
    | zero => simp [θ]
    | succ k ih =>
      have h1 : |(k : ℝ) * (δ' / n)| ≤ δ' := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_div, abs_of_pos hδ'0, abs_of_pos hn']
        calc (k : ℝ) * (δ' / n) ≤ (n : ℝ) * (δ' / n) := by gcongr; exact Nat.le_of_succ_le hk
          _ = δ' := mul_div_cancel₀ _ hn'.ne'
      have h2 : |δ' / n| ≤ δ' := by
        rw [abs_div, abs_of_pos hδ'0, abs_of_pos hn']; exact div_le_self hδ'0.le (by exact_mod_cast hn)
      rw [Nat.cast_succ, add_mul, one_mul, hθ_add _ _ h1 h2, ih (Nat.le_of_succ_le hk)]; ring
  let c : ℝ := θ δ' / δ'
  have hθ_nat_div : ∀ (m n : ℕ), 0 < n → m ≤ n → θ ((m : ℝ) / n * δ') = c * ((m : ℝ) / n * δ') := by
    intro m n hn hm; have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 := hθ_nat_mul n n hn le_rfl; rw [mul_div_cancel₀ _ hn'.ne'] at h1
    have h2 := hθ_nat_mul m n hn hm
    have hdiv : θ (δ' / n) = θ δ' / n := (eq_div_iff hn'.ne').mpr (by linarith)
    rw [hdiv] at h2
    have h3 : (m : ℝ) * (δ' / n) = (m : ℝ) / n * δ' := by ring
    have h4 : (m : ℝ) * (θ δ' / n) = c * ((m : ℝ) / n * δ') := by dsimp [c]; field_simp [hδ'0.ne', hn'.ne']
    rwa [h3, h4] at h2
  have hθ_nonneg : ∀ t, 0 ≤ t → t ≤ δ' → θ t = c * t := fun t ht0 ht1 => by
    have hre : 0 < ((f (Multiplicative.ofAdd t) : ℂ)).re := hre_pos t (hδ'_lt t (abs_le.mpr ⟨by linarith, ht1⟩))
    have hcont : ContinuousAt θ t := ContinuousAt.comp (g := Complex.arg)
      (Complex.continuousAt_arg (Or.inl hre)) (hfc.continuousAt (x := t))
    let q : ℕ → ℝ := fun n => (Nat.floor ((t / δ') * (n + 1 : ℕ)) : ℝ) / (n + 1 : ℕ) * δ'
    have hq_lim : Tendsto q atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hδ'0)
      refine ⟨N, fun n hn => ?_⟩; have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hdiff : q n - t = ((Nat.floor ((t / δ') * (n + 1 : ℕ)) : ℝ) - (t / δ') * (n + 1 : ℕ)) /
          (n + 1 : ℕ) * δ' := by dsimp [q]; field_simp [hδ'0.ne', hn1.ne']
      rw [Real.dist_eq, hdiff, abs_mul, abs_div, abs_of_pos hδ'0, abs_of_pos hn1]
      have hfl := Nat.floor_le (by positivity : 0 ≤ (t / δ') * (n + 1 : ℕ))
      have hlt := Nat.lt_floor_add_one ((t / δ') * (n + 1 : ℕ))
      have hab : |((Nat.floor ((t / δ') * (n + 1 : ℕ)) : ℝ) - (t / δ') * (n + 1 : ℕ))| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc |((Nat.floor ((t / δ') * (n + 1 : ℕ)) : ℝ) - (t / δ') * (n + 1 : ℕ))| / (n + 1 : ℕ) * δ'
          ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * δ' := by rw [← one_div]; gcongr
        _ ≤ ((N : ℝ) + 1)⁻¹ * δ' := by gcongr; exact_mod_cast Nat.succ_le_succ hn
        _ < (ε / δ') * δ' := by gcongr; simpa using hN
        _ = ε := div_mul_cancel₀ _ hδ'0.ne'
    have hq_eq : ∀ n : ℕ, θ (q n) = c * q n := fun n => by
      have hbd : (t / δ') * (n + 1 : ℕ) ≤ (n + 1 : ℕ) := by have : t / δ' ≤ 1 := div_le_one_of_le₀ ht1 hδ'0.le; nlinarith
      exact hθ_nat_div _ (n + 1) (Nat.succ_pos n) (Nat.floor_le_of_le (by exact_mod_cast hbd))
    have hlim1 : Tendsto (fun n => θ (q n)) atTop (𝓝 (θ t)) := hcont.tendsto.comp hq_lim
    have hlim2 : Tendsto (fun n => c * q n) atTop (𝓝 (c * t)) := (continuous_const_mul c).continuousAt.tendsto.comp hq_lim
    simp_rw [hq_eq] at hlim1; exact tendsto_nhds_unique hlim1 hlim2
  have hθ_eq : ∀ t, |t| ≤ δ' → θ t = c * t := fun t ht => by
    rcases le_total 0 t with ht0 | ht0
    · exact hθ_nonneg t ht0 (abs_le.mp ht).2
    · have h1 := hθ_nonneg (-t) (neg_nonneg.mpr ht0) (by linarith [(abs_le.mp ht).1]); rw [hθ_neg t ht] at h1; linarith
  have hf_eq : ∀ t : ℝ, f (Multiplicative.ofAdd t) = Circle.exp (c * t) := fun t => by
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| / δ')
    have hn0 : 0 < n := by
      rcases n with _ | n
      · have : (0 : ℝ) ≤ |t| / δ' := div_nonneg (abs_nonneg _) hδ'0.le; simp only [Nat.cast_zero] at hn; linarith
      · exact Nat.succ_pos n
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have htd : |t / n| ≤ δ' := by
      rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']; rw [div_lt_iff₀ hδ'0] at hn; linarith [mul_comm (n : ℝ) δ']
    have hsmall : f (Multiplicative.ofAdd (t / n)) = Circle.exp (c * (t / n)) := by
      rw [← hθ_eq (t / n) htd]; exact (Circle.exp_arg _).symm
    have hpow : f (Multiplicative.ofAdd t) = (f (Multiplicative.ofAdd (t / n))) ^ n := by
      rw [← map_pow]; congr 1; change Multiplicative.ofAdd t = Multiplicative.ofAdd (n • (t / n))
      congr 1; rw [nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne']
    have hmul_r : (n : ℝ) * (c * (t / n)) = c * t := by field_simp [hn'.ne']
    rw [hpow, hsmall, Circle.ext_iff, Circle.coe_pow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul]
    congr 1; simpa [mul_assoc] using congr_arg (fun r : ℝ => (r : ℂ) * Complex.I) hmul_r
  exact ⟨c, hf_eq, fun c' hc' => circle_exp_eq_of_forall fun t => (hc' t).symm.trans (hf_eq t)⟩

private lemma sot_inv_apply_continuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (x : H) :
    @Continuous (unitary (H →L[ℂ] H)) H
      (TopologicalSpace.induced (fun u y => (u : H →L[ℂ] H) y) Pi.topologicalSpace) _
      (fun u => ((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x) := by
  let _instTop : TopologicalSpace (unitary (H →L[ℂ] H)) :=
    TopologicalSpace.induced (fun u y => (u : H →L[ℂ] H) y) Pi.topologicalSpace
  refine continuous_iff_continuousAt.mpr fun u₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  let b : H := ((u₀⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x
  have hev : Continuous (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H) b) :=
    (continuous_apply b).comp continuous_induced_dom
  have hfun : Continuous (fun u : unitary (H →L[ℂ] H) =>
      2 * ‖x‖ ^ 2 - 2 * Complex.re (inner ℂ x ((u : H →L[ℂ] H) b))) :=
    continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp (continuous_const.inner hev)))
  have hval : 2 * ‖x‖ ^ 2 - 2 * Complex.re (inner ℂ x ((u₀ : H →L[ℂ] H) b)) = 0 := by
    have hu0 : (u₀ : H →L[ℂ] H) b = x := congr_arg (fun g : unitary (H →L[ℂ] H) => (g : H →L[ℂ] H) x) (mul_inv_cancel u₀)
    rw [hu0]; change 2 * ‖x‖ ^ 2 - 2 * RCLike.re (inner ℂ x x) = 0; rw [inner_self_eq_norm_sq, sub_self]
  have hlim : Tendsto (fun u : unitary (H →L[ℂ] H) =>
      2 * ‖x‖ ^ 2 - 2 * Complex.re (inner ℂ x ((u : H →L[ℂ] H) b))) (𝓝 u₀) (𝓝 0) := hval ▸ hfun.continuousAt.tendsto
  filter_upwards [hlim (Iio_mem_nhds (sq_pos_of_pos hε))] with u hu; rw [dist_eq_norm]
  have hsq : ‖((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x - b‖ ^ 2 =
      2 * ‖x‖ ^ 2 - 2 * Complex.re (inner ℂ x ((u : H →L[ℂ] H) b)) := by
    have h1 := norm_sub_sq (𝕜 := ℂ) (((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x) b
    have hn1 : ‖((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x‖ = ‖x‖ := Unitary.norm_map u⁻¹ x
    have hn2 : ‖b‖ = ‖x‖ := Unitary.norm_map u₀⁻¹ x
    have hin : inner ℂ (((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x) b = inner ℂ x ((u : H →L[ℂ] H) b) := by
      have hu1 : (u : H →L[ℂ] H) (((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x) = x :=
        congr_arg (fun g : unitary (H →L[ℂ] H) => (g : H →L[ℂ] H) x) (mul_inv_cancel u)
      calc inner ℂ (((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x) b
          = inner ℂ ((u : H →L[ℂ] H) (((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x)) ((u : H →L[ℂ] H) b) :=
              (Unitary.inner_map_map u _ _).symm
        _ = inner ℂ x ((u : H →L[ℂ] H) b) := by rw [hu1]
    rw [hn1, hn2, hin] at h1; change _ = _
    linarith [show RCLike.re (inner ℂ x ((u : H →L[ℂ] H) b)) = Complex.re (inner ℂ x ((u : H →L[ℂ] H) b)) from rfl]
  have hu' : ‖((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x - b‖ ^ 2 < ε ^ 2 := by rw [hsq]; exact hu
  nlinarith [norm_nonneg (((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x - b)]

private lemma sot_conj_inner_continuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (w₀ : unitary (H →L[ℂ] H)) (ξ : H)
    (hscale_move : ∀ (z : Circle) (a b : unitary (H →L[ℂ] H)), a * (scalarHom H z * b) = scalarHom H z * (a * b)) :
    let G : unitary (H →L[ℂ] H) → ℂ := fun u =>
      inner ℂ ((w₀ : H →L[ℂ] H) ξ) (((u * w₀ * u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ)
    @Continuous (unitary (H →L[ℂ] H)) ℂ
      (TopologicalSpace.induced (fun u y => (u : H →L[ℂ] H) y) Pi.topologicalSpace) _ G ∧
    (∀ a b : unitary (H →L[ℂ] H), (QuotientGroup.leftRel (scalarSubgroup H)) a b → G a = G b) := by
  intro G
  let _instTop : TopologicalSpace (unitary (H →L[ℂ] H)) :=
    TopologicalSpace.induced (fun u y => (u : H →L[ℂ] H) y) Pi.topologicalSpace
  refine ⟨?_, ?_⟩
  · have h1 := sot_inv_apply_continuous ((w₀ : H →L[ℂ] H) ξ)
    have h2 := (w₀ : H →L[ℂ] H).continuous.comp (sot_inv_apply_continuous ξ)
    have hG_eq : G = fun u => inner ℂ (((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ((w₀ : H →L[ℂ] H) ξ))
        ((w₀ : H →L[ℂ] H) (((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ)) := by
      ext u; dsimp [G]
      have hu1 : (u : H →L[ℂ] H) (((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ((w₀ : H →L[ℂ] H) ξ)) = (w₀ : H →L[ℂ] H) ξ :=
        congr_arg (fun g : unitary (H →L[ℂ] H) => (g : H →L[ℂ] H) ((w₀ : H →L[ℂ] H) ξ)) (mul_inv_cancel u)
      calc inner ℂ ((w₀ : H →L[ℂ] H) ξ) (((u * w₀ * u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ)
          = inner ℂ ((u : H →L[ℂ] H) (((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ((w₀ : H →L[ℂ] H) ξ)))
              ((u : H →L[ℂ] H) ((w₀ : H →L[ℂ] H) (((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ))) := by rw [hu1]; rfl
        _ = _ := Unitary.inner_map_map u _ _
    rw [hG_eq]; exact h1.inner h2
  · intro a b hab; rw [QuotientGroup.leftRel_apply] at hab; rcases hab with ⟨z, hz⟩
    have hb : b = a * scalarHom H z := eq_mul_of_inv_mul_eq hz.symm
    have hu : b * w₀ * b⁻¹ = a * w₀ * a⁻¹ := by
      calc b * w₀ * b⁻¹ = (a * scalarHom H z) * w₀ * ((scalarHom H z)⁻¹ * a⁻¹) := by rw [hb, mul_inv_rev]
        _ = a * (scalarHom H z * (w₀ * ((scalarHom H z)⁻¹ * a⁻¹))) := by simp only [mul_assoc]
        _ = a * (w₀ * (scalarHom H z * ((scalarHom H z)⁻¹ * a⁻¹))) := by rw [← hscale_move z w₀]
        _ = a * w₀ * a⁻¹ := by simp only [← mul_assoc, mul_inv_cancel, mul_one]
    change inner ℂ ((w₀ : H →L[ℂ] H) ξ) (((a * w₀ * a⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ) =
      inner ℂ ((w₀ : H →L[ℂ] H) ξ) (((b * w₀ * b⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ); rw [hu]

private lemma bilinear_of_bicharacter {V : Type*} [AddCommGroup V] [Module ℝ V]
    (χ : V → V → Circle) (hχ_symm : ∀ v w, χ w v = (χ v w)⁻¹)
    (hχ_addL : ∀ u v w, χ (u + v) w = χ u w * χ v w) (hχ_addR : ∀ u v w, χ u (v + w) = χ u v * χ u w)
    (hχ_cont : ∀ v w : V, Continuous (fun t : ℝ => χ (t • v) w)) :
    ∃ ω : LinearMap.BilinMap ℝ V ℝ, (∀ v w, ω v w = -ω w v) ∧ (∀ v w, χ v w = Circle.exp (ω v w)) := by
  let fχ : V → V → Multiplicative ℝ →* Circle := fun v w =>
    { toFun := fun t => χ ((Multiplicative.toAdd t) • v) w
      map_one' := by
        simp only [toAdd_one, zero_smul]; have h := hχ_addL 0 0 w; rw [zero_add] at h
        exact mul_right_cancel (h.symm.trans (one_mul _).symm)
      map_mul' := fun t₁ t₂ => by simp only [toAdd_mul, add_smul, hχ_addL] }
  have hω₀_ex : ∀ v w : V, ∃ c : ℝ, ∀ t : ℝ, χ (t • v) w = Circle.exp (c * t) := fun v w =>
    (continuous_circle_hom_eq (fχ v w) (hχ_cont v w)).exists
  choose ω₀ hω₀ using hω₀_ex
  have hω₀_addL : ∀ u v w, ω₀ (u + v) w = ω₀ u w + ω₀ v w := fun u v w =>
    circle_exp_eq_of_forall fun t => by rw [← hω₀, smul_add, hχ_addL, hω₀, hω₀, add_mul, Circle.exp_add]
  have hω₀_smulL : ∀ (a : ℝ) (v w : V), ω₀ (a • v) w = a * ω₀ v w := fun a v w =>
    circle_exp_eq_of_forall fun t => by
      have h1 : χ (t • (a • v)) w = χ ((a * t) • v) w := by rw [smul_smul, mul_comm t a]
      rw [← hω₀, h1, hω₀]; congr 1; ring
  have hω₀_addR : ∀ u v w, ω₀ u (v + w) = ω₀ u v + ω₀ u w := fun u v w =>
    circle_exp_eq_of_forall fun t => by rw [← hω₀, hχ_addR, hω₀, hω₀, add_mul, Circle.exp_add]
  have hω₀_ratR : ∀ (q : ℚ) (v w : V), ω₀ v ((q : ℝ) • w) = (q : ℝ) * ω₀ v w := fun q v w => by
    let ωR : V →+ ℝ :=
      { toFun := ω₀ v, map_zero' := (by have h := hω₀_addR v 0 0; rw [zero_add] at h; linarith),
        map_add' := hω₀_addR v }
    have hb : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
    have h1 : ω₀ v (q.num • ((q.den : ℝ)⁻¹ • w)) = q.num * ω₀ v ((q.den : ℝ)⁻¹ • w) := by
      simpa [ωR, zsmul_eq_mul] using map_zsmul ωR q.num ((q.den : ℝ)⁻¹ • w)
    have h2 : ω₀ v (q.den • ((q.den : ℝ)⁻¹ • w)) = q.den * ω₀ v ((q.den : ℝ)⁻¹ • w) := by
      simpa [ωR, nsmul_eq_mul] using map_nsmul ωR q.den ((q.den : ℝ)⁻¹ • w)
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hb.ne', one_smul] at h2
    have h2' : ω₀ v ((q.den : ℝ)⁻¹ • w) = (q.den : ℝ)⁻¹ * ω₀ v w := by
      have h3 : (q.den : ℝ)⁻¹ * (q.den * ω₀ v ((q.den : ℝ)⁻¹ • w)) = (q.den : ℝ)⁻¹ * ω₀ v w := by rw [← h2]
      rwa [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul] at h3
    have hq_eq : q.num • ((q.den : ℝ)⁻¹ • w) = (q : ℝ) • w := by rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, Rat.cast_def, div_eq_mul_inv]
    rw [hq_eq] at h1; rw [h1, h2', Rat.cast_def]; ring
  have hω₀_symm : ∀ v w, ω₀ v w = -ω₀ w v := fun v w => by
    obtain ⟨q, hq, h1, h2⟩ := rat_mul_lt_pi (ω₀ v w) (-ω₀ w v)
    have hexp : Circle.exp (ω₀ v w * q) = Circle.exp (-ω₀ w v * q) := by
      have hL : Circle.exp (ω₀ v w * q) = χ v ((q : ℝ) • w) := by
        rw [mul_comm, ← hω₀_ratR q v w, ← mul_one (ω₀ v ((q : ℝ) • w)), ← hω₀ v ((q : ℝ) • w) 1, one_smul]
      have hR : Circle.exp (-ω₀ w v * q) = (χ ((q : ℝ) • w) v)⁻¹ := by rw [neg_mul, Circle.exp_neg, ← hω₀ w v q]
      rw [hL, hR, hχ_symm]
    have h1' := abs_lt.mp h1; have h2' := abs_lt.mp h2
    have harg := congr_arg Complex.arg (congr_arg Subtype.val hexp)
    simp only [Circle.arg_exp h1'.1 h1'.2.le, Circle.arg_exp h2'.1 h2'.2.le] at harg
    exact mul_right_cancel₀ hq.ne' harg
  have hω₀_smulR : ∀ (a : ℝ) (v w : V), ω₀ v (a • w) = a * ω₀ v w := fun a v w => by
    rw [hω₀_symm, hω₀_smulL, hω₀_symm w v]; ring
  let ω : LinearMap.BilinMap ℝ V ℝ := LinearMap.mk₂ ℝ ω₀ hω₀_addL hω₀_smulL hω₀_addR hω₀_smulR
  exact ⟨ω, hω₀_symm, fun v w => by simpa [ω] using hω₀ v w 1⟩

private lemma cocycle_of_lift {V : Type*} [AddCommGroup V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [instNorm : (scalarSubgroup H).Normal]
    (φ : Multiplicative V →* unitary (H →L[ℂ] H) ⧸ scalarSubgroup H) (U : V → unitary (H →L[ℂ] H))
    (hU : ∀ v, QuotientGroup.mk (s := scalarSubgroup H) (U v) = φ (Multiplicative.ofAdd v))
    (hscale_comm : ∀ (z : Circle) (u : unitary (H →L[ℂ] H)), scalarHom H z * u = u * scalarHom H z)
    (v w : V) : ∃ z : Circle, U v * U w = scalarHom H z * U (v + w) := by
  have hmk : QuotientGroup.mk (s := scalarSubgroup H) (U v * U w) =
      QuotientGroup.mk (s := scalarSubgroup H) (U (v + w)) := by
    rw [QuotientGroup.mk_mul, hU, hU, hU, ← map_mul, ← ofAdd_add]
  obtain ⟨z, hz⟩ := QuotientGroup.leftRel_apply.mp (Quotient.exact hmk)
  have h1 : U (v + w) = U v * U w * scalarHom H z := eq_mul_of_inv_mul_eq hz.symm
  exact ⟨z⁻¹, by rw [h1, hscale_comm, map_inv, mul_assoc, mul_inv_cancel, mul_one]⟩

private lemma build_weyl_from_cocycle {V : Type*} [AddCommGroup V] [Module ℝ V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [instNorm : (scalarSubgroup H).Normal]
    (φ : Multiplicative V →* unitary (H →L[ℂ] H) ⧸ scalarSubgroup H)
    (U : V → unitary (H →L[ℂ] H)) (hU : ∀ v, QuotientGroup.mk (U v) = φ (Multiplicative.ofAdd v))
    (σ : V → V → Circle) (hσ : ∀ v w, U v * U w = scalarHom H (σ v w) * U (v + w))
    (ω : LinearMap.BilinMap ℝ V ℝ) (hω_symm : ∀ f g, ω f g = -ω g f)
    (hχ_exp : ∀ v w, σ v w * (σ w v)⁻¹ = Circle.exp (ω v w))
    (hσ0L : ∀ v, σ 0 v = 1) (hscale_inj : Function.Injective (scalarHom H))
    (hscale_move : ∀ (z : Circle) (a b : unitary (H →L[ℂ] H)), a * (scalarHom H z * b) = scalarHom H z * (a * b))
    (hcancelR : ∀ {a b u : unitary (H →L[ℂ] H)}, a * u = b * u → a = b) :
    ∃ W : V → unitary (H →L[ℂ] H),
      (∀ f, W (-f) = star (W f)) ∧ (∀ f g, W f * W g = scalarHom H (Circle.exp (ω f g / 2)) * W (f + g)) ∧
      (∀ f g, W f * W g = scalarHom H (Circle.exp (ω f g)) * (W g * W f)) ∧
      (∀ f, QuotientGroup.mk (W f) = φ (Multiplicative.ofAdd f)) := by
  let τ : V → V → Circle := fun v w => σ v w * (Circle.exp (ω v w / 2))⁻¹
  have hτ0 : ∀ v, τ 0 v = 1 := fun v => by simp [τ, hσ0L, Circle.exp_zero]
  have hτsymm : ∀ u v, τ u v = τ v u := fun u v => by
    dsimp [τ]
    calc σ u v * (Circle.exp (ω u v / 2))⁻¹
        = (σ u v * (σ v u)⁻¹) * σ v u * (Circle.exp (ω u v / 2))⁻¹ := by simp
      _ = Circle.exp (ω u v) * σ v u * (Circle.exp (ω u v / 2))⁻¹ := by rw [hχ_exp u v]
      _ = σ v u * (Circle.exp (ω u v) * (Circle.exp (ω u v / 2))⁻¹) := by ac_rfl
      _ = σ v u * (Circle.exp (ω v u / 2))⁻¹ := by
          congr 1; rw [hω_symm v u, neg_div, Circle.exp_neg, ← Circle.exp_neg, ← Circle.exp_add, ← Circle.exp_neg]; congr 1; ring
  have hσ_coc : ∀ u v w, σ u v * σ (u + v) w = σ v w * σ u (v + w) := fun u v w => by
    have hL : (U u * U v) * U w = scalarHom H (σ u v * σ (u + v) w) * U (u + v + w) := by
      rw [hσ u v, mul_assoc, hσ (u + v) w, ← mul_assoc, ← map_mul]
    have hR : (U u * U v) * U w = scalarHom H (σ v w * σ u (v + w)) * U (u + v + w) := by
      rw [mul_assoc, hσ v w, hscale_move, hσ u (v + w), ← mul_assoc, ← map_mul, mul_comm (σ v w), add_assoc]
    exact hscale_inj (hcancelR (hL.symm.trans hR))
  have hτcoc : ∀ u v w, τ u v * τ (u + v) w = τ v w * τ u (v + w) := fun u v w => by
    dsimp [τ]
    have h2 : (Circle.exp (ω u v / 2))⁻¹ * (Circle.exp (ω (u + v) w / 2))⁻¹ =
        (Circle.exp (ω v w / 2))⁻¹ * (Circle.exp (ω u (v + w) / 2))⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← Circle.exp_add, ← Circle.exp_add]; congr 2; simp only [map_add, LinearMap.add_apply]; ring
    rw [mul_mul_mul_comm, hσ_coc u v w, h2, ← mul_mul_mul_comm]
  obtain ⟨r, hr_mul⟩ := symmetric_cocycle_splits τ hτ0 hτsymm hτcoc
  let W : V → unitary (H →L[ℂ] H) := fun v => scalarHom H (r v)⁻¹ * U v
  have hW_weyl : ∀ f g, W f * W g = scalarHom H (Circle.exp (ω f g / 2)) * W (f + g) := fun f g => by
    have hcoef : (r f)⁻¹ * (r g)⁻¹ * σ f g = Circle.exp (ω f g / 2) * (r (f + g))⁻¹ := by
      have hsplit := hr_mul f g
      have h1 : (r f * r g * (r (f + g))⁻¹)⁻¹ * (r (f + g))⁻¹ = (r f)⁻¹ * (r g)⁻¹ := by simp [mul_assoc, mul_comm]
      rw [← h1, ← hsplit]; dsimp [τ]
      calc (σ f g * (Circle.exp (ω f g / 2))⁻¹)⁻¹ * (r (f + g))⁻¹ * σ f g
          = ((σ f g)⁻¹ * σ f g) * (Circle.exp (ω f g / 2) * (r (f + g))⁻¹) := by rw [mul_inv, inv_inv]; ac_rfl
        _ = Circle.exp (ω f g / 2) * (r (f + g))⁻¹ := by simp
    dsimp [W]
    calc (scalarHom H (r f)⁻¹ * U f) * (scalarHom H (r g)⁻¹ * U g)
        = scalarHom H ((r f)⁻¹ * (r g)⁻¹) * (U f * U g) := by rw [mul_assoc, hscale_move, ← mul_assoc, ← map_mul]
      _ = scalarHom H ((r f)⁻¹ * (r g)⁻¹ * σ f g) * U (f + g) := by rw [hσ f g, ← mul_assoc, ← map_mul]
      _ = scalarHom H (Circle.exp (ω f g / 2)) * (scalarHom H (r (f + g))⁻¹ * U (f + g)) := by rw [hcoef, map_mul, mul_assoc]
  have hW0 : W 0 = 1 := by
    have h00 := hW_weyl 0 0; rw [add_zero] at h00; have hω0 : ω 0 0 = 0 := by simp
    rw [hω0, zero_div, Circle.exp_zero, map_one, one_mul] at h00; exact hcancelR (h00.trans (one_mul (W 0)).symm)
  refine ⟨W, ?_, hW_weyl, ?_, ?_⟩
  · intro f; have h := hW_weyl f (-f); have hω0' : ω f f = 0 := by have h1 := hω_symm f f; linarith
    have hωf : ω f (-f) = 0 := by rw [map_neg, hω0', neg_zero]
    rw [add_neg_cancel, hW0, hωf, zero_div, Circle.exp_zero, map_one, one_mul] at h
    simpa [Unitary.star_eq_inv] using eq_inv_of_mul_eq_one_right h
  · intro f g; have h1 := hW_weyl f g; have h2 := hW_weyl g f
    rw [add_comm g f, hω_symm g f, neg_div, Circle.exp_neg] at h2
    have hsc : Circle.exp (ω f g / 2) = Circle.exp (ω f g) * (Circle.exp (ω f g / 2))⁻¹ := by
      rw [← Circle.exp_neg, ← Circle.exp_add]; congr 1; ring
    calc W f * W g = scalarHom H (Circle.exp (ω f g / 2)) * W (f + g) := h1
      _ = scalarHom H (Circle.exp (ω f g)) * (scalarHom H (Circle.exp (ω f g / 2))⁻¹ * W (f + g)) := by conv_lhs => rw [hsc, map_mul, mul_assoc]
      _ = scalarHom H (Circle.exp (ω f g)) * (W g * W f) := by rw [← h2]
  · intro f
    have hm : QuotientGroup.mk (s := scalarSubgroup H) (scalarHom H (r f)⁻¹) = (1 : unitary (H →L[ℂ] H) ⧸ scalarSubgroup H) := by
      rw [QuotientGroup.eq_one_iff]; exact ⟨(r f)⁻¹, rfl⟩
    simp only [W, QuotientGroup.mk_mul, hU f, hm, one_mul]

end OMA.P_mo_357575

open Complex Real Filter Topology Classical OMA.S_mo_357575 OMA.P_mo_357575 in
theorem OMA.solution : type_of% @OMA.S_mo_357575.main := by
  intro V _ _ H _ _ _ φ hφ
  have hscale_comm : ∀ (z : Circle) (u : unitary (H →L[ℂ] H)), scalarHom H z * u = u * scalarHom H z :=
    fun z u => by ext x; simp [scalarHom]
  have hscale_move : ∀ (z : Circle) (a b : unitary (H →L[ℂ] H)), a * (scalarHom H z * b) = scalarHom H z * (a * b) :=
    fun z a b => by rw [← mul_assoc, ← hscale_comm, mul_assoc]
  have hcancelR : ∀ {a b u : unitary (H →L[ℂ] H)}, a * u = b * u → a = b := fun {a b u} h => by
    simpa [mul_assoc] using congr_arg (· * u⁻¹) h
  have hNorm : (scalarSubgroup H).Normal :=
    { conj_mem := fun n hn g => by rcases hn with ⟨z, hz⟩; exact ⟨z, by rw [← hz, ← hscale_comm, mul_assoc, mul_inv_cancel, mul_one]⟩ }
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · refine ⟨0, fun _ => 1, fun _ _ => by simp, fun _ => by simp, fun _ _ => by ext x; exact Subsingleton.elim _ _,
      fun _ _ => by ext x; exact Subsingleton.elim _ _,
      fun _ => by have : Subsingleton (unitary (H →L[ℂ] H)) := ⟨fun _ _ => by ext x; exact Subsingleton.elim _ _⟩; exact Subsingleton.elim _ _⟩
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
    let ξ : H := ((‖x₀‖⁻¹ : ℝ) : ℂ) • x₀
    have hξ : ‖ξ‖ = 1 := by simp [ξ, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
    have hξ0 : ξ ≠ 0 := by intro h; rw [h, norm_zero] at hξ; norm_num at hξ
    have hscale_inj : Function.Injective (scalarHom H) := by
      intro z₁ z₂ hz; have h1 := congr_arg (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H) ξ) hz
      simp only [scalarHom, MonoidHom.coe_mk, OneHom.coe_mk, FunLike.coe_smul, Pi.smul_apply] at h1
      exact Subtype.ext (smul_left_injective ℂ hξ0 (show (z₁ : ℂ) • ξ = (z₂ : ℂ) • ξ from h1))
    obtain ⟨U, hU0, hU⟩ : ∃ U : V → unitary (H →L[ℂ] H), U 0 = 1 ∧
        ∀ v, QuotientGroup.mk (s := scalarSubgroup H) (U v) = φ (Multiplicative.ofAdd v) := by
      let U₀ : V → unitary (H →L[ℂ] H) := fun v =>
        Classical.choose (QuotientGroup.mk_surjective (s := scalarSubgroup H) (φ (Multiplicative.ofAdd v)))
      have hU₀ : ∀ v, QuotientGroup.mk (s := scalarSubgroup H) (U₀ v) = φ (Multiplicative.ofAdd v) := fun v =>
        Classical.choose_spec (QuotientGroup.mk_surjective (s := scalarSubgroup H) (φ (Multiplicative.ofAdd v)))
      let U : V → unitary (H →L[ℂ] H) := fun v => if v = 0 then 1 else U₀ v
      refine ⟨U, if_pos rfl, fun v => ?_⟩
      by_cases hv : v = 0
      · subst hv; simp only [U, if_pos rfl]; change QuotientGroup.mk (s := scalarSubgroup H) 1 = φ 1; rw [map_one]; rfl
      · simp [U, hv, hU₀]
    have hcoc_ex : ∀ v w : V, ∃ z : Circle, U v * U w = scalarHom H z * U (v + w) :=
      cocycle_of_lift (instNorm := hNorm) φ U hU hscale_comm
    choose σ hσ using hcoc_ex
    have hσ0L : ∀ v, σ 0 v = 1 := fun v => by
      have h := hσ 0 v; rw [hU0, one_mul, zero_add] at h
      have h' : scalarHom H 1 * U v = scalarHom H (σ 0 v) * U v := by rw [map_one, one_mul]; exact h
      exact (hscale_inj (hcancelR h')).symm
    let χ : V → V → Circle := fun v w => σ v w * (σ w v)⁻¹
    have hχ : ∀ v w, U v * U w = scalarHom H (χ v w) * (U w * U v) := fun v w => by
      have h2 := hσ w v; rw [add_comm w v] at h2
      calc U v * U w = scalarHom H (σ v w) * U (v + w) := hσ v w
        _ = scalarHom H (σ v w * (σ w v)⁻¹) * (scalarHom H (σ w v) * U (v + w)) := by rw [← mul_assoc (scalarHom H _), ← map_mul]; simp
        _ = scalarHom H (χ v w) * (U w * U v) := by rw [← h2]
    have hχ_symm : ∀ v w, χ w v = (χ v w)⁻¹ := fun v w => by simp [χ]
    have hχ_addL : ∀ u v w, χ (u + v) w = χ u w * χ v w := fun u v w => by
      have hL : (U u * U v) * U w = scalarHom H (σ u v * χ (u + v) w) * (U w * U (u + v)) := by
        rw [hσ u v, mul_assoc, hχ (u + v) w, ← mul_assoc, ← map_mul]
      have hR : (U u * U v) * U w = scalarHom H (σ u v * (χ u w * χ v w)) * (U w * U (u + v)) := by
        calc (U u * U v) * U w = U u * (U v * U w) := mul_assoc _ _ _
          _ = U u * (scalarHom H (χ v w) * (U w * U v)) := by rw [hχ v w]
          _ = scalarHom H (χ v w) * ((U u * U w) * U v) := by rw [hscale_move, mul_assoc]
          _ = scalarHom H (χ v w) * ((scalarHom H (χ u w) * (U w * U u)) * U v) := by rw [hχ u w]
          _ = scalarHom H (χ u w * χ v w) * (U w * (U u * U v)) := by rw [mul_assoc (scalarHom H (χ u w)), mul_assoc (U w), hscale_move, ← mul_assoc, ← map_mul]
          _ = scalarHom H (σ u v * (χ u w * χ v w)) * (U w * U (u + v)) := by rw [hσ u v, hscale_move (σ u v) (U w), ← mul_assoc, ← map_mul, mul_comm (χ u w * χ v w)]
      exact mul_left_cancel (hscale_inj (hcancelR (hL.symm.trans hR)))
    have hχ_addR : ∀ u v w, χ u (v + w) = χ u v * χ u w := fun u v w => by
      rw [← inv_inj, ← hχ_symm, hχ_addL, mul_inv, ← hχ_symm, ← hχ_symm, mul_comm]
    have hχ_cont : ∀ v w : V, Continuous (fun t : ℝ => χ (t • v) w) := fun v w => by
      let _instTop : TopologicalSpace (unitary (H →L[ℂ] H)) :=
        TopologicalSpace.induced (fun u y => (u : H →L[ℂ] H) y) Pi.topologicalSpace
      obtain ⟨hG_cont, hG_inv⟩ := sot_conj_inner_continuous (U w) ξ hscale_move
      have hGc : Continuous (fun t : ℝ => ((χ (t • v) w : Circle) : ℂ)) := by
        have hq : Continuous (Quotient.lift _ hG_inv ∘ fun t : ℝ => φ (Multiplicative.ofAdd (t • v))) :=
          (hG_cont.quotient_lift hG_inv).comp (hφ v)
        have heq : (fun t : ℝ => ((χ (t • v) w : Circle) : ℂ)) =
            (Quotient.lift _ hG_inv ∘ fun t : ℝ => φ (Multiplicative.ofAdd (t • v))) := by
          ext t; dsimp only [Function.comp_apply]; rw [← hU (t • v)]
          have hcomm : U (t • v) * U w * (U (t • v))⁻¹ = scalarHom H (χ (t • v) w) * U w := by rw [hχ (t • v) w, mul_assoc, mul_assoc (U w), mul_inv_cancel, mul_one]
          change ((χ (t • v) w : Circle) : ℂ) = inner ℂ ((U w : H →L[ℂ] H) ξ)
            (((U (t • v) * U w * (U (t • v))⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ)
          rw [hcomm]
          have hsmul : ((scalarHom H (χ (t • v) w) * U w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ = ((χ (t • v) w : Circle) : ℂ) • ((U w : H →L[ℂ] H) ξ) := by simp [scalarHom]
          rw [hsmul, inner_smul_right, inner_self_eq_norm_sq_to_K, Unitary.norm_map, hξ]; simp
        rwa [heq]
      exact IsInducing.subtypeVal.continuous_iff.mpr hGc
    obtain ⟨ω, hω_symm, hχ_exp⟩ := bilinear_of_bicharacter χ hχ_symm hχ_addL hχ_addR hχ_cont
    obtain ⟨W, hW1, hW2, hW3, hW4⟩ :=
      @build_weyl_from_cocycle V _ _ H _ _ _ hNorm φ U hU σ hσ ω hω_symm hχ_exp hσ0L hscale_inj hscale_move hcancelR
    exact ⟨ω, W, hω_symm, hW1, hW2, hW3, hW4⟩
