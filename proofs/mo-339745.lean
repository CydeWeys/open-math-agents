import OMAStatements.S_mo_339745

namespace OMA.S_mo_339745

section Proof

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev P2 := ℝ × ℝ

private lemma sphere_infinite : Infinite Sphere := by
  have hinj : Function.Injective (fun n : ℕ =>
      (⟨WithLp.toLp 2 ![1 / ((n : ℝ) + 1), Real.sqrt (1 - (1 / ((n : ℝ) + 1)) ^ 2), 0], by
        have ht0 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
        have ht1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have h1 : 0 ≤ 1 - (1 / ((n : ℝ) + 1)) ^ 2 := by nlinarith
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three]
        simp only [one_div, inv_pow] at h1
        rw [Real.sq_sqrt h1, add_sub_cancel]⟩ : Sphere)) := by
    intro n1 n2 heq
    have h0 := congrArg (fun p : Sphere => p.1 0) heq
    simp at h0
    have h1 : (n1 : ℝ) + 1 = (n2 : ℝ) + 1 := inv_injective (by simpa [one_div] using h0)
    exact_mod_cast (add_right_cancel h1)
  exact Infinite.of_injective _ hinj

private lemma exists_dense_inj_seq : ∃ p : ℕ → Sphere, Function.Injective p ∧ DenseRange p := by
  haveI := sphere_infinite
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Sphere
  have hD_inf : D.Infinite := by
    intro hfin
    have hcl : closure D = D := hfin.isClosed.closure_eq
    rw [hDd.closure_eq] at hcl
    have hinf : (Set.univ : Set Sphere).Infinite := Set.infinite_univ
    rw [hcl] at hinf
    exact hinf hfin
  haveI : Countable D := hDc.to_subtype
  haveI : Infinite D := hD_inf.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := D) (β := ℕ)
  refine ⟨fun n => (e.symm n).1, ?_, ?_⟩
  · intro m n h
    exact e.symm.injective (Subtype.ext h)
  · rw [DenseRange]
    have hrange : Set.range (fun n => (e.symm n).1) = D := by
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨n, rfl⟩; exact (e.symm n).2
      · intro hx
        refine ⟨e ⟨x, hx⟩, ?_⟩
        simp
    rw [hrange]
    exact hDd

private def segSet (s : P2 × P2) : Set P2 :=
  {p | ∃ t ∈ Set.Icc (0 : ℝ) 1, p = s.1 + t • (s.2 - s.1)}

private lemma isCompact_segSet (s : P2 × P2) : IsCompact (segSet s) := by
  have heq : segSet s = (fun t : ℝ => s.1 + t • (s.2 - s.1)) '' Set.Icc 0 1 := by
    ext p; simp [segSet, eq_comm]
  rw [heq]
  refine isCompact_Icc.image ?_
  fun_prop

private lemma avoid_segments (Γ : Finset (P2 × P2)) (c : P2) (B : ℝ) (hB : 0 < B) :
    ∃ v : P2, 0 < ‖v‖ ∧ ‖v‖ ≤ B ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1, c + t • v ∉ ⋃ s ∈ Γ, segSet s := by
  classical
  let Γ_miss := Γ.filter (fun s => c ∉ segSet s)
  let Γ_hit := Γ.filter (fun s => c ∈ segSet s)
  have hmiss_dist : ∃ R : ℝ, 0 < R ∧ ∀ s ∈ Γ_miss, ∀ y ∈ segSet s, R ≤ dist c y := by
    by_cases hne : Γ_miss.Nonempty
    · have hex : ∀ s : P2 × P2, s ∈ Γ_miss → ∃ r : ℝ, 0 < r ∧ ∀ y ∈ segSet s, r ≤ dist c y := by
        intro s hs
        have hnot : c ∉ segSet s := (Finset.mem_filter.mp hs).2
        by_cases hsne : (segSet s).Nonempty
        · obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_segSet s).exists_isMinOn hsne
            (continuous_const.dist continuous_id).continuousOn
          have hpos : 0 < dist c y₀ := dist_pos.mpr (fun h => hnot (h ▸ hy₀))
          exact ⟨dist c y₀, hpos, fun y hy => hmin hy⟩
        · exact ⟨1, one_pos, fun y hy => absurd ⟨y, hy⟩ hsne⟩
      choose r hr using hex
      let R := Γ_miss.attach.inf' hne.attach (fun s => r s.1 s.2)
      refine ⟨R, ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro s _
        exact (hr s.1 s.2).1
      · intro s hs y hy
        have hle : R ≤ r s hs := Finset.inf'_le (fun s' : Γ_miss => r s'.1 s'.2) (Finset.mem_attach _ ⟨s, hs⟩)
        exact le_trans hle ((hr s hs).2 y hy)
    · refine ⟨1, one_pos, fun s hs => ?_⟩
      exfalso; exact hne ⟨s, hs⟩
  rcases hmiss_dist with ⟨R, hR_pos, hR⟩
  have hbad_dir : ∀ s : P2 × P2, ∃ m0 : ℕ, ∀ m : ℕ, m ≥ m0 →
      ∀ u : ℝ, u • ((1 : ℝ), (m : ℝ)) = s.2 - s.1 → u = 0 := by
    intro s
    by_cases hd1 : (s.2 - s.1).1 = 0
    · refine ⟨0, fun m _ u hu => ?_⟩
      have h1 : u * 1 = (s.2 - s.1).1 := congrArg Prod.fst hu
      rw [hd1, mul_one] at h1
      exact h1
    · refine ⟨Nat.ceil |(s.2 - s.1).2 / (s.2 - s.1).1| + 1, fun m hm u hu => ?_⟩
      by_contra hu0
      have h1 : u = (s.2 - s.1).1 := by
        have := congrArg Prod.fst hu
        simpa using this
      have h2 : u * m = (s.2 - s.1).2 := congrArg Prod.snd hu
      have hm_eq : (m : ℝ) = (s.2 - s.1).2 / (s.2 - s.1).1 := by
        rw [← h1, ← h2]
        field_simp [hu0]
      have hm_le : (m : ℝ) ≤ |(s.2 - s.1).2 / (s.2 - s.1).1| := by
        rw [hm_eq]; exact le_abs_self _
      have hceil : |(s.2 - s.1).2 / (s.2 - s.1).1| < m := by
        have h1' : |(s.2 - s.1).2 / (s.2 - s.1).1| ≤ Nat.ceil |(s.2 - s.1).2 / (s.2 - s.1).1| := Nat.le_ceil _
        have h2' : (Nat.ceil |(s.2 - s.1).2 / (s.2 - s.1).1| : ℝ) < (m : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil _ < m)
        linarith
      linarith
  choose badM hbadM using hbad_dir
  let m : ℕ := Γ_hit.sup badM
  let dir : P2 := (1, (m : ℝ))
  have hdir_pos : 0 < ‖dir‖ := by
    rw [norm_pos_iff]
    intro h
    have h1 := congrArg Prod.fst h
    simp [dir] at h1
  let scale : ℝ := min (R / 2) B
  have hscale_pos : 0 < scale := lt_min (half_pos hR_pos) hB
  let v : P2 := (scale / ‖dir‖) • dir
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hscale_pos.le (norm_nonneg dir)),
      div_mul_cancel₀ _ hdir_pos.ne']
    exact hscale_pos
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hscale_pos.le (norm_nonneg dir)),
      div_mul_cancel₀ _ hdir_pos.ne']
    exact min_le_right _ _
  · intro t ht hmem
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨s, hs, hys⟩
    by_cases hhit : c ∈ segSet s
    · have hs_hit : s ∈ Γ_hit := Finset.mem_filter.mpr ⟨hs, hhit⟩
      have hm_ge : badM s ≤ m := Finset.le_sup (f := badM) hs_hit
      rcases hhit with ⟨t₀, _, hc_eq⟩
      rcases hys with ⟨t₁, _, hy_eq⟩
      have heq_vec : t • v = (t₁ - t₀) • (s.2 - s.1) := by
        have hsub : (c + t • v) - c = (s.1 + t₁ • (s.2 - s.1)) - (s.1 + t₀ • (s.2 - s.1)) := by
          rw [hy_eq, hc_eq]
        simpa [sub_smul] using hsub
      by_cases hdiff : t₁ - t₀ = 0
      · rw [hdiff, zero_smul] at heq_vec
        have hv0 : v = 0 := (smul_eq_zero.mp heq_vec).resolve_left ht.1.ne'
        have hvn : ‖v‖ = scale := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hscale_pos.le (norm_nonneg dir)),
            div_mul_cancel₀ _ hdir_pos.ne']
        rw [hv0, norm_zero] at hvn
        linarith
      · have heq_dir : (t * (scale / ‖dir‖) / (t₁ - t₀)) • dir = s.2 - s.1 := by
          have := congrArg (fun x : P2 => (t₁ - t₀)⁻¹ • x) heq_vec
          simp only [smul_smul, inv_mul_cancel₀ hdiff, one_smul] at this
          rw [← this]
          dsimp [v]
          rw [smul_smul]
          ring_nf
        have hzero := hbadM s m hm_ge _ heq_dir
        have htpos : 0 < t := ht.1
        have hnum : t * (scale / ‖dir‖) ≠ 0 := mul_ne_zero htpos.ne' (div_ne_zero hscale_pos.ne' hdir_pos.ne')
        exact div_ne_zero hnum hdiff hzero
    · have hs_miss : s ∈ Γ_miss := Finset.mem_filter.mpr ⟨hs, hhit⟩
      have hdist_ge : R ≤ dist c (c + t • v) := hR s hs_miss (c + t • v) hys
      have hdist_lt : dist c (c + t • v) < R := by
        rw [dist_eq_norm]
        have hnorm_sub : ‖c - (c + t • v)‖ = t * ‖v‖ := by
          have : c - (c + t • v) = (-t) • v := by simp [neg_smul]
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_neg (neg_lt_zero.mpr ht.1), neg_neg]
        have hvn : ‖v‖ = scale := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hscale_pos.le (norm_nonneg dir)),
            div_mul_cancel₀ _ hdir_pos.ne']
        rw [hnorm_sub, hvn]
        have h1 : t * scale ≤ 1 * scale := mul_le_mul_of_nonneg_right ht.2 hscale_pos.le
        have h2 : scale ≤ R / 2 := min_le_left _ _
        linarith
      linarith

private noncomputable def retractMap (p₀ : Sphere) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    C(Sphere, Sphere) :=
  let w : Sphere → ℝ := fun x => max 0 (min 1 (2 - 2 * dist x p₀ / ρ))
  let u : Sphere → E3 := fun x => (1 - w x) • x.1 + w x • p₀.1
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x => le_max_left _ _
  have hw_le_one : ∀ x, w x ≤ 1 := fun x => max_le (by norm_num) (min_le_left _ _)
  have hw_cont : Continuous w := by
    refine Continuous.max continuous_const (Continuous.min continuous_const ?_)
    exact continuous_const.sub ((continuous_const.mul (continuous_id.dist continuous_const)).div_const ρ)
  have hu_cont : Continuous u := by
    refine Continuous.add ((continuous_const.sub hw_cont).smul continuous_subtype_val)
      (hw_cont.smul continuous_const)
  have hu_pos : ∀ x : Sphere, 0 < ‖u x‖ := by
    intro x
    by_cases hx : dist x p₀ < ρ
    · have hx1 : ‖x.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.2
      have hp1 : ‖p₀.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using p₀.2
      have htri : ‖x.1 - w x • (x.1 - p₀.1)‖ ≥ ‖x.1‖ - w x * ‖x.1 - p₀.1‖ := by
        have := norm_sub_norm_le x.1 (w x • (x.1 - p₀.1))
        rw [norm_smul, Real.norm_of_nonneg (hw_nonneg x)] at this
        linarith
      have heq : u x = x.1 - w x • (x.1 - p₀.1) := by
        dsimp [u]; rw [sub_smul, smul_sub, one_smul]; abel
      rw [heq]
      have hdx : ‖x.1 - p₀.1‖ = dist x p₀ := rfl
      have hlt1 : w x * ‖x.1 - p₀.1‖ < 1 := by
        rw [hdx]
        calc w x * dist x p₀ ≤ 1 * dist x p₀ := mul_le_mul_of_nonneg_right (hw_le_one x) dist_nonneg
        _ = dist x p₀ := one_mul _
        _ < ρ := hx
        _ ≤ 1 / 2 := hρ1
        _ < 1 := by norm_num
      linarith
    · have hw0 : w x = 0 := by
        have hle : 2 - 2 * dist x p₀ / ρ ≤ 0 := by
          have h1 : 2 ≤ 2 * dist x p₀ / ρ := by rw [le_div_iff₀ hρ0]; linarith [not_lt.mp hx]
          linarith
        dsimp [w]
        exact max_eq_left (min_le_of_right_le hle)
      have heq : u x = x.1 := by dsimp [u]; rw [hw0]; simp
      have hx1 : ‖x.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.2
      rw [heq, hx1]; norm_num
  { toFun := fun x => ⟨‖u x‖⁻¹ • u x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (hu_pos x).ne']⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact (Continuous.inv₀ hu_cont.norm (fun x => (hu_pos x).ne')).smul hu_cont }

private lemma retractMap_eq_self (p₀ : Sphere) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (x : Sphere) (hx : ρ ≤ dist x p₀) :
    retractMap p₀ ρ hρ0 hρ1 x = x := by
  ext i
  dsimp [retractMap]
  have hw0 : max 0 (min 1 (2 - 2 * dist x p₀ / ρ)) = 0 := by
    have h1 : 2 ≤ 2 * dist x p₀ / ρ := by rw [le_div_iff₀ hρ0]; linarith
    exact max_eq_left (min_le_of_right_le (by linarith))
  rw [hw0]
  have hx1 : ‖x.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.2
  simp [hx1]

private lemma retractMap_eq_center (p₀ : Sphere) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (x : Sphere) (hx : dist x p₀ ≤ ρ / 2) :
    retractMap p₀ ρ hρ0 hρ1 x = p₀ := by
  ext i
  dsimp [retractMap]
  have hw1 : max 0 (min 1 (2 - 2 * dist x p₀ / ρ)) = 1 := by
    have h1 : 2 * dist x p₀ / ρ ≤ 1 := by rw [div_le_iff₀ hρ0]; linarith
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  rw [hw1]
  have hp1 : ‖p₀.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using p₀.2
  simp [hp1]

private lemma retractMap_dist_le (p₀ : Sphere) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (x : Sphere) (hx : dist x p₀ ≤ ρ) :
    dist (retractMap p₀ ρ hρ0 hρ1 x) p₀ ≤ dist x p₀ := by
  let w := max 0 (min 1 (2 - 2 * dist x p₀ / ρ))
  let u : E3 := (1 - w) • x.1 + w • p₀.1
  have hw0 : 0 ≤ w := le_max_left _ _
  have hw1 : w ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hx1 : ‖x.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.2
  have hp1 : ‖p₀.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using p₀.2
  have hu_le : ‖u‖ ≤ 1 := by
    calc ‖(1 - w) • x.1 + w • p₀.1‖ ≤ ‖(1 - w) • x.1‖ + ‖w • p₀.1‖ := norm_add_le _ _
    _ = (1 - w) * ‖x.1‖ + w * ‖p₀.1‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hw0]
    _ = 1 := by rw [hx1, hp1]; ring
  have hinner_x : ‖x.1 - p₀.1‖ ^ 2 = 2 - 2 * @inner ℝ E3 _ x.1 p₀.1 := by
    rw [norm_sub_sq_real, hx1, hp1]; ring
  have hα_pos : 0 ≤ @inner ℝ E3 _ x.1 p₀.1 := by
    have hdx : ‖x.1 - p₀.1‖ = dist x p₀ := rfl
    have hsq : ‖x.1 - p₀.1‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [hdx]; nlinarith [dist_nonneg (x := x) (y := p₀)]
    linarith
  have hinner_u : @inner ℝ E3 _ x.1 p₀.1 ≤ @inner ℝ E3 _ u p₀.1 := by
    dsimp [u]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp1]
    nlinarith [show @inner ℝ E3 _ x.1 p₀.1 ≤ 1 from by linarith [hinner_x, sq_nonneg ‖x.1 - p₀.1‖]]
  let y := retractMap p₀ ρ hρ0 hρ1 x
  have hy1 : ‖y.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using y.2
  have hy_pos : 0 < ‖u‖ := by
    have hdx : ‖x.1 - p₀.1‖ = dist x p₀ := rfl
    have heq : u = x.1 - w • (x.1 - p₀.1) := by dsimp [u]; rw [sub_smul, smul_sub, one_smul]; abel
    have htri : ‖x.1 - w • (x.1 - p₀.1)‖ ≥ ‖x.1‖ - w * ‖x.1 - p₀.1‖ := by
      have := norm_sub_norm_le x.1 (w • (x.1 - p₀.1))
      rw [norm_smul, Real.norm_of_nonneg hw0] at this
      linarith
    have hle : w * ‖x.1 - p₀.1‖ ≤ 1 / 2 := by
      rw [hdx]; nlinarith [dist_nonneg (x := x) (y := p₀)]
    rw [heq]; linarith
  have hinner_y : @inner ℝ E3 _ u p₀.1 ≤ @inner ℝ E3 _ y.1 p₀.1 := by
    have hy_eq : y.1 = ‖u‖⁻¹ • u := rfl
    rw [hy_eq, real_inner_smul_left]
    have h1 : 1 ≤ ‖u‖⁻¹ := (one_le_inv₀ hy_pos).mpr hu_le
    nlinarith
  have hinner_y_sq : ‖y.1 - p₀.1‖ ^ 2 = 2 - 2 * @inner ℝ E3 _ y.1 p₀.1 := by
    rw [norm_sub_sq_real, hy1, hp1]; ring
  have hsq_le : dist y p₀ ^ 2 ≤ dist x p₀ ^ 2 := by
    change ‖y.1 - p₀.1‖ ^ 2 ≤ ‖x.1 - p₀.1‖ ^ 2
    linarith
  nlinarith [dist_nonneg (x := y) (y := p₀), dist_nonneg (x := x) (y := p₀)]

private structure State (p : ℕ → Sphere) (n : ℕ) where
  f : C(Sphere, P2)
  segs : Finset (P2 × P2)
  h_img : ∀ x : Sphere, f x ∈ ⋃ s ∈ segs, segSet s
  h_uniq : ∀ i < n, ∀ x : Sphere, x ≠ p i → f x ≠ f (p i)

private noncomputable def initState (p : ℕ → Sphere) : State p 0 where
  f := ContinuousMap.const Sphere (0 : P2)
  segs := {((0 : P2), (0 : P2))}
  h_img x := by
    simp only [Set.mem_iUnion, Finset.mem_singleton, exists_prop, exists_eq_left]
    exact ⟨0, by simp, by simp⟩
  h_uniq i hi := absurd hi (Nat.not_lt_zero i)

private lemma stepState (p : ℕ → Sphere) (hp : Function.Injective p)
    (n : ℕ) (st : State p n) :
    ∃ st' : State p (n + 1),
      (∀ x, dist (st'.f x) (st.f x) ≤ (1 / 2 : ℝ) ^ (n + 1)) ∧
      (∀ i < n, st'.f (p i) = st.f (p i)) ∧
      (∀ i < n, ∀ x : Sphere, x ≠ p i →
        (1 - (1 / 2 : ℝ) ^ (n + 1)) * dist (st.f x) (st.f (p i)) ≤ dist (st'.f x) (st'.f (p i))) := by
  classical
  have hr0 : ∃ r0 : ℝ, 0 < r0 ∧ r0 ≤ 1 / 2 ∧ ∀ i < n, r0 ≤ (1 / 3 : ℝ) * dist (p n) (p i) := by
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨1 / 2, by norm_num, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn0
      let dmin := (Finset.range n).inf' hne (fun i => dist (p n) (p i))
      have hdmin_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        intro i hi
        rw [Finset.mem_range] at hi
        exact dist_pos.mpr (fun h => Nat.ne_of_gt hi (hp h))
      refine ⟨min (1 / 2) (dmin / 3), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
      intro i hi
      have hle : dmin ≤ dist (p n) (p i) := Finset.inf'_le _ (Finset.mem_range.mpr hi)
      have hle2 : min (1 / 2) (dmin / 3) ≤ dmin / 3 := min_le_right _ _
      linarith
  rcases hr0 with ⟨r0, hr0_pos, hr0_half, hr0_dist⟩
  have hM : ∃ M : ℝ, 0 < M ∧ M ≤ 1 ∧
      ∀ i < n, ∀ x ∈ Metric.closedBall (p n) r0, M ≤ dist (st.f x) (st.f (p i)) := by
    have hex : ∀ i : ℕ, i ∈ Finset.range n →
        ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Metric.closedBall (p n) r0, m ≤ dist (st.f x) (st.f (p i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hne : (Metric.closedBall (p n) r0).Nonempty := ⟨p n, Metric.mem_closedBall_self hr0_pos.le⟩
      have hcomp : IsCompact (Metric.closedBall (p n) r0) := isCompact_closedBall (p n) r0
      obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne
        (st.f.continuous.dist continuous_const).continuousOn
      have hx₀_ne : x₀ ≠ p i := by
        intro heq
        have h1 : dist x₀ (p n) ≤ r0 := Metric.mem_closedBall.mp hx₀
        rw [heq, dist_comm] at h1
        have h2 := hr0_dist i hi
        have hpos : 0 < dist (p n) (p i) := dist_pos.mpr (fun h => Nat.ne_of_gt hi (hp h))
        linarith
      have hpos : 0 < dist (st.f x₀) (st.f (p i)) := dist_pos.mpr (st.h_uniq i hi x₀ hx₀_ne)
      exact ⟨dist (st.f x₀) (st.f (p i)), hpos, fun x hx => hmin hx⟩
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨1, one_pos, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · choose m hm using hex
      have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn0
      let M₀ := (Finset.range n).attach.inf' hne.attach (fun i => m i.1 i.2)
      have hM₀_pos : 0 < M₀ := by
        rw [Finset.lt_inf'_iff]
        intro i _
        exact (hm i.1 i.2).1
      refine ⟨min 1 M₀, lt_min one_pos hM₀_pos, min_le_left _ _, fun i hi x hx => ?_⟩
      have hi' : i ∈ Finset.range n := Finset.mem_range.mpr hi
      have h1 : M₀ ≤ m i hi' := Finset.inf'_le _ (Finset.mem_attach _ ⟨i, hi'⟩)
      exact le_trans (min_le_right _ _) (le_trans h1 ((hm i hi').2 x hx))
  rcases hM with ⟨M, hM_pos, hM_le1, hM_bound⟩
  have hcont : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r0 ∧
      ∀ x ∈ Metric.closedBall (p n) ρ, dist (st.f x) (st.f (p n)) ≤ (1 / 2 : ℝ) ^ (n + 3) * M := by
    have hcont_at := Metric.continuous_iff.mp st.f.continuous (p n) ((1 / 2 : ℝ) ^ (n + 3) * M) (by positivity)
    rcases hcont_at with ⟨δ, hδ_pos, hδ⟩
    refine ⟨min r0 (δ / 2), lt_min hr0_pos (half_pos hδ_pos), min_le_left _ _, fun x hx => ?_⟩
    have hx_lt : dist x (p n) < δ := lt_of_le_of_lt (le_trans (Metric.mem_closedBall.mp hx) (min_le_right _ _))
      (half_lt_self_iff.mpr hδ_pos)
    exact (hδ x hx_lt).le
  rcases hcont with ⟨ρ, hρ_pos, hρ_le_r0, hρ_osc⟩
  have hρ_half : ρ ≤ 1 / 2 := le_trans hρ_le_r0 hr0_half
  obtain ⟨v, hv_pos, hv_le, hv_avoid⟩ := avoid_segments st.segs (st.f (p n)) ((1 / 2 : ℝ) ^ (n + 2) * M) (by positivity)
  let ret := retractMap (p n) ρ hρ_pos hρ_half
  let bump : C(Sphere, ℝ) :=
    ⟨fun x => max 0 (1 - 2 * dist x (p n) / ρ), by fun_prop⟩
  let f' : C(Sphere, P2) :=
    ⟨fun x => st.f (ret x) + bump x • v,
      (st.f.continuous.comp ret.continuous).add (bump.continuous.smul continuous_const)⟩
  have hf'_img : ∀ x : Sphere, f' x ∈ ⋃ s ∈ insert (st.f (p n), st.f (p n) + v) st.segs, segSet s := by
    intro x
    by_cases hx : dist x (p n) ≤ ρ / 2
    · have hret : ret x = p n := retractMap_eq_center (p n) ρ hρ_pos hρ_half x hx
      have hbump0 : 0 ≤ bump x := le_max_left _ _
      have hbump1 : bump x ≤ 1 := by
        dsimp [bump]
        exact max_le (by norm_num) (by linarith [div_nonneg (mul_nonneg zero_le_two (dist_nonneg (x := x) (y := p n))) hρ_pos.le])
      refine Set.mem_iUnion.mpr ⟨(st.f (p n), st.f (p n) + v),
        Set.mem_iUnion.mpr ⟨Finset.mem_insert_self _ _, ?_⟩⟩
      refine ⟨bump x, ⟨hbump0, hbump1⟩, ?_⟩
      dsimp [f']; rw [hret]; simp
    · have hbump : bump x = 0 := by
        dsimp [bump]
        have : 1 ≤ 2 * dist x (p n) / ρ := by
          rw [one_le_div hρ_pos]; linarith [not_le.mp hx]
        exact max_eq_left (by linarith)
      have hf'_eq : f' x = st.f (ret x) := by dsimp [f']; rw [hbump, zero_smul, add_zero]
      rw [hf'_eq]
      rcases Set.mem_iUnion.mp (st.h_img (ret x)) with ⟨s, hs⟩
      rcases Set.mem_iUnion.mp hs with ⟨hs', hys⟩
      exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨Finset.mem_insert_of_mem hs', hys⟩⟩
  have hf'_uniq : ∀ i < n + 1, ∀ x : Sphere, x ≠ p i → f' x ≠ f' (p i) := by
    intro i hi x hne
    have hp_out : ∀ j < n, ρ ≤ dist (p j) (p n) := fun j hj => by
      have := hr0_dist j hj
      rw [dist_comm] at this
      have hpos : 0 < dist (p j) (p n) := dist_pos.mpr (fun h => Nat.ne_of_gt hj (hp h.symm))
      linarith
    have hret_pn : ret (p n) = p n := retractMap_eq_center (p n) ρ hρ_pos hρ_half (p n) (by rw [dist_self]; positivity)
    have hbump_pn : bump (p n) = 1 := by dsimp [bump]; simp
    have hfpn : f' (p n) = st.f (p n) + v := by dsimp [f']; rw [hret_pn, hbump_pn, one_smul]
    have hfn_not_in : st.f (p n) + v ∉ ⋃ s ∈ st.segs, segSet s := by
      have := hv_avoid 1 (by norm_num)
      simpa using this
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hin | hieq
    · have hpi_dist := hp_out i hin
      have hret_pi : ret (p i) = p i := retractMap_eq_self (p n) ρ hρ_pos hρ_half (p i) hpi_dist
      have hbump_pi : bump (p i) = 0 := by
        dsimp [bump]
        have : 1 ≤ 2 * dist (p i) (p n) / ρ := by rw [one_le_div hρ_pos]; linarith
        exact max_eq_left (by linarith)
      have hfpi : f' (p i) = st.f (p i) := by dsimp [f']; rw [hret_pi, hbump_pi, zero_smul, add_zero]
      rw [hfpi]
      by_cases hx_in : x ∈ Metric.closedBall (p n) ρ
      · have hx_r0 : x ∈ Metric.closedBall (p n) r0 :=
          Metric.closedBall_subset_closedBall hρ_le_r0 hx_in
        have hM_x := hM_bound i hin x hx_r0
        have hdist_diff : dist (f' x) (st.f x) ≤ (1 / 2 : ℝ) ^ (n + 1) * M := by
          have hret_in : ret x ∈ Metric.closedBall (p n) ρ := by
            rw [Metric.mem_closedBall] at hx_in ⊢
            exact le_trans (retractMap_dist_le (p n) ρ hρ_pos hρ_half x hx_in) hx_in
          have h1 := hρ_osc (ret x) hret_in
          have h2 := hρ_osc x hx_in
          have h3 : ‖bump x • v‖ ≤ (1 / 2 : ℝ) ^ (n + 2) * M := by
            have hb0 : 0 ≤ bump x := le_max_left _ _
            have hb1 : bump x ≤ 1 := by
              dsimp [bump]
              exact max_le (by norm_num) (by linarith [div_nonneg (mul_nonneg zero_le_two (dist_nonneg (x := x) (y := p n))) hρ_pos.le])
            rw [norm_smul, Real.norm_of_nonneg hb0]
            calc bump x * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
            _ = ‖v‖ := one_mul _
            _ ≤ (1 / 2 : ℝ) ^ (n + 2) * M := hv_le
          dsimp [f']
          calc dist (st.f (ret x) + bump x • v) (st.f x)
              ≤ dist (st.f (ret x) + bump x • v) (st.f (ret x)) + dist (st.f (ret x)) (st.f x) := dist_triangle _ _ _
            _ = ‖bump x • v‖ + dist (st.f (ret x)) (st.f x) := by rw [dist_eq_norm, add_sub_cancel_left]
            _ ≤ ‖bump x • v‖ + (dist (st.f (ret x)) (st.f (p n)) + dist (st.f (p n)) (st.f x)) := by
                gcongr; exact dist_triangle _ _ _
            _ ≤ (1 / 2 : ℝ) ^ (n + 2) * M + ((1 / 2 : ℝ) ^ (n + 3) * M + (1 / 2 : ℝ) ^ (n + 3) * M) := by
                rw [dist_comm (st.f (p n))]; gcongr
            _ = (1 / 2 : ℝ) ^ (n + 1) * M := by ring
        have hpos_dist : 0 < dist (f' x) (st.f (p i)) := by
          have htri := dist_triangle (st.f x) (f' x) (st.f (p i))
          have hsub : dist (st.f x) (st.f (p i)) - dist (f' x) (st.f x) ≤ dist (f' x) (st.f (p i)) := by
            rw [dist_comm (f' x) (st.f x)]; linarith
          have hhalf : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
            simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) (by omega : 1 ≤ n + 1)
          nlinarith
        exact dist_pos.mp hpos_dist
      · have hx_ge : ρ ≤ dist x (p n) := le_of_not_ge (by simpa [Metric.mem_closedBall] using hx_in)
        have hret_x := retractMap_eq_self (p n) ρ hρ_pos hρ_half x hx_ge
        have hbump_x : bump x = 0 := by
          dsimp [bump]
          have : 1 ≤ 2 * dist x (p n) / ρ := by rw [one_le_div hρ_pos]; linarith
          exact max_eq_left (by linarith)
        have hfx : f' x = st.f x := by dsimp [f']; rw [hret_x, hbump_x, zero_smul, add_zero]
        rw [hfx]
        exact st.h_uniq i hin x hne
    · rw [hieq] at hne ⊢
      rw [hfpn]
      by_cases hx : dist x (p n) < ρ / 2
      · have hret_x := retractMap_eq_center (p n) ρ hρ_pos hρ_half x hx.le
        have hfx : f' x = st.f (p n) + bump x • v := by dsimp [f']; rw [hret_x]
        rw [hfx]
        intro heq
        have hsub : bump x • v = v := by
          have := congrArg (fun z => z - st.f (p n)) heq
          simpa using this
        have hbump_lt : bump x < 1 := by
          dsimp [bump]
          have hpos_dx : 0 < dist x (p n) := dist_pos.mpr hne
          have h1 : 0 < 2 * dist x (p n) / ρ := by positivity
          exact max_lt (by norm_num) (by linarith)
        have hv_zero : (bump x - 1) • v = 0 := by rw [sub_smul, one_smul, hsub, sub_self]
        have hne0 : bump x - 1 ≠ 0 := sub_ne_zero.mpr hbump_lt.ne
        have hv0 : v = 0 := (smul_eq_zero.mp hv_zero).resolve_left hne0
        rw [hv0, norm_zero] at hv_pos
        exact lt_irrefl 0 hv_pos
      · have hx_ge : ρ / 2 ≤ dist x (p n) := not_lt.mp hx
        have hbump_x : bump x = 0 := by
          dsimp [bump]
          have : 1 ≤ 2 * dist x (p n) / ρ := by rw [one_le_div hρ_pos]; linarith
          exact max_eq_left (by linarith)
        have hfx : f' x = st.f (ret x) := by dsimp [f']; rw [hbump_x, zero_smul, add_zero]
        rw [hfx]
        intro heq
        apply hfn_not_in
        rw [← heq]
        exact st.h_img (ret x)
  refine ⟨⟨f', insert (st.f (p n), st.f (p n) + v) st.segs, hf'_img, hf'_uniq⟩, ?_, ?_, ?_⟩
  · intro x
    by_cases hx_in : x ∈ Metric.closedBall (p n) ρ
    · have hret_in : ret x ∈ Metric.closedBall (p n) ρ := by
        rw [Metric.mem_closedBall] at hx_in ⊢
        exact le_trans (retractMap_dist_le (p n) ρ hρ_pos hρ_half x hx_in) hx_in
      have h1 := hρ_osc (ret x) hret_in
      have h2 := hρ_osc x hx_in
      have h3 : ‖bump x • v‖ ≤ (1 / 2 : ℝ) ^ (n + 2) * M := by
        have hb0 : 0 ≤ bump x := le_max_left _ _
        have hb1 : bump x ≤ 1 := by
          dsimp [bump]
          exact max_le (by norm_num) (by linarith [div_nonneg (mul_nonneg zero_le_two (dist_nonneg (x := x) (y := p n))) hρ_pos.le])
        rw [norm_smul, Real.norm_of_nonneg hb0]
        calc bump x * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
        _ = ‖v‖ := one_mul _
        _ ≤ (1 / 2 : ℝ) ^ (n + 2) * M := hv_le
      have hbound : dist (f' x) (st.f x) ≤ (1 / 2 : ℝ) ^ (n + 1) * M := by
        dsimp [f']
        calc dist (st.f (ret x) + bump x • v) (st.f x)
            ≤ dist (st.f (ret x) + bump x • v) (st.f (ret x)) + dist (st.f (ret x)) (st.f x) := dist_triangle _ _ _
          _ = ‖bump x • v‖ + dist (st.f (ret x)) (st.f x) := by rw [dist_eq_norm, add_sub_cancel_left]
          _ ≤ ‖bump x • v‖ + (dist (st.f (ret x)) (st.f (p n)) + dist (st.f (p n)) (st.f x)) := by
              gcongr; exact dist_triangle _ _ _
          _ ≤ (1 / 2 : ℝ) ^ (n + 2) * M + ((1 / 2 : ℝ) ^ (n + 3) * M + (1 / 2 : ℝ) ^ (n + 3) * M) := by
              rw [dist_comm (st.f (p n))]; gcongr
          _ = (1 / 2 : ℝ) ^ (n + 1) * M := by ring
      exact le_trans hbound (mul_le_of_le_one_right (by positivity) hM_le1)
    · have hx_ge : ρ ≤ dist x (p n) := le_of_not_ge (by simpa [Metric.mem_closedBall] using hx_in)
      have hret_x := retractMap_eq_self (p n) ρ hρ_pos hρ_half x hx_ge
      have hbump_x : bump x = 0 := by
        dsimp [bump]
        have : 1 ≤ 2 * dist x (p n) / ρ := by rw [one_le_div hρ_pos]; linarith
        exact max_eq_left (by linarith)
      have hfx : f' x = st.f x := by dsimp [f']; rw [hret_x, hbump_x, zero_smul, add_zero]
      rw [hfx, dist_self]
      positivity
  · intro i hi
    have hpi_dist : ρ ≤ dist (p i) (p n) := by
      have := hr0_dist i hi
      rw [dist_comm] at this
      have hpos : 0 < dist (p i) (p n) := dist_pos.mpr (fun h => Nat.ne_of_gt hi (hp h.symm))
      linarith
    have hret_pi := retractMap_eq_self (p n) ρ hρ_pos hρ_half (p i) hpi_dist
    have hbump_pi : bump (p i) = 0 := by
      dsimp [bump]
      have : 1 ≤ 2 * dist (p i) (p n) / ρ := by rw [one_le_div hρ_pos]; linarith
      exact max_eq_left (by linarith)
    dsimp [f']; rw [hret_pi, hbump_pi, zero_smul, add_zero]
  · intro i hi x hne
    have hpi_dist : ρ ≤ dist (p i) (p n) := by
      have := hr0_dist i hi
      rw [dist_comm] at this
      have hpos : 0 < dist (p i) (p n) := dist_pos.mpr (fun h => Nat.ne_of_gt hi (hp h.symm))
      linarith
    have hfpi : f' (p i) = st.f (p i) := by
      have hret_pi := retractMap_eq_self (p n) ρ hρ_pos hρ_half (p i) hpi_dist
      have hbump_pi : bump (p i) = 0 := by
        dsimp [bump]
        have : 1 ≤ 2 * dist (p i) (p n) / ρ := by rw [one_le_div hρ_pos]; linarith
        exact max_eq_left (by linarith)
      dsimp [f']; rw [hret_pi, hbump_pi, zero_smul, add_zero]
    rw [hfpi]
    by_cases hx_in : x ∈ Metric.closedBall (p n) ρ
    · have hx_r0 : x ∈ Metric.closedBall (p n) r0 :=
        Metric.closedBall_subset_closedBall hρ_le_r0 hx_in
      have hM_x := hM_bound i hi x hx_r0
      have hret_in : ret x ∈ Metric.closedBall (p n) ρ := by
        rw [Metric.mem_closedBall] at hx_in ⊢
        exact le_trans (retractMap_dist_le (p n) ρ hρ_pos hρ_half x hx_in) hx_in
      have h1 := hρ_osc (ret x) hret_in
      have h2 := hρ_osc x hx_in
      have h3 : ‖bump x • v‖ ≤ (1 / 2 : ℝ) ^ (n + 2) * M := by
        have hb0 : 0 ≤ bump x := le_max_left _ _
        have hb1 : bump x ≤ 1 := by
          dsimp [bump]
          exact max_le (by norm_num) (by linarith [div_nonneg (mul_nonneg zero_le_two (dist_nonneg (x := x) (y := p n))) hρ_pos.le])
        rw [norm_smul, Real.norm_of_nonneg hb0]
        calc bump x * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
        _ = ‖v‖ := one_mul _
        _ ≤ (1 / 2 : ℝ) ^ (n + 2) * M := hv_le
      have hbound : dist (f' x) (st.f x) ≤ (1 / 2 : ℝ) ^ (n + 1) * M := by
        dsimp [f']
        calc dist (st.f (ret x) + bump x • v) (st.f x)
            ≤ dist (st.f (ret x) + bump x • v) (st.f (ret x)) + dist (st.f (ret x)) (st.f x) := dist_triangle _ _ _
          _ = ‖bump x • v‖ + dist (st.f (ret x)) (st.f x) := by rw [dist_eq_norm, add_sub_cancel_left]
          _ ≤ ‖bump x • v‖ + (dist (st.f (ret x)) (st.f (p n)) + dist (st.f (p n)) (st.f x)) := by
              gcongr; exact dist_triangle _ _ _
          _ ≤ (1 / 2 : ℝ) ^ (n + 2) * M + ((1 / 2 : ℝ) ^ (n + 3) * M + (1 / 2 : ℝ) ^ (n + 3) * M) := by
              rw [dist_comm (st.f (p n))]; gcongr
          _ = (1 / 2 : ℝ) ^ (n + 1) * M := by ring
      have hbound2 : dist (f' x) (st.f x) ≤ (1 / 2 : ℝ) ^ (n + 1) * dist (st.f x) (st.f (p i)) :=
        le_trans hbound (mul_le_mul_of_nonneg_left hM_x (by positivity))
      have htri := dist_triangle (st.f x) (f' x) (st.f (p i))
      rw [dist_comm (st.f x) (f' x)] at htri
      linarith
    · have hx_ge : ρ ≤ dist x (p n) := le_of_not_ge (by simpa [Metric.mem_closedBall] using hx_in)
      have hret_x := retractMap_eq_self (p n) ρ hρ_pos hρ_half x hx_ge
      have hbump_x : bump x = 0 := by
        dsimp [bump]
        have : 1 ≤ 2 * dist x (p n) / ρ := by rw [one_le_div hρ_pos]; linarith
        exact max_eq_left (by linarith)
      have hfx : f' x = st.f x := by dsimp [f']; rw [hret_x, hbump_x, zero_smul, add_zero]
      rw [hfx]
      nlinarith [dist_nonneg (x := st.f x) (y := st.f (p i)),
        show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) by positivity]

private noncomputable def seq (p : ℕ → Sphere) (hp : Function.Injective p) :
    (n : ℕ) → State p n
  | 0 => initState p
  | n + 1 => Classical.choose (stepState p hp n (seq p hp n))

end Proof

lemma main_proof :
    ¬ (∀ f : C(Sphere, ℝ × ℝ),
      ∃ V : Set (Set.range f), V.Nonempty ∧ IsOpen V ∧
        ∀ y ∈ V, ∃ a b : Sphere, a ≠ b ∧ f a = y.val ∧ f b = y.val) := by
  intro hall
  obtain ⟨p, hp_inj, hp_dense⟩ := exists_dense_inj_seq
  have hstep_dist : ∀ n : ℕ, ∀ x : Sphere,
      dist ((seq p hp_inj (n + 1)).f x) ((seq p hp_inj n).f x) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
    fun n x => (Classical.choose_spec (stepState p hp_inj n (seq p hp_inj n))).1 x
  have hstep_fix : ∀ n i : ℕ, i < n →
      (seq p hp_inj (n + 1)).f (p i) = (seq p hp_inj n).f (p i) :=
    fun n i hi => (Classical.choose_spec (stepState p hp_inj n (seq p hp_inj n))).2.1 i hi
  have hstep_ratio : ∀ n i : ℕ, i < n → ∀ x : Sphere, x ≠ p i →
      (1 - (1 / 2 : ℝ) ^ (n + 1)) * dist ((seq p hp_inj n).f x) ((seq p hp_inj n).f (p i)) ≤
        dist ((seq p hp_inj (n + 1)).f x) ((seq p hp_inj (n + 1)).f (p i)) :=
    fun n i hi x hx => (Classical.choose_spec (stepState p hp_inj n (seq p hp_inj n))).2.2 i hi x hx
  have hcauchy : ∀ x : Sphere, CauchySeq (fun n => (seq p hp_inj n).f x) := by
    intro x
    refine cauchySeq_of_le_geometric (1 / 2) (1 / 2) (by norm_num) fun n => ?_
    rw [dist_comm]
    have := hstep_dist n x
    simpa [pow_succ, mul_comm] using this
  let fLimFun : Sphere → P2 := fun x => Filter.limUnder Filter.atTop (fun n => (seq p hp_inj n).f x)
  have htend : ∀ x : Sphere, Filter.Tendsto (fun n => (seq p hp_inj n).f x) Filter.atTop (nhds (fLimFun x)) :=
    fun x => (hcauchy x).tendsto_limUnder
  have hunif : TendstoUniformly (fun n x => (seq p hp_inj n).f x) fLimFun Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn x => ?_⟩
    have hbd := dist_le_of_le_geometric_of_tendsto (1 / 2) (1 / 2) (by norm_num)
      (fun m => by rw [dist_comm]; simpa [pow_succ, mul_comm] using hstep_dist m x)
      (htend x) (n := n)
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hdiv : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) = (1 / 2 : ℝ) ^ n := by ring
    rw [dist_comm]
    linarith
  have hfLim_cont : Continuous fLimFun :=
    hunif.continuous (Filter.Eventually.of_forall fun n => (seq p hp_inj n).f.continuous).frequently
  let fLim : C(Sphere, P2) := ⟨fLimFun, hfLim_cont⟩
  have huniq_lim : ∀ i : ℕ, ∀ x : Sphere, x ≠ p i → fLim x ≠ fLim (p i) := by
    intro i x hx
    have hpos0 : 0 < dist ((seq p hp_inj (i + 1)).f x) ((seq p hp_inj (i + 1)).f (p i)) :=
      dist_pos.mpr ((seq p hp_inj (i + 1)).h_uniq i (Nat.lt_succ_self i) x hx)
    have hlower : ∀ k : ℕ,
        (1 / 2 + (1 / 2 : ℝ) ^ (k + 1)) * dist ((seq p hp_inj (i + 1)).f x) ((seq p hp_inj (i + 1)).f (p i)) ≤
          dist ((seq p hp_inj (i + 1 + k)).f x) ((seq p hp_inj (i + 1 + k)).f (p i)) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hstep := hstep_ratio (i + 1 + k) i (by omega) x hx
        have hcoeff : (1 / 2 + (1 / 2 : ℝ) ^ (k + 1 + 1)) ≤
            (1 - (1 / 2 : ℝ) ^ (i + 1 + k + 1)) * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1)) := by
          have hpow1 : (1 / 2 : ℝ) ^ (i + 1 + k + 1) ≤ (1 / 2 : ℝ) ^ (k + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hnonneg : (0 : ℝ) ≤ 1 / 2 + (1 / 2 : ℝ) ^ (k + 1) := by positivity
          have hmul : (1 - (1 / 2 : ℝ) ^ (k + 2)) * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1)) ≤
              (1 - (1 / 2 : ℝ) ^ (i + 1 + k + 1)) * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1)) := by
            gcongr
          have h2 : (1 / 2 + (1 / 2 : ℝ) ^ (k + 2)) ≤
              (1 - (1 / 2 : ℝ) ^ (k + 2)) * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1)) := by
            have heq : (1 - (1 / 2 : ℝ) ^ (k + 2)) * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1)) -
                (1 / 2 + (1 / 2 : ℝ) ^ (k + 2)) =
                (1 / 2 : ℝ) ^ (k + 3) - (1 / 2 : ℝ) ^ (2 * k + 3) := by
              have h1' : (1 / 2 : ℝ) ^ (k + 1) = 2 * (1 / 2 : ℝ) ^ (k + 2) := by
                rw [pow_succ]; ring
              have h2' : (1 / 2 : ℝ) ^ (k + 2) = 2 * (1 / 2 : ℝ) ^ (k + 3) := by
                rw [pow_succ]; ring
              have h3' : (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (2 * k + 3) := by
                rw [← pow_add]; congr 1; omega
              linear_combination 1 / 2 * h2' - h3' - 1 / 2 * h1' + (h1' - 2 * (1 / 2 : ℝ) ^ (k + 2))
            have hge : (1 / 2 : ℝ) ^ (2 * k + 3) ≤ (1 / 2 : ℝ) ^ (k + 3) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            linarith
          exact le_trans h2 hmul
        calc (1 / 2 + (1 / 2 : ℝ) ^ (k + 1 + 1)) * dist ((seq p hp_inj (i + 1)).f x) ((seq p hp_inj (i + 1)).f (p i))
            ≤ (1 - (1 / 2 : ℝ) ^ (i + 1 + k + 1)) *
                (1 / 2 + (1 / 2 : ℝ) ^ (k + 1)) * dist ((seq p hp_inj (i + 1)).f x) ((seq p hp_inj (i + 1)).f (p i)) := by
              gcongr
          _ = (1 - (1 / 2 : ℝ) ^ (i + 1 + k + 1)) *
                ((1 / 2 + (1 / 2 : ℝ) ^ (k + 1)) * dist ((seq p hp_inj (i + 1)).f x) ((seq p hp_inj (i + 1)).f (p i))) := by ring
          _ ≤ (1 - (1 / 2 : ℝ) ^ (i + 1 + k + 1)) *
                dist ((seq p hp_inj (i + 1 + k)).f x) ((seq p hp_inj (i + 1 + k)).f (p i)) := by
              gcongr
              exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
          _ ≤ dist ((seq p hp_inj (i + 1 + k + 1)).f x) ((seq p hp_inj (i + 1 + k + 1)).f (p i)) := hstep
    have hlower_half : ∀ k : ℕ,
        (1 / 2 : ℝ) * dist ((seq p hp_inj (i + 1)).f x) ((seq p hp_inj (i + 1)).f (p i)) ≤
          dist ((seq p hp_inj (i + 1 + k)).f x) ((seq p hp_inj (i + 1 + k)).f (p i)) := fun k =>
      le_trans (mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) by positivity]) hpos0.le)
        (hlower k)
    have htend_dist : Filter.Tendsto
        (fun k => dist ((seq p hp_inj (i + 1 + k)).f x) ((seq p hp_inj (i + 1 + k)).f (p i)))
        Filter.atTop (nhds (dist (fLim x) (fLim (p i)))) := by
      have h1 : Filter.Tendsto (fun k => (seq p hp_inj (i + 1 + k)).f x) Filter.atTop (nhds (fLim x)) :=
        ((htend x).comp (Filter.tendsto_add_atTop_nat (i + 1))).congr
          (fun k => by dsimp; rw [Nat.add_comm])
      have h2 : Filter.Tendsto (fun k => (seq p hp_inj (i + 1 + k)).f (p i)) Filter.atTop (nhds (fLim (p i))) :=
        ((htend (p i)).comp (Filter.tendsto_add_atTop_nat (i + 1))).congr
          (fun k => by dsimp; rw [Nat.add_comm])
      exact h1.dist h2
    have hdist_lim : (1 / 2 : ℝ) * dist ((seq p hp_inj (i + 1)).f x) ((seq p hp_inj (i + 1)).f (p i)) ≤
        dist (fLim x) (fLim (p i)) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend_dist (Filter.Eventually.of_forall hlower_half)
    exact dist_pos.mp (lt_of_lt_of_le (by positivity) hdist_lim)
  obtain ⟨V, hV_ne, hV_open, hV_two⟩ := hall fLim
  rcases hV_ne with ⟨y, hy⟩
  rcases y.2 with ⟨x₀, hx₀⟩
  have hpre_open : IsOpen ((Set.rangeFactorization fLim) ⁻¹' V) :=
    hV_open.preimage (Continuous.subtype_mk hfLim_cont _)
  have hpre_ne : ((Set.rangeFactorization fLim) ⁻¹' V).Nonempty := ⟨x₀, by
    change (⟨fLim x₀, ⟨x₀, rfl⟩⟩ : Set.range fLim) ∈ V
    have : (⟨fLim x₀, ⟨x₀, rfl⟩⟩ : Set.range fLim) = y := Subtype.ext hx₀
    rwa [this]⟩
  obtain ⟨i, hz_pre⟩ := hp_dense.exists_mem_open hpre_open hpre_ne
  rcases hV_two ⟨fLim (p i), ⟨p i, rfl⟩⟩ hz_pre with ⟨a, b, hab, ha, hb⟩
  by_cases ha_eq : a = p i
  · subst ha_eq
    exact huniq_lim i b hab.symm hb
  · exact huniq_lim i a ha_eq ha

end OMA.S_mo_339745

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339745.main) :=
  OMA.S_mo_339745.main_proof
