import OMAStatements.S_mo_177165

open scoped Manifold ContDiff Topology
open Filter Metric Set

namespace OMA.P_mo_177165

private noncomputable def cStep (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then (1 / 2 : ℝ) * g (3 * x)
  else if x ≤ 2 / 3 then 1 / 2
  else 1 / 2 + (1 / 2 : ℝ) * g (3 * x - 2)

private noncomputable def cSeq : ℕ → ℝ → ℝ
  | 0 => fun x => max 0 (min 1 x)
  | n + 1 => cStep (cSeq n)

private lemma cSeq_zero_of_le (n : ℕ) {x : ℝ} (hx : x ≤ 0) : cSeq n x = 0 := by
  induction n generalizing x with
  | zero => simp only [cSeq]; rw [min_eq_right (by linarith), max_eq_left hx]
  | succ n ih =>
    simp only [cSeq, cStep]
    rw [if_pos (by linarith), ih (by linarith)]
    ring

private lemma cSeq_one_of_ge (n : ℕ) {x : ℝ} (hx : 1 ≤ x) : cSeq n x = 1 := by
  induction n generalizing x with
  | zero => simp only [cSeq]; rw [min_eq_left hx, max_eq_right (by norm_num)]
  | succ n ih =>
    simp only [cSeq, cStep]
    rw [if_neg (by linarith), if_neg (by linarith), ih (by linarith)]
    ring

private lemma cSeq_bounds (n : ℕ) (x : ℝ) : 0 ≤ cSeq n x ∧ cSeq n x ≤ 1 := by
  induction n generalizing x with
  | zero =>
    simp only [cSeq]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  | succ n ih =>
    simp only [cSeq, cStep]
    split_ifs
    · obtain ⟨h1, h2⟩ := ih (3 * x); constructor <;> linarith
    · constructor <;> norm_num
    · obtain ⟨h1, h2⟩ := ih (3 * x - 2); constructor <;> linarith

private lemma cSeq_continuous (n : ℕ) : Continuous (cSeq n) := by
  induction n with
  | zero =>
    unfold cSeq
    exact continuous_const.max (continuous_const.min continuous_id)
  | succ n ih =>
    have h1 : Continuous (fun x : ℝ => (1 / 2 : ℝ) * cSeq n (3 * x)) :=
      continuous_const.mul (ih.comp (continuous_const.mul continuous_id))
    have h2 : Continuous (fun x : ℝ => 1 / 2 + (1 / 2 : ℝ) * cSeq n (3 * x - 2)) :=
      continuous_const.add (continuous_const.mul
        (ih.comp ((continuous_const.mul continuous_id).sub continuous_const)))
    have hmid : Continuous (fun x : ℝ => if x ≤ (2 / 3 : ℝ) then (1 / 2 : ℝ)
        else 1 / 2 + (1 / 2 : ℝ) * cSeq n (3 * x - 2)) := by
      refine Continuous.if_le continuous_const h2 continuous_id continuous_const ?_
      intro x hx
      rw [cSeq_zero_of_le n (by linarith)]
      ring
    change Continuous (fun x : ℝ => if x ≤ (1 / 3 : ℝ) then (1 / 2 : ℝ) * cSeq n (3 * x)
      else if x ≤ 2 / 3 then 1 / 2 else 1 / 2 + (1 / 2 : ℝ) * cSeq n (3 * x - 2))
    refine Continuous.if_le h1 hmid continuous_id continuous_const ?_
    intro x hx
    rw [if_pos (by linarith), cSeq_one_of_ge n (by linarith)]
    ring

private lemma cSeq_dist_succ (n : ℕ) (x : ℝ) :
    dist (cSeq n x) (cSeq (n + 1) x) ≤ (1 / 2 : ℝ) ^ n := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Real.dist_eq]
    obtain ⟨a1, a2⟩ := cSeq_bounds 0 x
    obtain ⟨b1, b2⟩ := cSeq_bounds 1 x
    rw [abs_le]; constructor <;> linarith
  | succ n ih =>
    change dist (cStep (cSeq n) x) (cStep (cSeq (n + 1)) x) ≤ (1 / 2 : ℝ) ^ (n + 1)
    simp only [cStep, Real.dist_eq, pow_succ']
    split_ifs
    · have := ih (3 * x)
      rw [Real.dist_eq] at this
      calc |(1 / 2 : ℝ) * cSeq n (3 * x) - (1 / 2 : ℝ) * cSeq (n + 1) (3 * x)|
          = (1 / 2 : ℝ) * |cSeq n (3 * x) - cSeq (n + 1) (3 * x)| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by gcongr
    · simp only [sub_self, abs_zero]
      positivity
    · have := ih (3 * x - 2)
      rw [Real.dist_eq] at this
      calc |(1 / 2 + (1 / 2 : ℝ) * cSeq n (3 * x - 2)) -
            (1 / 2 + (1 / 2 : ℝ) * cSeq (n + 1) (3 * x - 2))|
          = (1 / 2 : ℝ) * |cSeq n (3 * x - 2) - cSeq (n + 1) (3 * x - 2)| := by
            have h : (1 / 2 + (1 / 2 : ℝ) * cSeq n (3 * x - 2)) -
                (1 / 2 + (1 / 2 : ℝ) * cSeq (n + 1) (3 * x - 2)) =
                (1 / 2 : ℝ) * (cSeq n (3 * x - 2) - cSeq (n + 1) (3 * x - 2)) := by ring
            rw [h, abs_mul, abs_of_pos (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by gcongr

private noncomputable def cFun (x : ℝ) : ℝ :=
  limUnder atTop (fun n => cSeq n x)

private lemma cSeq_tendsto (x : ℝ) :
    Tendsto (fun n => cSeq n x) atTop (𝓝 (cFun x)) := by
  have hc : CauchySeq (fun n => cSeq n x) :=
    cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) (fun n => by
      simpa using cSeq_dist_succ n x)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  rw [cFun, hy.limUnder_eq]
  exact hy

private lemma cSeq_tendstoUniformly :
    TendstoUniformly cSeq cFun atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn x
  have hle : dist (cSeq n x) (cFun x) ≤ 1 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) :=
    dist_le_of_le_geometric_of_tendsto (1 / 2) 1 (by norm_num)
      (fun k => by simpa using cSeq_dist_succ k x) (cSeq_tendsto x) n
  rw [dist_comm]
  have hsimp : (1 : ℝ) * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) = 2 * (1 / 2 : ℝ) ^ n := by ring
  linarith

private lemma cFun_continuous : Continuous cFun :=
  cSeq_tendstoUniformly.continuous (Eventually.of_forall cSeq_continuous).frequently

private lemma cFun_eq_step (x : ℝ) : cFun x = cStep cFun x := by
  have h1 : Tendsto (fun n => cSeq (n + 1) x) atTop (𝓝 (cFun x)) :=
    (cSeq_tendsto x).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => cSeq (n + 1) x) atTop (𝓝 (cStep cFun x)) := by
    simp only [cSeq, cStep]
    split_ifs
    · exact (cSeq_tendsto (3 * x)).const_mul _
    · exact tendsto_const_nhds
    · exact ((cSeq_tendsto (3 * x - 2)).const_mul _).const_add _
  exact tendsto_nhds_unique h1 h2

private lemma cFun_zero_of_le {x : ℝ} (hx : x ≤ 0) : cFun x = 0 :=
  tendsto_nhds_unique (cSeq_tendsto x)
    (tendsto_const_nhds.congr fun n => (cSeq_zero_of_le n hx).symm)

private lemma cFun_one_of_ge {x : ℝ} (hx : 1 ≤ x) : cFun x = 1 :=
  tendsto_nhds_unique (cSeq_tendsto x)
    (tendsto_const_nhds.congr fun n => (cSeq_one_of_ge n hx).symm)

private lemma cantor_dense_aux :
    ∀ n : ℕ, ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → (1 / 3 : ℝ) ^ n < b - a →
      ∃ x ∈ Ioo a b, ∀ᶠ y in 𝓝 x, cFun y = cFun x := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb hlen
    simp only [pow_zero] at hlen
    linarith
  | succ n ih =>
    intro a b ha hb hlen
    have hab : a < b := by
      have : (0 : ℝ) < (1 / 3 : ℝ) ^ (n + 1) := by positivity
      linarith
    by_cases h1 : b ≤ 1 / 3
    · obtain ⟨y, ⟨hy1, hy2⟩, hyU⟩ := ih (3 * a) (3 * b) (by linarith) (by linarith) (by
        rw [pow_succ'] at hlen; linarith)
      refine ⟨y / 3, ⟨by linarith, by linarith⟩, ?_⟩
      have hcont : ContinuousAt (fun z : ℝ => 3 * z) (y / 3) := by fun_prop
      have hpre : ∀ᶠ z in 𝓝 (y / 3), cFun (3 * z) = cFun y :=
        hcont.eventually (by simpa [show 3 * (y / 3) = y by ring] using hyU)
      have hlt : ∀ᶠ z in 𝓝 (y / 3), z < 1 / 3 :=
        Iio_mem_nhds (by linarith)
      filter_upwards [hpre, hlt] with z hz hzl
      rw [cFun_eq_step z, cFun_eq_step (y / 3)]
      simp only [cStep, if_pos (le_of_lt hzl), if_pos (show y / 3 ≤ 1 / 3 by linarith),
        hz, show 3 * (y / 3) = y by ring]
    · by_cases h2 : 2 / 3 ≤ a
      · obtain ⟨y, ⟨hy1, hy2⟩, hyU⟩ := ih (3 * a - 2) (3 * b - 2) (by linarith) (by linarith) (by
          rw [pow_succ'] at hlen; linarith)
        refine ⟨(y + 2) / 3, ⟨by linarith, by linarith⟩, ?_⟩
        have hcont : ContinuousAt (fun z : ℝ => 3 * z - 2) ((y + 2) / 3) := by fun_prop
        have hpre : ∀ᶠ z in 𝓝 ((y + 2) / 3), cFun (3 * z - 2) = cFun y :=
          hcont.eventually (by simpa [show 3 * ((y + 2) / 3) - 2 = y by ring] using hyU)
        have hgt : ∀ᶠ z in 𝓝 ((y + 2) / 3), 2 / 3 < z :=
          Ioi_mem_nhds (by linarith)
        filter_upwards [hpre, hgt] with z hz hzg
        rw [cFun_eq_step z, cFun_eq_step ((y + 2) / 3)]
        simp only [cStep,
          if_neg (show ¬ z ≤ 1 / 3 by linarith),
          if_neg (show ¬ z ≤ 2 / 3 by linarith),
          if_neg (show ¬ (y + 2) / 3 ≤ 1 / 3 by linarith),
          if_neg (show ¬ (y + 2) / 3 ≤ 2 / 3 by linarith),
          hz, show 3 * ((y + 2) / 3) - 2 = y by ring]
      · have h1' : 1 / 3 < b := lt_of_not_ge h1
        have h2' : a < 2 / 3 := lt_of_not_ge h2
        set lo := max a (1 / 3 : ℝ)
        set hi := min b (2 / 3 : ℝ)
        have hlo_hi : lo < hi := by
          simp only [lo, hi, max_lt_iff, lt_min_iff]
          exact ⟨⟨hab, h1'⟩, ⟨h2', by norm_num⟩⟩
        set x := (lo + hi) / 2 with hx_def
        have hx_lo : lo < x := by linarith
        have hx_hi : x < hi := by linarith
        have hx_ab : x ∈ Ioo a b := ⟨lt_of_le_of_lt (le_max_left _ _) hx_lo,
          lt_of_lt_of_le hx_hi (min_le_left _ _)⟩
        have hx_mid : x ∈ Ioo (1 / 3 : ℝ) (2 / 3) := ⟨lt_of_le_of_lt (le_max_right _ _) hx_lo,
          lt_of_lt_of_le hx_hi (min_le_right _ _)⟩
        refine ⟨x, hx_ab, ?_⟩
        filter_upwards [Ioo_mem_nhds hx_mid.1 hx_mid.2] with z hz
        rw [cFun_eq_step z, cFun_eq_step x]
        simp only [cStep,
          if_neg (show ¬ z ≤ 1 / 3 by linarith [hz.1]),
          if_pos (le_of_lt hz.2),
          if_neg (show ¬ x ≤ 1 / 3 by linarith [hx_mid.1]),
          if_pos (le_of_lt hx_mid.2)]

private lemma cantor_dense : Dense {x : ℝ | ∀ᶠ y in 𝓝 x, cFun y = cFun x} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x0, hx0⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x0 hx0
  have hIoo : Ioo (x0 - r) (x0 + r) ⊆ U := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  by_cases ha : x0 - r < 0
  · set hi := min (x0 + r) 0
    have hlt : x0 - r < hi := lt_min (by linarith) ha
    set x := (x0 - r + hi) / 2 with hx_def
    have h1 : x0 - r < x := by linarith
    have h2 : x < hi := by linarith
    refine ⟨x, hIoo ⟨h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩, ?_⟩
    have hx0' : x < 0 := lt_of_lt_of_le h2 (min_le_right _ _)
    filter_upwards [Iio_mem_nhds hx0'] with z hz
    rw [cFun_zero_of_le (le_of_lt hz), cFun_zero_of_le (le_of_lt hx0')]
  · by_cases hb : 1 < x0 + r
    · set lo := max (x0 - r) 1
      have hlt : lo < x0 + r := max_lt (by linarith) hb
      set x := (lo + (x0 + r)) / 2 with hx_def
      have h1 : lo < x := by linarith
      have h2 : x < x0 + r := by linarith
      refine ⟨x, hIoo ⟨lt_of_le_of_lt (le_max_left _ _) h1, h2⟩, ?_⟩
      have hx1' : 1 < x := lt_of_le_of_lt (le_max_right _ _) h1
      filter_upwards [Ioi_mem_nhds hx1'] with z hz
      rw [cFun_one_of_ge (le_of_lt hz), cFun_one_of_ge (le_of_lt hx1')]
    · have ha' : 0 ≤ x0 - r := le_of_not_gt ha
      have hb' : x0 + r ≤ 1 := le_of_not_gt hb
      have hpos : (0 : ℝ) < (x0 + r) - (x0 - r) := by linarith
      have hlim : Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
      obtain ⟨x, hxI, hxU⟩ := cantor_dense_aux n (x0 - r) (x0 + r) ha' hb' hn
      exact ⟨x, hIoo hxI, hxU⟩

private lemma isLocallyConstant_of_contMDiff_dense
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℝ M] [ChartedSpace ℝ N]
    (f : M → N) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f)
    (hdense : Dense {x : M | ∀ᶠ y in 𝓝 x, f y = f x}) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let φ := chartAt ℝ x
  let ψ := chartAt ℝ (f x)
  have hmd := (contMDiffAt_iff (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))).mp (hf x)
  have hcont_f : ContinuousAt f x := hmd.1
  have hcd_at : ContDiffAt ℝ ∞ (ψ ∘ f ∘ φ.symm) (φ x) := by
    have h := hmd.2
    simpa [extChartAt, φ, ψ, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] using h
  obtain ⟨u, hu, hcd_on⟩ := hcd_at.contDiffOn (m := 1) (by decide) (by decide)
  have htarget : φ.target ∈ 𝓝 (φ x) :=
    φ.open_target.mem_nhds (φ.map_source (mem_chart_source ℝ x))
  have hpre_psi : φ.symm ⁻¹' (f ⁻¹' ψ.source) ∈ 𝓝 (φ x) := by
    have h1 : f ⁻¹' ψ.source ∈ 𝓝 x :=
      hcont_f.preimage_mem_nhds (ψ.open_source.mem_nhds (mem_chart_source ℝ (f x)))
    have h2 : ContinuousAt φ.symm (φ x) := φ.continuousOn_symm.continuousAt htarget
    have h3 : φ.symm (φ x) = x := φ.left_inv (mem_chart_source ℝ x)
    rw [← h3] at h1
    exact h2.preimage_mem_nhds h1
  have hW : u ∩ φ.target ∩ (φ.symm ⁻¹' (f ⁻¹' ψ.source)) ∈ 𝓝 (φ x) :=
    Filter.inter_mem (Filter.inter_mem hu htarget) hpre_psi
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
  let B := Metric.ball (φ x) r
  have hB_u : B ⊆ u := fun y hy => (hball hy).1.1
  have hB_tgt : B ⊆ φ.target := fun y hy => (hball hy).1.2
  have hB_psi : ∀ y ∈ B, f (φ.symm y) ∈ ψ.source := fun y hy => (hball hy).2
  have hcd_B : ContDiffOn ℝ 1 (ψ ∘ f ∘ φ.symm) B := hcd_on.mono hB_u
  have hdiff_B : DifferentiableOn ℝ (ψ ∘ f ∘ φ.symm) B := hcd_B.differentiableOn (by decide)
  have hcont_fd : ContinuousOn (fderivWithin ℝ (ψ ∘ f ∘ φ.symm) B) B :=
    hcd_B.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl
  have hfd_zero : ∀ y ∈ B, fderivWithin ℝ (ψ ∘ f ∘ φ.symm) B y = 0 := by
    intro y hy
    by_contra hne
    have hnhds_ne : {z ∈ B | fderivWithin ℝ (ψ ∘ f ∘ φ.symm) B z ≠ 0} ∈ 𝓝 y := by
      have hca : ContinuousAt (fderivWithin ℝ (ψ ∘ f ∘ φ.symm) B) y :=
        hcont_fd.continuousAt (isOpen_ball.mem_nhds hy)
      have h1 : (fderivWithin ℝ (ψ ∘ f ∘ φ.symm) B) ⁻¹' {(0 : ℝ →L[ℝ] ℝ)}ᶜ ∈ 𝓝 y :=
        hca.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne)
      exact Filter.inter_mem (isOpen_ball.mem_nhds hy) h1
    obtain ⟨O, hO_sub, hO_open, hyO⟩ := _root_.mem_nhds_iff.mp hnhds_ne
    have hO_tgt : O ⊆ φ.target := fun z hz => hB_tgt (hO_sub hz).1
    have himg_open : IsOpen (φ.symm '' O) := by
      have : φ.symm '' O = φ.source ∩ φ ⁻¹' O := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨φ.map_target (hO_tgt hw), by simpa [φ.right_inv (hO_tgt hw)] using hw⟩
        · rintro ⟨hzs, hzw⟩
          exact ⟨φ z, hzw, φ.left_inv hzs⟩
      rw [this]
      exact φ.continuousOn.isOpen_inter_preimage φ.open_source hO_open
    have himg_ne : (φ.symm '' O).Nonempty := ⟨φ.symm y, y, hyO, rfl⟩
    obtain ⟨z0, hz0_img, hz0_lc⟩ := dense_iff_inter_open.mp hdense (φ.symm '' O) himg_open himg_ne
    obtain ⟨w, hwO, rfl⟩ := hz0_img
    have hwB : w ∈ B := (hO_sub hwO).1
    have hcont_symm : ContinuousAt φ.symm w :=
      φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds (hB_tgt hwB))
    have hfeq : (ψ ∘ f ∘ φ.symm) =ᶠ[𝓝 w] Function.const ℝ (ψ (f (φ.symm w))) := by
      filter_upwards [hcont_symm.eventually hz0_lc] with t ht
      simp [Function.comp, ht]
    have hfd_w : fderiv ℝ (ψ ∘ f ∘ φ.symm) w = 0 := by
      rw [hfeq.fderiv_eq, fderiv_const]
      rfl
    have hfd_eq : fderivWithin ℝ (ψ ∘ f ∘ φ.symm) B w = fderiv ℝ (ψ ∘ f ∘ φ.symm) w :=
      fderivWithin_of_isOpen isOpen_ball hwB
    exact (hO_sub hwO).2 (hfd_eq.trans hfd_w)
  have hconst_B : ∀ y ∈ B, (ψ ∘ f ∘ φ.symm) y = (ψ ∘ f ∘ φ.symm) (φ x) := fun y hy =>
    (convex_ball (φ x) r).is_const_of_fderivWithin_eq_zero hdiff_B hfd_zero hy (mem_ball_self hr)
  have hnhds_x : φ.source ∩ φ ⁻¹' B ∈ 𝓝 x :=
    Filter.inter_mem (φ.open_source.mem_nhds (mem_chart_source ℝ x))
      ((φ.continuousOn.continuousAt (φ.open_source.mem_nhds (mem_chart_source ℝ x))).preimage_mem_nhds
        (isOpen_ball.mem_nhds (mem_ball_self hr)))
  filter_upwards [hnhds_x] with z ⟨hzs, hzB⟩
  have h1 := hconst_B (φ z) hzB
  simp only [Function.comp, φ.left_inv hzs, φ.left_inv (mem_chart_source ℝ x)] at h1
  have hfz : f z ∈ ψ.source := by
    have := hB_psi (φ z) hzB
    rwa [φ.left_inv hzs] at this
  exact ψ.injOn hfz (mem_chart_source ℝ (f x)) h1

end OMA.P_mo_177165

theorem OMA.solution : type_of% @OMA.S_mo_177165.main := by
  intro h
  have hex : ∃ _c : ChartedSpace ℝ ℝ, IsManifold 𝓘(ℝ, ℝ) ∞ ℝ :=
    ⟨chartedSpaceSelf ℝ, inferInstance⟩
  obtain ⟨c, d, _, _, hf⟩ := h ℝ ℝ ℝ hex hex OMA.P_mo_177165.cFun OMA.P_mo_177165.cFun_continuous
  have hlc : IsLocallyConstant OMA.P_mo_177165.cFun :=
    @OMA.P_mo_177165.isLocallyConstant_of_contMDiff_dense ℝ ℝ _ _ c d
      OMA.P_mo_177165.cFun hf OMA.P_mo_177165.cantor_dense
  have h01 : OMA.P_mo_177165.cFun 0 = OMA.P_mo_177165.cFun 1 := congrFun (hlc.eq_const 1) 0
  rw [OMA.P_mo_177165.cFun_zero_of_le le_rfl, OMA.P_mo_177165.cFun_one_of_ge le_rfl] at h01
  norm_num at h01
