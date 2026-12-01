import OMAStatements.S_mo_137610

open Filter Topology Set

namespace OMA.P_mo_137610

private lemma exists_shift_ge_one (a b V : ℝ → ℝ)
    (hV : OMA.S_mo_137610.IsLyapunov a b V) :
    ∃ (U : ℝ → ℝ) (c : ℝ), 0 < c ∧ ContDiff ℝ 2 U ∧
      (∀ x : ℝ, 1 ≤ U x) ∧
      (∀ x : ℝ, a x * deriv U x + b x ^ 2 / 2 * deriv (deriv U) x ≤ c * U x) ∧
      (∀ M : ℝ, ∃ R : ℝ, ∀ x : ℝ, R < |x| → M ≤ U x) := by
  rcases hV with ⟨hV_cd, ⟨c, hc_pos, hLV⟩, hV_inf⟩
  obtain ⟨R0, hR0⟩ := hV_inf 0
  let R1 : ℝ := max R0 1
  have hne : (Icc (-R1) R1).Nonempty := ⟨0, by simp [R1]⟩
  obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMinOn hne hV_cd.continuous.continuousOn
  let K0 : ℝ := max 0 (1 - min 0 (V xm))
  have hK0_nonneg : 0 ≤ K0 := le_max_left _ _
  let U : ℝ → ℝ := fun x => V x + K0
  refine ⟨U, c, hc_pos, hV_cd.add contDiff_const, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : R1 < |x|
    · have hx0 : R0 < |x| := lt_of_le_of_lt (le_max_left _ _) hx
      have hVx : 0 ≤ V x := hR0 x hx0
      have h1K : 1 ≤ K0 := le_trans (by linarith [min_le_left 0 (V xm)]) (le_max_right _ _)
      dsimp [U]
      linarith
    · push Not at hx
      have hx_mem : x ∈ Icc (-R1) R1 := abs_le.mp hx
      have hVx : V xm ≤ V x := hxm hx_mem
      have hmin : min 0 (V xm) ≤ V x := (min_le_right _ _).trans hVx
      have h1K : 1 - min 0 (V xm) ≤ K0 := le_max_right _ _
      dsimp [U]
      linarith
  · intro x
    have hd1 : deriv U x = deriv V x := by
      change deriv (fun y => V y + K0) x = deriv V x
      exact deriv_add_const K0
    have hd2 : deriv (deriv U) x = deriv (deriv V) x := by
      have hfn : deriv U = deriv V := funext fun y => deriv_add_const K0
      rw [hfn]
    rw [hd1, hd2]
    dsimp [U]
    nlinarith [hLV x]
  · intro M
    obtain ⟨R, hR⟩ := hV_inf M
    refine ⟨R, fun x hx => ?_⟩
    dsimp [U]
    linarith [hR x hx]

private noncomputable def seqB (U : ℝ → ℝ) (hU_cont : Continuous U) : ℕ → ℝ
  | 0 =>
    let xm := Classical.choose (isCompact_Icc.exists_isMaxOn
      (⟨0, by simp⟩ : (Icc (-(0 : ℝ)) 0).Nonempty) hU_cont.continuousOn)
    2 * max 1 (U xm)
  | k + 1 =>
    let xm := Classical.choose (isCompact_Icc.exists_isMaxOn
      (⟨0, ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by linarith [Nat.cast_nonneg (α := ℝ) k]⟩⟩ :
        (Icc (-((k + 1 : ℕ) : ℝ)) (k + 1 : ℕ)).Nonempty) hU_cont.continuousOn)
    max (2 * seqB U hU_cont k) (2 ^ (k + 2) * max 1 (U xm))

private lemma bound_on_Icc (U : ℝ → ℝ) (hU_cont : Continuous U) (k : ℕ) :
    let xm := Classical.choose (isCompact_Icc.exists_isMaxOn
      (⟨0, by simp⟩ : (Icc (-(k : ℝ)) k).Nonempty) hU_cont.continuousOn)
    1 ≤ max 1 (U xm) ∧ ∀ x : ℝ, |x| ≤ (k : ℝ) → U x ≤ max 1 (U xm) := by
  dsimp only
  set hspec := Classical.choose_spec (isCompact_Icc.exists_isMaxOn
    (⟨0, by simp⟩ : (Icc (-(k : ℝ)) k).Nonempty) hU_cont.continuousOn)
  refine ⟨le_max_left _ _, fun x hx => ?_⟩
  exact (hspec.2 (abs_le.mp hx)).trans (le_max_right _ _)

private lemma seqB_pow_le (U : ℝ → ℝ) (hU_cont : Continuous U) (k : ℕ) :
    (2 : ℝ) ^ (k + 1) ≤ seqB U hU_cont k := by
  induction k with
  | zero =>
    have h1 := (bound_on_Icc U hU_cont 0).1
    simp [seqB]
  | succ k ih =>
    have hle : (2 : ℝ) * seqB U hU_cont k ≤ seqB U hU_cont (k + 1) := le_max_left _ _
    have hpow : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
    linarith

private lemma seqB_pos (U : ℝ → ℝ) (hU_cont : Continuous U) (k : ℕ) :
    0 < seqB U hU_cont k := by
  have h1 := seqB_pow_le U hU_cont k
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  linarith

private lemma seqB_mono (U : ℝ → ℝ) (hU_cont : Continuous U) : Monotone (seqB U hU_cont) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have hpos : 0 ≤ seqB U hU_cont k := (seqB_pos U hU_cont k).le
  have hle : 2 * seqB U hU_cont k ≤ seqB U hU_cont (k + 1) := le_max_left _ _
  linarith

private lemma seqB_step_two (U : ℝ → ℝ) (hU_cont : Continuous U) (k : ℕ) :
    2 * seqB U hU_cont k ≤ seqB U hU_cont (k + 1) :=
  le_max_left _ _

private lemma seqB_mul_bound (U : ℝ → ℝ) (hU_cont : Continuous U) {n k : ℕ} (hnk : n ≤ k)
    {x : ℝ} (hx : |x| ≤ (n : ℝ)) :
    (2 : ℝ) ^ (k + 1) * U x ≤ seqB U hU_cont k := by
  have hn : (2 : ℝ) ^ (n + 1) * U x ≤ seqB U hU_cont n := by
    cases n with
    | zero =>
      have hbx := (bound_on_Icc U hU_cont 0).2 x hx
      simpa [seqB] using hbx
    | succ m =>
      have hbx := (bound_on_Icc U hU_cont (m + 1)).2 x hx
      have hle : (2 : ℝ) ^ (m + 2) * max 1 _ ≤ seqB U hU_cont (m + 1) := le_max_right _ _
      have hmul : (2 : ℝ) ^ (m + 2) * U x ≤ (2 : ℝ) ^ (m + 2) * max 1 _ :=
        mul_le_mul_of_nonneg_left hbx (by positivity)
      exact hmul.trans (by simpa [Nat.cast_add] using hle)
  have hstep : ∀ d : ℕ, (2 : ℝ) ^ d * seqB U hU_cont n ≤ seqB U hU_cont (n + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h2 := seqB_step_two U hU_cont (n + d)
      calc
        (2 : ℝ) ^ (d + 1) * seqB U hU_cont n = 2 * ((2 : ℝ) ^ d * seqB U hU_cont n) := by ring
        _ ≤ 2 * seqB U hU_cont (n + d) := by linarith
        _ ≤ seqB U hU_cont (n + d + 1) := h2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
  have hhd := hstep d
  calc
    (2 : ℝ) ^ (n + d + 1) * U x = (2 : ℝ) ^ d * ((2 : ℝ) ^ (n + 1) * U x) := by ring
    _ ≤ (2 : ℝ) ^ d * seqB U hU_cont n := mul_le_mul_of_nonneg_left hn (by positivity)
    _ ≤ seqB U hU_cont (n + d) := hhd

private noncomputable def hTerm (B : ℕ → ℝ) (k : ℕ) (u : ℝ) : ℝ := u / (B k + u)
private noncomputable def hDeriv (B : ℕ → ℝ) (k : ℕ) (u : ℝ) : ℝ := B k / (B k + u) ^ 2
private noncomputable def hDeriv2 (B : ℕ → ℝ) (k : ℕ) (u : ℝ) : ℝ := -2 * B k / (B k + u) ^ 3

private lemma hasDerivAt_hTerm {B : ℕ → ℝ} (hB : ∀ k, 0 < B k) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (hTerm B k) (hDeriv B k u) u := by
  have hden : B k + u ≠ 0 := (add_pos (hB k) hu).ne'
  have hnum : HasDerivAt (fun y : ℝ => y) 1 u := hasDerivAt_id u
  have hbot : HasDerivAt (fun y : ℝ => B k + y) 1 u := (hasDerivAt_id u).const_add (B k)
  refine (hnum.div hbot hden).congr_deriv ?_
  rw [hDeriv]
  field_simp [hden]
  ring

private lemma hasDerivAt_hDeriv {B : ℕ → ℝ} (hB : ∀ k, 0 < B k) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (hDeriv B k) (hDeriv2 B k u) u := by
  have hden : B k + u ≠ 0 := (add_pos (hB k) hu).ne'
  have hbot : HasDerivAt (fun y : ℝ => (B k + y) ^ 2) (2 * (B k + u) ^ 1 * 1) u :=
    ((hasDerivAt_id u).const_add (B k)).pow 2
  have hquot := (hasDerivAt_const u (B k)).div hbot (pow_ne_zero 2 hden)
  refine hquot.congr_deriv ?_
  rw [hDeriv2]
  field_simp [hden]
  ring

private lemma geom_half_summable : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1)) := by
  have h : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa [pow_succ] using h.mul_right (2 : ℝ)⁻¹

private lemma geom_half_tsum : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) = 1 := by
  have h : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [show (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1)) = fun k => (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ by
    ext k; rw [pow_succ], tsum_mul_right, h]
  norm_num

private noncomputable def phi (B : ℕ → ℝ) (u : ℝ) : ℝ := 1 + ∑' k : ℕ, hTerm B k u
private noncomputable def phiDeriv (B : ℕ → ℝ) (u : ℝ) : ℝ := ∑' k : ℕ, hDeriv B k u
private noncomputable def phiDeriv2 (B : ℕ → ℝ) (u : ℝ) : ℝ := ∑' k : ℕ, hDeriv2 B k u

private lemma hTerm_norm_le {B : ℕ → ℝ} (hBpow : ∀ k, (2 : ℝ) ^ (k + 1) ≤ B k)
    (k : ℕ) {u : ℝ} (hu : 0 < u) :
    ‖hTerm B k u‖ ≤ u * (2 : ℝ)⁻¹ ^ (k + 1) := by
  have hBk_pos : 0 < B k := lt_of_lt_of_le (by positivity) (hBpow k)
  have hden_pos : 0 < B k + u := add_pos hBk_pos hu
  rw [hTerm, Real.norm_of_nonneg (div_nonneg hu.le hden_pos.le)]
  have h1 : u / (B k + u) ≤ u / B k := div_le_div_of_nonneg_left hu.le hBk_pos (by linarith)
  have h2 : u / B k ≤ u / (2 : ℝ) ^ (k + 1) :=
    div_le_div_of_nonneg_left hu.le (by positivity) (hBpow k)
  simpa [div_eq_mul_inv, inv_pow] using h1.trans h2

private lemma hTerm_summable {B : ℕ → ℝ} (hBpow : ∀ k, (2 : ℝ) ^ (k + 1) ≤ B k)
    {u : ℝ} (hu : 0 < u) : Summable (fun k : ℕ => hTerm B k u) :=
  Summable.of_norm_bounded (geom_half_summable.mul_left u) fun k => hTerm_norm_le hBpow k hu

private lemma hDeriv_norm_le {B : ℕ → ℝ} (hBpow : ∀ k, (2 : ℝ) ^ (k + 1) ≤ B k)
    (k : ℕ) {u : ℝ} (hu : 0 < u) :
    ‖hDeriv B k u‖ ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
  have hBk_pos : 0 < B k := lt_of_lt_of_le (by positivity) (hBpow k)
  have hden_pos : 0 < B k + u := add_pos hBk_pos hu
  rw [hDeriv, Real.norm_of_nonneg (div_nonneg hBk_pos.le (sq_nonneg _))]
  have h1 : B k / (B k + u) ^ 2 ≤ B k / B k ^ 2 := by
    refine div_le_div_of_nonneg_left hBk_pos.le (sq_pos_of_pos hBk_pos) ?_
    nlinarith
  have h2 : B k / B k ^ 2 = (B k)⁻¹ := by
    rw [sq, div_mul_cancel_left₀ hBk_pos.ne']
  have h3 : (B k)⁻¹ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := inv_anti₀ (by positivity) (hBpow k)
  simpa [inv_pow] using (h1.trans_eq h2).trans h3

private lemma hDeriv_summable {B : ℕ → ℝ} (hBpow : ∀ k, (2 : ℝ) ^ (k + 1) ≤ B k)
    {u : ℝ} (hu : 0 < u) : Summable (fun k : ℕ => hDeriv B k u) :=
  Summable.of_norm_bounded geom_half_summable fun k => hDeriv_norm_le hBpow k hu

private lemma hDeriv2_norm_le {B : ℕ → ℝ} (hBpow : ∀ k, (2 : ℝ) ^ (k + 1) ≤ B k)
    (k : ℕ) {u : ℝ} (hu : 0 < u) :
    ‖hDeriv2 B k u‖ ≤ 2 * (2 : ℝ)⁻¹ ^ (k + 1) := by
  have hBk_pos : 0 < B k := lt_of_lt_of_le (by positivity) (hBpow k)
  have hden_pos : 0 < B k + u := add_pos hBk_pos hu
  rw [hDeriv2, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hden_pos 3)]
  have hnum : |-2 * B k| = 2 * B k := by
    rw [show -2 * B k = -(2 * B k) by ring, abs_neg, abs_of_pos (by positivity)]
  rw [hnum]
  have h1 : 2 * B k / (B k + u) ^ 3 ≤ 2 * B k / B k ^ 3 := by
    refine div_le_div_of_nonneg_left (by positivity) (pow_pos hBk_pos 3) ?_
    gcongr
    linarith
  have h2 : 2 * B k / B k ^ 3 = 2 * (B k ^ 2)⁻¹ := by
    rw [pow_succ, div_eq_mul_inv, mul_inv, mul_assoc]
    have : B k * (B k)⁻¹ = 1 := mul_inv_cancel₀ hBk_pos.ne'
    ring_nf
    field_simp [hBk_pos.ne']
  have hB1 : 1 ≤ B k := le_trans (by
    have : (1 : ℝ) ≤ 2 ^ (k + 1) := by norm_cast; exact Nat.one_le_two_pow
    exact this) (hBpow k)
  have hBsq : (2 : ℝ) ^ (k + 1) ≤ B k ^ 2 := by
    have : B k ≤ B k ^ 2 := by nlinarith
    exact (hBpow k).trans this
  have h3 : 2 * (B k ^ 2)⁻¹ ≤ 2 * (2 : ℝ)⁻¹ ^ (k + 1) := by
    calc
      2 * (B k ^ 2)⁻¹ ≤ 2 * ((2 : ℝ) ^ (k + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hBsq) (by norm_num)
      _ = 2 * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [inv_pow]
  exact (h1.trans_eq h2).trans h3

private lemma hasDerivAt_phi {B : ℕ → ℝ} (hBpow : ∀ k, (2 : ℝ) ^ (k + 1) ≤ B k)
    {u : ℝ} (hu : 0 < u) : HasDerivAt (phi B) (phiDeriv B u) u := by
  have hBpos : ∀ k, 0 < B k := fun k => lt_of_lt_of_le (by positivity) (hBpow k)
  have hts := hasDerivAt_tsum_of_isPreconnected geom_half_summable isOpen_Ioi isPreconnected_Ioi
    (fun k y hy => hasDerivAt_hTerm hBpos k hy)
    (fun k y hy => hDeriv_norm_le hBpow k hy)
    (by norm_num : (1 : ℝ) ∈ Ioi 0) (hTerm_summable hBpow (by norm_num)) hu
  exact hts.const_add 1

private lemma hasDerivAt_phiDeriv {B : ℕ → ℝ} (hBpow : ∀ k, (2 : ℝ) ^ (k + 1) ≤ B k)
    {u : ℝ} (hu : 0 < u) : HasDerivAt (phiDeriv B) (phiDeriv2 B u) u := by
  have hBpos : ∀ k, 0 < B k := fun k => lt_of_lt_of_le (by positivity) (hBpow k)
  exact hasDerivAt_tsum_of_isPreconnected (geom_half_summable.mul_left 2) isOpen_Ioi isPreconnected_Ioi
    (fun k y hy => hasDerivAt_hDeriv hBpos k hy)
    (fun k y hy => hDeriv2_norm_le hBpow k hy)
    (by norm_num : (1 : ℝ) ∈ Ioi 0) (hDeriv_summable hBpow (by norm_num)) hu

private lemma continuousOn_phiDeriv2 {B : ℕ → ℝ} (hBpow : ∀ k, (2 : ℝ) ^ (k + 1) ≤ B k) :
    ContinuousOn (phiDeriv2 B) (Ioi 0) := by
  have hBpos : ∀ k, 0 < B k := fun k => lt_of_lt_of_le (by positivity) (hBpow k)
  have htu : TendstoUniformlyOn (fun s u => ∑ k ∈ s, hDeriv2 B k u) (phiDeriv2 B) atTop (Ioi 0) :=
    tendstoUniformlyOn_tsum (geom_half_summable.mul_left 2) fun k u hu => hDeriv2_norm_le hBpow k hu
  refine htu.continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall fun s => ?_))
  refine continuousOn_finsetSum s fun k _ => ?_
  refine continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 3) fun u hu => ?_
  exact pow_ne_zero 3 (add_pos (hBpos k) hu).ne'

private lemma continuousOn_phiDeriv {B : ℕ → ℝ} (hBpow : ∀ k, (2 : ℝ) ^ (k + 1) ≤ B k) :
    ContinuousOn (phiDeriv B) (Ioi 0) := by
  intro u hu
  exact (hasDerivAt_phiDeriv hBpow hu).continuousAt.continuousWithinAt

private lemma phiDeriv_pos {B : ℕ → ℝ} (hBpow : ∀ k, (2 : ℝ) ^ (k + 1) ≤ B k)
    {u : ℝ} (hu : 0 < u) : 0 < phiDeriv B u := by
  have hBpos : ∀ k, 0 < B k := fun k => lt_of_lt_of_le (by positivity) (hBpow k)
  have h0 : 0 < hDeriv B 0 u := div_pos (hBpos 0) (sq_pos_of_pos (add_pos (hBpos 0) hu))
  have hle : hDeriv B 0 u ≤ phiDeriv B u :=
    (hDeriv_summable hBpow hu).le_tsum 0 fun k _ =>
      div_nonneg (hBpos k).le (sq_nonneg _)
  linarith

private lemma phiDeriv2_nonpos {B : ℕ → ℝ} (hBpow : ∀ k, (2 : ℝ) ^ (k + 1) ≤ B k)
    {u : ℝ} (hu : 0 < u) : phiDeriv2 B u ≤ 0 := by
  have hBpos : ∀ k, 0 < B k := fun k => lt_of_lt_of_le (by positivity) (hBpow k)
  refine tsum_nonpos fun k => ?_
  rw [hDeriv2, neg_mul, neg_div]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num) (hBpos k).le)
    (pow_nonneg (add_pos (hBpos k) hu).le 3))

private lemma u_mul_phiDeriv_le_phi {B : ℕ → ℝ} (hBpow : ∀ k, (2 : ℝ) ^ (k + 1) ≤ B k)
    {u : ℝ} (hu : 0 < u) : u * phiDeriv B u ≤ phi B u := by
  have hBpos : ∀ k, 0 < B k := fun k => lt_of_lt_of_le (by positivity) (hBpow k)
  have hmul : u * phiDeriv B u = ∑' k : ℕ, u * hDeriv B k u := by
    rw [phiDeriv, ← tsum_mul_left]
  rw [hmul, phi]
  have hsum_le : ∑' k : ℕ, u * hDeriv B k u ≤ ∑' k : ℕ, hTerm B k u := by
    refine ((hDeriv_summable hBpow hu).mul_left u).tsum_le_tsum (fun k => ?_)
      (hTerm_summable hBpow hu)
    have hden_pos : 0 < B k + u := add_pos (hBpos k) hu
    rw [hDeriv, hTerm]
    have h1 : u * (B k / (B k + u) ^ 2) = (u / (B k + u)) * (B k / (B k + u)) := by
      field_simp
    rw [h1]
    exact mul_le_of_le_one_right (div_nonneg hu.le hden_pos.le)
      ((div_le_one hden_pos).mpr (by linarith))
  linarith

private lemma phi_tendsto_atTop {B : ℕ → ℝ} (hBpow : ∀ k, (2 : ℝ) ^ (k + 1) ≤ B k)
    (hBmono : Monotone B) : Tendsto (phi B) atTop atTop := by
  have hBpos : ∀ k, 0 < B k := fun k => lt_of_lt_of_le (by positivity) (hBpow k)
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (M - 1))
  refine ⟨max 1 (B N), fun u hu => ?_⟩
  have hu1 : 0 < u := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hu)
  have huBN : B N ≤ u := (le_max_right _ _).trans hu
  have hterm_ge : ∀ k ∈ Finset.range N, (1 / 2 : ℝ) ≤ hTerm B k u := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hBk : B k ≤ u := (hBmono hk.le).trans huBN
    rw [hTerm]
    rw [le_div_iff₀ (add_pos (hBpos k) hu1)]
    linarith
  have hsum_ge : (N : ℝ) * (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.range N, hTerm B k u := by
    have := Finset.sum_le_sum hterm_ge
    simpa using this
  have htsum_ge : ∑ k ∈ Finset.range N, hTerm B k u ≤ ∑' k : ℕ, hTerm B k u :=
    (hTerm_summable hBpow hu1).sum_le_tsum (Finset.range N) fun k _ =>
      div_nonneg hu1.le (add_pos (hBpos k) hu1).le
  rw [phi]
  linarith

end OMA.P_mo_137610

theorem OMA.solution : type_of% @OMA.S_mo_137610.main := by
  intro a b _ ⟨V, hV⟩
  obtain ⟨U, c, hc_pos, hU_cd, hU_ge, hLU, hU_inf⟩ := OMA.P_mo_137610.exists_shift_ge_one a b V hV
  have hU_cont : Continuous U := hU_cd.continuous
  let B : ℕ → ℝ := OMA.P_mo_137610.seqB U hU_cont
  have hBpow : ∀ k, (2 : ℝ) ^ (k + 1) ≤ B k := OMA.P_mo_137610.seqB_pow_le U hU_cont
  have hBpos : ∀ k, 0 < B k := OMA.P_mo_137610.seqB_pos U hU_cont
  have hBmono : Monotone B := OMA.P_mo_137610.seqB_mono U hU_cont
  let W : ℝ → ℝ := fun x => OMA.P_mo_137610.phi B (U x)
  have hU_pos : ∀ x : ℝ, 0 < U x := fun x => lt_of_lt_of_le (by norm_num) (hU_ge x)
  have hU_diff : Differentiable ℝ U := hU_cd.differentiable (by decide)
  have hdU_cd : ContDiff ℝ 1 (deriv U) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hU_cd).2.2
  have hdU_diff : Differentiable ℝ (deriv U) := hdU_cd.differentiable (by decide)
  have hddU_cont : Continuous (deriv (deriv U)) :=
    contDiff_zero.mp ((contDiff_succ_iff_deriv (n := 0)).mp hdU_cd).2.2
  have hW_hasDeriv : ∀ x : ℝ, HasDerivAt W (OMA.P_mo_137610.phiDeriv B (U x) * deriv U x) x :=
    fun x => (OMA.P_mo_137610.hasDerivAt_phi hBpow (hU_pos x)).comp x (hU_diff x).hasDerivAt
  have hW_diff : Differentiable ℝ W := fun x => (hW_hasDeriv x).differentiableAt
  have hW_deriv_eq : deriv W = fun x => OMA.P_mo_137610.phiDeriv B (U x) * deriv U x :=
    funext fun x => (hW_hasDeriv x).deriv
  have hdW_hasDeriv : ∀ x : ℝ,
      HasDerivAt (deriv W)
        (OMA.P_mo_137610.phiDeriv2 B (U x) * deriv U x * deriv U x +
          OMA.P_mo_137610.phiDeriv B (U x) * deriv (deriv U) x) x := by
    intro x
    rw [hW_deriv_eq]
    have h1 : HasDerivAt (fun y => OMA.P_mo_137610.phiDeriv B (U y))
        (OMA.P_mo_137610.phiDeriv2 B (U x) * deriv U x) x :=
      (OMA.P_mo_137610.hasDerivAt_phiDeriv hBpow (hU_pos x)).comp x (hU_diff x).hasDerivAt
    exact h1.mul (hdU_diff x).hasDerivAt
  have hdW_diff : Differentiable ℝ (deriv W) := fun x => (hdW_hasDeriv x).differentiableAt
  have hddW_cont : Continuous (deriv (deriv W)) := by
    have hddW_eq : deriv (deriv W) = fun x =>
        OMA.P_mo_137610.phiDeriv2 B (U x) * deriv U x * deriv U x +
          OMA.P_mo_137610.phiDeriv B (U x) * deriv (deriv U) x :=
      funext fun x => (hdW_hasDeriv x).deriv
    rw [hddW_eq]
    have hc2 : Continuous (fun x => OMA.P_mo_137610.phiDeriv2 B (U x)) :=
      (OMA.P_mo_137610.continuousOn_phiDeriv2 hBpow).comp_continuous hU_cont hU_pos
    have hc1 : Continuous (fun x => OMA.P_mo_137610.phiDeriv B (U x)) :=
      (OMA.P_mo_137610.continuousOn_phiDeriv hBpow).comp_continuous hU_cont hU_pos
    exact ((hc2.mul hdU_cd.continuous).mul hdU_cd.continuous).add (hc1.mul hddU_cont)
  have hW_cd : ContDiff ℝ 2 W :=
    (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨hW_diff, fun h => absurd h (by decide),
        (contDiff_succ_iff_deriv (n := 0)).mpr
          ⟨hdW_diff, fun h => absurd h (by decide), contDiff_zero.mpr hddW_cont⟩⟩
  refine ⟨W, ⟨hW_cd, ⟨c, hc_pos, fun x => ?_⟩, fun M => ?_⟩, ⟨1, 3, fun x => ?_⟩⟩
  · have hddW_eq : deriv (deriv W) x =
        OMA.P_mo_137610.phiDeriv2 B (U x) * (deriv U x) ^ 2 +
          OMA.P_mo_137610.phiDeriv B (U x) * deriv (deriv U) x := by
      rw [(hdW_hasDeriv x).deriv]; ring
    rw [hddW_eq, hW_deriv_eq]
    have h1 : OMA.P_mo_137610.phiDeriv B (U x) * (a x * deriv U x + b x ^ 2 / 2 * deriv (deriv U) x) ≤
        OMA.P_mo_137610.phiDeriv B (U x) * (c * U x) :=
      mul_le_mul_of_nonneg_left (hLU x) (OMA.P_mo_137610.phiDeriv_pos hBpow (hU_pos x)).le
    have h2 : b x ^ 2 / 2 * (OMA.P_mo_137610.phiDeriv2 B (U x) * (deriv U x) ^ 2) ≤ 0 := by
      have hphi2 := OMA.P_mo_137610.phiDeriv2_nonpos hBpow (hU_pos x)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg hphi2 (sq_nonneg _))
    have h3 : c * (U x * OMA.P_mo_137610.phiDeriv B (U x)) ≤ c * W x :=
      mul_le_mul_of_nonneg_left (OMA.P_mo_137610.u_mul_phiDeriv_le_phi hBpow (hU_pos x)) hc_pos.le
    linarith
  · obtain ⟨Mu, hMu⟩ := Filter.tendsto_atTop_atTop.mp (OMA.P_mo_137610.phi_tendsto_atTop hBpow hBmono) M
    obtain ⟨R, hR⟩ := hU_inf Mu
    exact ⟨R, fun x hx => hMu (U x) (hR x hx)⟩
  · let N : ℕ := Nat.ceil |x|
    have hxN : |x| ≤ (N : ℝ) := Nat.le_ceil |x|
    have hN_lt : (N : ℝ) < |x| + 1 := Nat.ceil_lt_add_one (abs_nonneg x)
    have hsum := OMA.P_mo_137610.hTerm_summable hBpow (hU_pos x)
    have hsplit : ∑' k : ℕ, OMA.P_mo_137610.hTerm B k (U x) =
        ∑ k ∈ Finset.range N, OMA.P_mo_137610.hTerm B k (U x) +
          ∑' k : ℕ, OMA.P_mo_137610.hTerm B (k + N) (U x) :=
      (hsum.sum_add_tsum_nat_add N).symm
    have hhead : ∑ k ∈ Finset.range N, OMA.P_mo_137610.hTerm B k (U x) ≤ (N : ℝ) := by
      have hle : ∀ k ∈ Finset.range N, OMA.P_mo_137610.hTerm B k (U x) ≤ 1 := by
        intro k _
        rw [OMA.P_mo_137610.hTerm]
        exact (div_le_one (add_pos (hBpos k) (hU_pos x))).mpr (by linarith [hBpos k])
      simpa using Finset.sum_le_sum hle
    have htail : ∑' k : ℕ, OMA.P_mo_137610.hTerm B (k + N) (U x) ≤ 1 := by
      have hle : ∀ k : ℕ, OMA.P_mo_137610.hTerm B (k + N) (U x) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
        intro k
        have hmul := OMA.P_mo_137610.seqB_mul_bound U hU_cont (Nat.le_add_left N k) hxN
        have hpow_le : (2 : ℝ) ^ (k + 1) * U x ≤ B (k + N) := by
          have h1 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + N + 1) := by
            gcongr
            · norm_num
            · omega
          have h2 : (2 : ℝ) ^ (k + 1) * U x ≤ (2 : ℝ) ^ (k + N + 1) * U x :=
            mul_le_mul_of_nonneg_right h1 (hU_pos x).le
          exact h2.trans hmul
        rw [OMA.P_mo_137610.hTerm]
        have h1 : U x / (B (k + N) + U x) ≤ U x / B (k + N) :=
          div_le_div_of_nonneg_left (hU_pos x).le (hBpos (k + N)) (by linarith [hU_pos x])
        have h2 : U x / B (k + N) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
          rw [div_le_iff₀ (hBpos (k + N)), inv_pow, mul_comm, ← div_eq_mul_inv,
            le_div_iff₀ (by positivity)]
          linarith
        exact h1.trans h2
      have hsum_shift : Summable (fun k : ℕ => OMA.P_mo_137610.hTerm B (k + N) (U x)) :=
        (summable_nat_add_iff N).mpr hsum
      calc
        ∑' k : ℕ, OMA.P_mo_137610.hTerm B (k + N) (U x)
            ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) :=
          hsum_shift.tsum_le_tsum hle OMA.P_mo_137610.geom_half_summable
        _ = 1 := OMA.P_mo_137610.geom_half_tsum
    have hW_nonneg : 0 ≤ W x := by
      have htsum_nonneg : 0 ≤ ∑' k : ℕ, OMA.P_mo_137610.hTerm B k (U x) :=
        tsum_nonneg fun k => div_nonneg (hU_pos x).le (add_pos (hBpos k) (hU_pos x)).le
      dsimp [W, OMA.P_mo_137610.phi]
      linarith
    rw [abs_of_nonneg hW_nonneg]
    dsimp [W, OMA.P_mo_137610.phi]
    rw [hsplit]
    have hpow1 : (1 + |x|) ^ 1 = 1 + |x| := pow_one _
    rw [hpow1]
    linarith [hhead, htail, hN_lt, abs_nonneg x]
