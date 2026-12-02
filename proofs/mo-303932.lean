import OMAStatements.S_mo_303932

-- Problem: Ergodicity of differentiated processes (MathOverflow 303932)
-- Disproof: On S = l^2(N, R), take the smooth autonomous diagonal flow
--   (Phi t theta x)_n = exp(-lam(theta, n) * t) * x_n + theta * g(t, lam(theta, n)) * (1/2)^n
-- where lam(theta, n) = theta^2 + (1/4)^n and g(t, l) = (1 - exp(-l * t)) / l.
-- For every theta, theta', (Phi t theta, Phi t theta') converges globally to (x*(theta), x*(theta')),
-- so delta_{(x*(theta), x*(theta'))} is its unique invariant probability measure and satisfies SLLN.
-- Yet starting at X_0 = 0, Y_{t,0} = d/dtheta Phi t theta 0|_{theta=0} satisfies ||Y_{t,0}||^2 >= t/16
-- for t >= 1, so for G(x, y) = (1 + ||y||^2)^{-1} > 0, (1/t) * int_0^t G(X_{s,0}, Y_{s,0}) ds -> 0,
-- contradicting int G d(mu') > 0 for every Borel probability measure mu'.

namespace OMA.P_mo_303932

open OMA.S_mo_303932 MeasureTheory Filter BoundedContinuousFunction
open scoped ENNReal

noncomputable section Counterexample

abbrev S := lp (fun _ : ℕ => ℝ) 2

lemma lp_norm_sq (x : S) : ‖x‖ ^ 2 = ∑' n : ℕ, (x n) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
  simpa [Real.norm_eq_abs, sq_abs] using h

lemma lp_summable_sq (x : S) : Summable (fun n : ℕ => (x n) ^ 2) := by
  have h := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

lemma lp_mem_of_summable_sq {f : ℕ → ℝ} (hf : Summable (fun n : ℕ => (f n) ^ 2)) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa [Real.norm_eq_abs, sq_abs] using hf

lemma summable_quarter : Summable (fun n : ℕ => ((1 : ℝ) / 4) ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma tsum_quarter : (∑' n : ℕ, ((1 : ℝ) / 4) ^ n) = 4 / 3 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

def cSeq (n : ℕ) : ℝ := ((1 : ℝ) / 2) ^ n

lemma cSeq_nonneg (n : ℕ) : 0 ≤ cSeq n := by unfold cSeq; positivity

lemma abs_cSeq (n : ℕ) : |cSeq n| = cSeq n := abs_of_nonneg (cSeq_nonneg n)

lemma cSeq_sq (n : ℕ) : (cSeq n) ^ 2 = ((1 : ℝ) / 4) ^ n := by
  unfold cSeq; rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma lp_mem_of_bound {f : ℕ → ℝ} {C : ℝ} (_hC : 0 ≤ C) (hf : ∀ n, |f n| ≤ C * cSeq n) :
    Memℓp f 2 := by
  apply lp_mem_of_summable_sq
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    (summable_quarter.mul_left (C ^ 2))
  have h1 : (f n) ^ 2 ≤ (C * cSeq n) ^ 2 := by
    rw [← sq_abs (f n)]; exact pow_le_pow_left₀ (abs_nonneg _) (hf n) 2
  rwa [mul_pow, cSeq_sq] at h1

lemma lp_norm_le_of_bound (x : S) {C : ℝ} (hC : 0 ≤ C) (hx : ∀ n, |x n| ≤ C * cSeq n) :
    ‖x‖ ≤ 2 * C := by
  have hsq : ‖x‖ ^ 2 ≤ (2 * C) ^ 2 := by
    rw [lp_norm_sq]
    have hle : ∑' n : ℕ, (x n) ^ 2 ≤ ∑' n : ℕ, C ^ 2 * ((1 : ℝ) / 4) ^ n := by
      refine Summable.tsum_le_tsum (fun n => ?_) (lp_summable_sq x)
        (summable_quarter.mul_left (C ^ 2))
      have h1 : (x n) ^ 2 ≤ (C * cSeq n) ^ 2 := by
        rw [← sq_abs (x n)]; exact pow_le_pow_left₀ (abs_nonneg _) (hx n) 2
      rwa [mul_pow, cSeq_sq] at h1
    rw [tsum_mul_left, tsum_quarter] at hle
    nlinarith [sq_nonneg C]
  nlinarith [norm_nonneg x]

lemma abs_sub_le_of_hasDerivAt_le {f f' : ℝ → ℝ} {a b C : ℝ}
    (hd : ∀ x ∈ Set.Icc (min a b) (max a b), HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Set.Icc (min a b) (max a b), |f' x| ≤ C) :
    |f a - f b| ≤ C * |a - b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have h1 : ContinuousOn f (Set.Icc a b) := fun x hx =>
      (hd x ⟨le_trans (min_le_left _ _) hx.1, le_trans hx.2 (le_max_right _ _)⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab h1
      (fun x hx => hd x ⟨le_trans (min_le_left _ _) hx.1.le, le_trans hx.2.le (le_max_right _ _)⟩)
    have hfc := hb c ⟨le_trans (min_le_left _ _) hc.1.le, le_trans hc.2.le (le_max_right _ _)⟩
    have hdiff : f b - f a = f' c * (b - a) := ((eq_div_iff (sub_ne_zero.2 hab.ne')).1 hslope).symm
    rw [abs_sub_comm (f a) (f b), abs_sub_comm a b, hdiff, abs_mul, abs_of_pos (sub_pos.2 hab)]
    exact mul_le_mul_of_nonneg_right hfc (sub_pos.2 hab).le
  · simp
  · have h1 : ContinuousOn f (Set.Icc b a) := fun x hx =>
      (hd x ⟨le_trans (min_le_right _ _) hx.1, le_trans hx.2 (le_max_left _ _)⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hba h1
      (fun x hx => hd x ⟨le_trans (min_le_right _ _) hx.1.le, le_trans hx.2.le (le_max_left _ _)⟩)
    have hfc := hb c ⟨le_trans (min_le_right _ _) hc.1.le, le_trans hc.2.le (le_max_left _ _)⟩
    have hdiff : f a - f b = f' c * (a - b) := ((eq_div_iff (sub_ne_zero.2 hba.ne')).1 hslope).symm
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.2 hba)]
    exact mul_le_mul_of_nonneg_right hfc (sub_pos.2 hba).le

def lam (θ : ℝ) (n : ℕ) : ℝ := θ ^ 2 + ((1 : ℝ) / 4) ^ n

lemma lam_pos (θ : ℝ) (n : ℕ) : 0 < lam θ n := by unfold lam; positivity

def gFun (t l : ℝ) : ℝ := (1 - Real.exp (-l * t)) / l

def gDeriv (t l : ℝ) : ℝ := (l * t * Real.exp (-l * t) - (1 - Real.exp (-l * t))) / l ^ 2

def gDeriv2 (t l : ℝ) : ℝ :=
  (2 - Real.exp (-l * t) * (2 + 2 * (l * t) + (l * t) ^ 2)) / l ^ 3

lemma hasDerivAt_gFun (t : ℝ) {l : ℝ} (hl : l ≠ 0) :
    HasDerivAt (fun x => gFun t x) (gDeriv t l) l := by
  have hlin : HasDerivAt (fun x => -x * t) (-t) l := by
    simpa using ((hasDerivAt_id l).neg).mul_const t
  have h1 : HasDerivAt (fun x => 1 - Real.exp (-x * t)) (0 - Real.exp (-l * t) * (-t)) l :=
    (hasDerivAt_const l (1 : ℝ)).sub hlin.exp
  exact (h1.div (hasDerivAt_id l) hl).congr_deriv (by unfold gDeriv; dsimp only [id_eq]; ring)

lemma hasDerivAt_gDeriv (t : ℝ) {l : ℝ} (hl : l ≠ 0) :
    HasDerivAt (fun x => gDeriv t x) (gDeriv2 t l) l := by
  have hlin : HasDerivAt (fun x => -x * t) (-t) l := by
    simpa using ((hasDerivAt_id l).neg).mul_const t
  have hexp : HasDerivAt (fun x => Real.exp (-x * t)) (Real.exp (-l * t) * (-t)) l := hlin.exp
  have ha : HasDerivAt (fun x => x * t) (1 * t) l := (hasDerivAt_id l).mul_const t
  have hnum := (ha.mul hexp).sub ((hasDerivAt_const l (1 : ℝ)).sub hexp)
  have hden : HasDerivAt (fun x : ℝ => x ^ 2) (2 * l ^ (2 - 1)) l := hasDerivAt_pow 2 l
  exact (hnum.div hden (pow_ne_zero 2 hl)).congr_deriv
    (by unfold gDeriv2; dsimp only [Pi.sub_apply, Pi.mul_apply]; field_simp [hl]; ring)

lemma gFun_bounds {t l : ℝ} (ht : 0 ≤ t) (hl : 0 < l) : 0 ≤ gFun t l ∧ gFun t l ≤ t := by
  unfold gFun
  have hlt : 0 ≤ l * t := mul_nonneg hl.le ht
  have h1 : Real.exp (-l * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 1 - l * t ≤ Real.exp (-l * t) := by linarith [Real.add_one_le_exp (-l * t)]
  exact ⟨div_nonneg (by linarith) hl.le, (div_le_iff₀ hl).2 (by linarith)⟩

lemma gFun_lip_t {s t l : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hl : 0 < l) :
    |gFun s l - gFun t l| ≤ |s - t| := by
  have hderiv : ∀ u ∈ Set.Icc (min s t) (max s t),
      HasDerivAt (fun r => gFun r l) (Real.exp (-l * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun r => -l * r) (-l * 1) u := (hasDerivAt_id u).const_mul (-l)
    have h1 := ((hasDerivAt_const u (1 : ℝ)).sub hlin.exp).div_const l
    exact h1.congr_deriv (by field_simp [hl.ne']; ring)
  have hlip := abs_sub_le_of_hasDerivAt_le hderiv (C := 1) fun u hu => by
    rw [abs_of_pos (Real.exp_pos _)]
    have hu0 : 0 ≤ u := le_trans (le_min hs ht) hu.1
    exact Real.exp_le_one_iff.2 (by nlinarith)
  simpa using hlip

lemma gDeriv_abs_le {t l : ℝ} (ht : 0 ≤ t) (hl : 0 < l) : |gDeriv t l| ≤ t ^ 2 := by
  unfold gDeriv
  have hu : 0 ≤ l * t := mul_nonneg hl.le ht
  have hlo : 1 + l * t ≤ Real.exp (l * t) := by linarith [Real.add_one_le_exp (l * t)]
  have hnonpos : l * t * Real.exp (-l * t) - (1 - Real.exp (-l * t)) ≤ 0 := by
    have hmul : (1 + l * t) * Real.exp (-l * t) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right hlo (Real.exp_pos (-l * t)).le
      have hexp : Real.exp (l * t) * Real.exp (-l * t) = 1 := by
        rw [← Real.exp_add]; simp
      linarith
    linarith
  have hup : 1 - Real.exp (-l * t) - l * t * Real.exp (-l * t) ≤ (l * t) ^ 2 := by
    have h1 : 1 - Real.exp (-l * t) ≤ l * t := by linarith [Real.add_one_le_exp (-l * t)]
    have h2 : 0 ≤ 1 - Real.exp (-l * t) := by linarith [Real.exp_le_one_iff.2 (by linarith : -l * t ≤ 0)]
    nlinarith
  rw [abs_div, abs_of_nonpos hnonpos, abs_of_pos (sq_pos_of_pos hl), div_le_iff₀ (sq_pos_of_pos hl)]
  nlinarith

lemma gDeriv2_abs_le {t l : ℝ} (ht : 0 ≤ t) (hl : 0 < l) : |gDeriv2 t l| ≤ t ^ 3 := by
  unfold gDeriv2
  have hu : 0 ≤ l * t := mul_nonneg hl.le ht
  have hFd : ∀ x : ℝ, HasDerivAt (fun y => 2 - Real.exp (-y) * (2 + 2 * y + y ^ 2))
      (x ^ 2 * Real.exp (-x)) x := fun x => by
    have h1 : HasDerivAt (fun y => Real.exp (-y)) (Real.exp (-x) * (-1)) x := (hasDerivAt_id x).neg.exp
    have h2 : HasDerivAt (fun y => 2 + 2 * y + y ^ 2) ((0 + 2 * 1) + 2 * x ^ (2 - 1)) x :=
      ((hasDerivAt_const x (2 : ℝ)).add ((hasDerivAt_id x).const_mul 2)).add (hasDerivAt_pow 2 x)
    exact ((hasDerivAt_const x (2 : ℝ)).sub (h1.mul h2)).congr_deriv (by ring)
  have hlo : 0 ≤ 2 - Real.exp (-l * t) * (2 + 2 * (l * t) + (l * t) ^ 2) := by
    let F : ℝ → ℝ := fun u => 2 - Real.exp (-u) * (2 + 2 * u + u ^ 2)
    have hmono : MonotoneOn F (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun x _ => (hFd x).differentiableAt.differentiableWithinAt)
        (fun x _ => by rw [(hFd x).deriv]; positivity)
    have hge := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
    simp only [F, neg_zero, Real.exp_zero, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at hge
    rw [← neg_mul] at hge
    linarith
  have hhi : 2 - Real.exp (-l * t) * (2 + 2 * (l * t) + (l * t) ^ 2) ≤ (l * t) ^ 3 := by
    let G : ℝ → ℝ := fun u => u ^ 3 - (2 - Real.exp (-u) * (2 + 2 * u + u ^ 2))
    have hGd : ∀ x : ℝ, HasDerivAt G (x ^ 2 * (3 - Real.exp (-x))) x := fun x =>
      ((hasDerivAt_pow 3 x).sub (hFd x)).congr_deriv (by ring)
    have hmono : MonotoneOn G (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun x _ => (hGd x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hGd x).deriv]
          have hx0 : 0 ≤ x := (interior_Ici (a := (0 : ℝ)) ▸ hx).le
          have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          nlinarith [sq_nonneg x])
    have hge := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
    simp only [G, zero_pow (by norm_num : 3 ≠ 0), neg_zero, Real.exp_zero, mul_zero,
      zero_pow (by norm_num : 2 ≠ 0), add_zero] at hge
    rw [← neg_mul] at hge
    linarith
  rw [abs_div, abs_of_nonneg hlo, abs_of_pos (pow_pos hl 3), div_le_iff₀ (pow_pos hl 3)]
  nlinarith

def phiFun (t θ : ℝ) (x : S) (n : ℕ) : ℝ :=
  Real.exp (-lam θ n * t) * x n + θ * gFun t (lam θ n) * cSeq n

lemma phiFun_mem {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) (x : S) : Memℓp (phiFun t θ x) 2 := by
  have h1 : Memℓp (fun n => Real.exp (-lam θ n * t) * x n) 2 := by
    apply lp_mem_of_summable_sq
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (lp_summable_sq x)
    rw [mul_pow]
    have he : Real.exp (-lam θ n * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [lam_pos θ n])
    have he2 : Real.exp (-lam θ n * t) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-lam θ n * t)]
    nlinarith [sq_nonneg (x n)]
  have h2 : Memℓp (fun n => θ * gFun t (lam θ n) * cSeq n) 2 := by
    refine lp_mem_of_bound (C := |θ| * t) (mul_nonneg (abs_nonneg θ) ht) fun n => ?_
    have hg := gFun_bounds ht (lam_pos θ n)
    rw [abs_mul, abs_mul, abs_of_nonneg hg.1, abs_cSeq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg.2 (abs_nonneg θ)) (cSeq_nonneg n)
  exact h1.add h2

def Φ (t θ : ℝ) (x : S) : S :=
  if ht : 0 ≤ t then ⟨phiFun t θ x, phiFun_mem ht θ x⟩ else x

lemma Φ_apply {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) (x : S) (n : ℕ) :
    Φ t θ x n = phiFun t θ x n := by simp [Φ, ht]

lemma Φ_zero (θ : ℝ) (x : S) : Φ 0 θ x = x := by
  ext n; rw [Φ_apply le_rfl]; simp [phiFun, gFun]

lemma Φ_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (θ : ℝ) (x : S) :
    Φ (s + t) θ x = Φ s θ (Φ t θ x) := by
  ext n
  rw [Φ_apply (add_nonneg hs ht), Φ_apply hs]
  unfold phiFun
  rw [Φ_apply ht]
  unfold phiFun gFun
  have hl : lam θ n ≠ 0 := (lam_pos θ n).ne'
  have hexp : Real.exp (-lam θ n * (s + t)) = Real.exp (-lam θ n * s) * Real.exp (-lam θ n * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; field_simp [hl]; ring

def xStarFun (θ : ℝ) (n : ℕ) : ℝ := θ * cSeq n / lam θ n

lemma xStarFun_mem (θ : ℝ) : Memℓp (xStarFun θ) 2 := by
  by_cases hθ : θ = 0
  · subst hθ; apply lp_mem_of_summable_sq; simp [xStarFun]
  · refine lp_mem_of_bound (C := |θ|⁻¹) (inv_nonneg.2 (abs_nonneg θ)) fun n => ?_
    unfold xStarFun
    rw [abs_div, abs_mul, abs_of_pos (lam_pos θ n), abs_cSeq, div_le_iff₀ (lam_pos θ n)]
    have hlam : θ ^ 2 ≤ lam θ n := by unfold lam; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n]
    have hθpos : 0 < |θ| := abs_pos.2 hθ
    have h2 : |θ| ^ 2 = θ ^ 2 := sq_abs θ
    have h3 : |θ| * cSeq n = |θ|⁻¹ * cSeq n * θ ^ 2 := by
      have hmul : |θ|⁻¹ * θ ^ 2 = |θ| := by rw [← h2, sq]; field_simp [hθpos.ne']
      calc |θ| * cSeq n = (|θ|⁻¹ * θ ^ 2) * cSeq n := by rw [hmul]
        _ = |θ|⁻¹ * cSeq n * θ ^ 2 := by ring
    have h4 : |θ|⁻¹ * cSeq n * θ ^ 2 ≤ |θ|⁻¹ * cSeq n * lam θ n :=
      mul_le_mul_of_nonneg_left hlam (mul_nonneg (inv_nonneg.2 hθpos.le) (cSeq_nonneg n))
    exact h3.le.trans h4

def xStar (θ : ℝ) : S := ⟨xStarFun θ, xStarFun_mem θ⟩

lemma Φ_xStar {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : Φ t θ (xStar θ) = xStar θ := by
  ext n; rw [Φ_apply ht]; unfold phiFun xStar xStarFun gFun
  have hl : lam θ n ≠ 0 := (lam_pos θ n).ne'
  field_simp [hl]; ring

lemma tail_tsum_tendsto_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ => ∑' n : ℕ, f (n + N)) atTop (nhds 0) := by
  have h1 := hf.hasSum.tendsto_sum_nat
  have h2 : ∀ N : ℕ, (∑' n : ℕ, f (n + N)) = (∑' n : ℕ, f n) - ∑ n ∈ Finset.range N, f n := fun N => by
    linarith [hf.sum_add_tsum_nat_add N]
  simp_rw [h2]; simpa [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ, f n)).sub h1

lemma Φ_tendsto_xStar (θ : ℝ) (x : S) : Tendsto (fun t => Φ t θ x) atTop (nhds (xStar θ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum : Summable (fun n : ℕ => (x n - xStar θ n) ^ 2) := lp_summable_sq (x - xStar θ)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tail_tsum_tendsto_zero hsum) (ε ^ 2 / 2) (by positivity)
  have hN_bound : ∑' n : ℕ, (x (n + N) - xStar θ (n + N)) ^ 2 < ε ^ 2 / 2 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)] at h; exact h
  let Mhead : ℝ := ∑ n ∈ Finset.range N, (x n - xStar θ n) ^ 2
  let α : ℝ := ((1 : ℝ) / 4) ^ N
  have hα : 0 < α := by positivity
  obtain ⟨T, hT⟩ := exists_nat_gt (Real.log (2 * (Mhead + 1) / (ε ^ 2)) / (2 * α))
  refine ⟨max 0 T, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
  have htT : (T : ℝ) ≤ t := le_trans (le_max_right _ _) ht
  rw [dist_eq_norm]
  have hsq : ‖Φ t θ x - xStar θ‖ ^ 2 < ε ^ 2 := by
    rw [lp_norm_sq]
    have hcoord : ∀ n : ℕ, ((Φ t θ x - xStar θ) n) ^ 2 =
        Real.exp (-2 * lam θ n * t) * (x n - xStar θ n) ^ 2 := fun n => by
      change (Φ t θ x n - xStar θ n) ^ 2 = _
      rw [Φ_apply ht0]
      have hdiff : phiFun t θ x n - xStar θ n = Real.exp (-lam θ n * t) * (x n - xStar θ n) := by
        unfold phiFun xStar xStarFun gFun; have hl : lam θ n ≠ 0 := (lam_pos θ n).ne'
        field_simp [hl]; ring
      rw [hdiff, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    simp_rw [hcoord]
    have hs_all : Summable (fun n : ℕ => Real.exp (-2 * lam θ n * t) * (x n - xStar θ n) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hsum
      have he : Real.exp (-2 * lam θ n * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [lam_pos θ n])
      exact mul_le_of_le_one_left (sq_nonneg _) he
    rw [← hs_all.sum_add_tsum_nat_add N]
    have htail_le : ∑' n : ℕ, Real.exp (-2 * lam θ (n + N) * t) * (x (n + N) - xStar θ (n + N)) ^ 2 ≤
        ∑' n : ℕ, (x (n + N) - xStar θ (n + N)) ^ 2 :=
      Summable.tsum_le_tsum (fun n => mul_le_of_le_one_left (sq_nonneg _)
        (Real.exp_le_one_iff.2 (by nlinarith [lam_pos θ (n + N)])))
        ((summable_nat_add_iff N).2 hs_all) ((summable_nat_add_iff N).2 hsum)
    have hhead_lt : ∑ n ∈ Finset.range N, Real.exp (-2 * lam θ n * t) * (x n - xStar θ n) ^ 2 <
        ε ^ 2 / 2 := by
      have hexp_le : ∀ n ∈ Finset.range N, Real.exp (-2 * lam θ n * t) ≤ Real.exp (-2 * α * t) := by
        intro n hn; apply Real.exp_le_exp.2
        have h1 : α ≤ lam θ n := by
          unfold α lam
          have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) (Finset.mem_range.1 hn).le
          linarith [sq_nonneg θ]
        nlinarith
      have hsum_le : ∑ n ∈ Finset.range N, Real.exp (-2 * lam θ n * t) * (x n - xStar θ n) ^ 2 ≤
          Real.exp (-2 * α * t) * Mhead := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hexp_le n hn) (sq_nonneg _)
      have hMhead : 0 ≤ Mhead := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp_small : Real.exp (-2 * α * t) < ε ^ 2 / (2 * (Mhead + 1)) := by
        have h1 : Real.log (2 * (Mhead + 1) / ε ^ 2) < 2 * α * t := by
          have := (div_lt_iff₀ (by positivity : 0 < 2 * α)).1 (lt_of_lt_of_le hT htT); linarith
        have h2 := Real.exp_lt_exp.2 (by linarith : -2 * α * t < -Real.log (2 * (Mhead + 1) / ε ^ 2))
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h2; exact h2
      have hstep : Real.exp (-2 * α * t) * Mhead < ε ^ 2 / (2 * (Mhead + 1)) * (Mhead + 1) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
          (mul_lt_mul_of_pos_right hexp_small (by positivity))
      have hsimp : ε ^ 2 / (2 * (Mhead + 1)) * (Mhead + 1) = ε ^ 2 / 2 := by
        field_simp [show (Mhead + 1 : ℝ) ≠ 0 by linarith]
      linarith
    linarith
  nlinarith [norm_nonneg (Φ t θ x - xStar θ)]

/-- Uniform Lipschitz bound on `θ ↦ gFun t (lam θ n) + 2 θ^2 gDeriv t (lam θ n)` on `[-R, R]`. -/
lemma Ycoeff_lip {t R θ η : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R) (hθ : |θ| ≤ R) (hη : |η| ≤ R) (n : ℕ) :
    |(gFun t (lam η n) + 2 * η ^ 2 * gDeriv t (lam η n)) -
      (gFun t (lam θ n) + 2 * θ ^ 2 * gDeriv t (lam θ n))| ≤
      (6 * R * t ^ 2 + 4 * R ^ 3 * t ^ 3) * |η - θ| := by
  let ψ : ℝ → ℝ := fun u => gFun t (lam u n) + 2 * u ^ 2 * gDeriv t (lam u n)
  have hψd : ∀ u ∈ Set.Icc (min η θ) (max η θ),
      HasDerivAt ψ (6 * u * gDeriv t (lam u n) + 4 * u ^ 3 * gDeriv2 t (lam u n)) u := fun u _ => by
    have hlam_d : HasDerivAt (fun x => lam x n) (2 * u ^ (2 - 1) + 0) u :=
      (hasDerivAt_pow 2 u).add (hasDerivAt_const u _)
    have h1 := (hasDerivAt_gFun t (lam_pos u n).ne').comp u hlam_d
    have h2 := (hasDerivAt_gDeriv t (lam_pos u n).ne').comp u hlam_d
    have h3 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * u ^ (2 - 1))) u :=
      (hasDerivAt_pow 2 u).const_mul 2
    exact (h1.add (h3.mul h2)).congr_deriv (by dsimp only [Function.comp_apply]; ring)
  exact abs_sub_le_of_hasDerivAt_le hψd fun u hu => by
    have huR : |u| ≤ R := abs_le.2
      ⟨le_trans (le_min (neg_le_of_abs_le hη) (neg_le_of_abs_le hθ)) hu.1,
       le_trans hu.2 (max_le (le_of_abs_le hη) (le_of_abs_le hθ))⟩
    have hgd := gDeriv_abs_le ht (lam_pos u n)
    have hgd2 := gDeriv2_abs_le ht (lam_pos u n)
    have hu3 : |u| ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (abs_nonneg u) huR 3
    calc |6 * u * gDeriv t (lam u n) + 4 * u ^ 3 * gDeriv2 t (lam u n)|
        ≤ |6 * u * gDeriv t (lam u n)| + |4 * u ^ 3 * gDeriv2 t (lam u n)| := abs_add_le _ _
      _ = 6 * |u| * |gDeriv t (lam u n)| + 4 * |u| ^ 3 * |gDeriv2 t (lam u n)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      _ ≤ 6 * R * t ^ 2 + 4 * R ^ 3 * t ^ 3 := by
          have h1 : 6 * |u| * |gDeriv t (lam u n)| ≤ 6 * R * t ^ 2 :=
            mul_le_mul (by linarith) hgd (abs_nonneg _) (by positivity)
          have h2 : 4 * |u| ^ 3 * |gDeriv2 t (lam u n)| ≤ 4 * R ^ 3 * t ^ 3 :=
            mul_le_mul (by linarith) hgd2 (abs_nonneg _) (by positivity)
          linarith

lemma phi_force_lip {t t₀ θ θ₀ R : ℝ} (ht : 0 ≤ t) (ht₀ : 0 ≤ t₀) (hR : 1 ≤ R)
    (htR : t ≤ R) (hθR : |θ| ≤ R) (hθ0R : |θ₀| ≤ R) (n : ℕ) :
    |θ * gFun t (lam θ n) - θ₀ * gFun t₀ (lam θ₀ n)| ≤
      (R + 2 * R ^ 4) * |θ - θ₀| + R * |t - t₀| := by
  have hstep1 : |θ * gFun t (lam θ n) - θ₀ * gFun t (lam θ₀ n)| ≤ (R + 2 * R ^ 4) * |θ - θ₀| := by
    let f : ℝ → ℝ := fun η => η * gFun t (lam η n)
    have hfd : ∀ η ∈ Set.Icc (min θ θ₀) (max θ θ₀),
        HasDerivAt f (gFun t (lam η n) + 2 * η ^ 2 * gDeriv t (lam η n)) η := fun η _ => by
      have hlam_d : HasDerivAt (fun x => lam x n) (2 * η ^ (2 - 1) + 0) η :=
        (hasDerivAt_pow 2 η).add (hasDerivAt_const η _)
      have hg_d := (hasDerivAt_gFun t (lam_pos η n).ne').comp η hlam_d
      exact ((hasDerivAt_id η).mul hg_d).congr_deriv (by dsimp only [Function.comp_apply, id_eq]; ring)
    exact abs_sub_le_of_hasDerivAt_le hfd fun η hη => by
      have hηR : |η| ≤ R := abs_le.2
        ⟨le_trans (le_min (neg_le_of_abs_le hθR) (neg_le_of_abs_le hθ0R)) hη.1,
         le_trans hη.2 (max_le (le_of_abs_le hθR) (le_of_abs_le hθ0R))⟩
      have hg := gFun_bounds ht (lam_pos η n)
      have hgd := gDeriv_abs_le ht (lam_pos η n)
      have hη2 : η ^ 2 ≤ R ^ 2 := by rw [← sq_abs η]; exact pow_le_pow_left₀ (abs_nonneg _) hηR 2
      have ht2 : t ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ ht htR 2
      calc |gFun t (lam η n) + 2 * η ^ 2 * gDeriv t (lam η n)|
          ≤ |gFun t (lam η n)| + |2 * η ^ 2 * gDeriv t (lam η n)| := abs_add_le _ _
        _ = gFun t (lam η n) + 2 * η ^ 2 * |gDeriv t (lam η n)| := by
            rw [abs_of_nonneg hg.1, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg (sq_nonneg η)]
        _ ≤ R + 2 * R ^ 2 * R ^ 2 := by
            have h2 : 2 * η ^ 2 * |gDeriv t (lam η n)| ≤ 2 * R ^ 2 * R ^ 2 :=
              mul_le_mul (by linarith) (hgd.trans ht2) (abs_nonneg _) (by positivity)
            linarith [hg.2, htR]
        _ = R + 2 * R ^ 4 := by ring
  have hstep2 : |θ₀ * gFun t (lam θ₀ n) - θ₀ * gFun t₀ (lam θ₀ n)| ≤ R * |t - t₀| := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hθ0R (gFun_lip_t ht ht₀ (lam_pos θ₀ n)) (abs_nonneg _) (by positivity)
  exact (abs_sub_le _ _ _).trans (add_le_add hstep1 hstep2)

lemma Φ_continuous : Continuous (fun p : {t : ℝ // 0 ≤ t} × ℝ × S => Φ p.1.1 p.2.1 p.2.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨⟨t₀, ht₀⟩, θ₀, x₀⟩ ε hε
  have hsum := lp_summable_sq x₀
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tail_tsum_tendsto_zero hsum) ((ε / 6) ^ 2 / 8) (by positivity)
  have htail_x0 : ∑' n : ℕ, (x₀ (n + N)) ^ 2 < (ε / 6) ^ 2 / 8 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)] at h; exact h
  let headDiff : ℝ × ℝ → ℝ := fun q =>
    ∑ n ∈ Finset.range N, (Real.exp (-lam q.2 n * q.1) - Real.exp (-lam θ₀ n * t₀)) ^ 2 * (x₀ n) ^ 2
  have hhead_cont : Continuous headDiff := by unfold headDiff lam; fun_prop
  have hhead_zero : headDiff (t₀, θ₀) = 0 := by simp [headDiff]
  obtain ⟨δ₁, hδ₁, hhead_small⟩ := Metric.continuous_iff.1 hhead_cont (t₀, θ₀) ((ε / 6) ^ 2 / 2) (by positivity)
  let R : ℝ := max (|θ₀| + 1) (t₀ + 1)
  have hR : 1 ≤ R := le_trans (by linarith) (le_max_right _ _)
  let KB : ℝ := 2 * (R + 2 * R ^ 4 + R)
  have hKB : 0 < KB := by positivity
  let δ : ℝ := min (min 1 (ε / 3)) (min δ₁ (ε / (6 * KB)))
  refine ⟨δ, by positivity, ?_⟩
  rintro ⟨⟨t, ht⟩, θ, x⟩ hdist
  have hdt : |t - t₀| < δ := by
    have h1 := lt_of_le_of_lt (le_max_left _ _) hdist; simpa [Subtype.dist_eq, Real.dist_eq] using h1
  have hdθ : |θ - θ₀| < δ := by
    have h1 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hdist
    simpa [Real.dist_eq] using h1
  have hdx : ‖x - x₀‖ < δ := by
    have h1 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hdist
    simpa [dist_eq_norm] using h1
  have htR : t ≤ R := by
    have h1 : |t - t₀| < 1 := lt_of_lt_of_le hdt (le_trans (min_le_left _ _) (min_le_left _ _))
    exact le_trans (by linarith [(abs_lt.1 h1).2]) (le_max_right _ _)
  have hθR : |θ| ≤ R := by
    have h1 : |θ - θ₀| < 1 := lt_of_lt_of_le hdθ (le_trans (min_le_left _ _) (min_le_left _ _))
    have h2 : |θ| ≤ |θ₀| + |θ - θ₀| := by simpa using abs_add_le θ₀ (θ - θ₀)
    exact le_trans (by linarith) (le_max_left _ _)
  have hθ0R : |θ₀| ≤ R := le_trans (by linarith) (le_max_left _ _)
  let P1 : S := ⟨fun n => Real.exp (-lam θ n * t) * (x n - x₀ n), by
    apply lp_mem_of_summable_sq
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (lp_summable_sq (x - x₀))
    rw [mul_pow]
    have he : Real.exp (-lam θ n * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [lam_pos θ n])
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [Real.exp_pos (-lam θ n * t)])⟩
  let P2 : S := ⟨fun n => (Real.exp (-lam θ n * t) - Real.exp (-lam θ₀ n * t₀)) * x₀ n, by
    apply lp_mem_of_summable_sq
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (hsum.mul_left 4)
    rw [mul_pow]
    have he1 : Real.exp (-lam θ n * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [lam_pos θ n])
    have he2 : Real.exp (-lam θ₀ n * t₀) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [lam_pos θ₀ n])
    have hd : (Real.exp (-lam θ n * t) - Real.exp (-lam θ₀ n * t₀)) ^ 2 ≤ 4 := by
      nlinarith [Real.exp_pos (-lam θ n * t), Real.exp_pos (-lam θ₀ n * t₀)]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)⟩
  let P3 : S := ⟨fun n => (θ * gFun t (lam θ n) - θ₀ * gFun t₀ (lam θ₀ n)) * cSeq n, by
    refine lp_mem_of_bound (C := 2 * R ^ 2) (by positivity) fun n => ?_
    have hg1 := gFun_bounds ht (lam_pos θ n)
    have hg2 := gFun_bounds ht₀ (lam_pos θ₀ n)
    rw [abs_mul, abs_cSeq]
    refine mul_le_mul_of_nonneg_right ?_ (cSeq_nonneg n)
    have ht0R : t₀ ≤ R := le_trans (by linarith) (le_max_right _ _)
    have hb1 : |θ| * gFun t (lam θ n) ≤ R * R := mul_le_mul hθR (hg1.2.trans htR) hg1.1 (by positivity)
    have hb2 : |θ₀| * gFun t₀ (lam θ₀ n) ≤ R * R := mul_le_mul hθ0R (hg2.2.trans ht0R) hg2.1 (by positivity)
    calc |θ * gFun t (lam θ n) - θ₀ * gFun t₀ (lam θ₀ n)|
        ≤ |θ * gFun t (lam θ n)| + |θ₀ * gFun t₀ (lam θ₀ n)| := abs_sub _ _
      _ = |θ| * gFun t (lam θ n) + |θ₀| * gFun t₀ (lam θ₀ n) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hg1.1, abs_of_nonneg hg2.1]
      _ ≤ 2 * R ^ 2 := by nlinarith⟩
  have hdecomp : Φ t θ x - Φ t₀ θ₀ x₀ = P1 + P2 + P3 := by
    ext n; change Φ t θ x n - Φ t₀ θ₀ x₀ n = P1 n + P2 n + P3 n
    rw [Φ_apply ht, Φ_apply ht₀]; dsimp only [phiFun, P1, P2, P3]; ring
  have hP1 : ‖P1‖ < ε / 3 := by
    have hle : ‖P1‖ ≤ ‖x - x₀‖ := by
      have hsq : ‖P1‖ ^ 2 ≤ ‖x - x₀‖ ^ 2 := by
        rw [lp_norm_sq, lp_norm_sq]
        refine Summable.tsum_le_tsum (fun n => ?_) (lp_summable_sq P1) (lp_summable_sq (x - x₀))
        dsimp only [P1]; rw [mul_pow]
        have he : Real.exp (-lam θ n * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [lam_pos θ n])
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [Real.exp_pos (-lam θ n * t)])
      nlinarith only [hsq, norm_nonneg P1, norm_nonneg (x - x₀)]
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hdx (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hP2 : ‖P2‖ < ε / 3 := by
    have hsq : ‖P2‖ ^ 2 < (ε / 3) ^ 2 := by
      rw [lp_norm_sq, ← (lp_summable_sq P2).sum_add_tsum_nat_add N]
      have hhead : ∑ n ∈ Finset.range N, (P2 n) ^ 2 < (ε / 6) ^ 2 / 2 := by
        have hq : dist (t, θ) (t₀, θ₀) < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨lt_of_lt_of_le hdt (le_trans (min_le_right _ _) (min_le_left _ _)),
            lt_of_lt_of_le hdθ (le_trans (min_le_right _ _) (min_le_left _ _))⟩
        have h := hhead_small (t, θ) hq
        rw [hhead_zero, Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at h
        simpa [P2, headDiff, mul_pow] using h
      have htail : ∑' n : ℕ, (P2 (n + N)) ^ 2 ≤ 4 * ∑' n : ℕ, (x₀ (n + N)) ^ 2 := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun n => ?_)
          ((summable_nat_add_iff N).2 (lp_summable_sq P2))
          (((summable_nat_add_iff N).2 hsum).mul_left 4)
        dsimp only [P2]; rw [mul_pow]
        have he1 : Real.exp (-lam θ (n + N) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [lam_pos θ (n + N)])
        have he2 : Real.exp (-lam θ₀ (n + N) * t₀) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [lam_pos θ₀ (n + N)])
        have hd : (Real.exp (-lam θ (n + N) * t) - Real.exp (-lam θ₀ (n + N) * t₀)) ^ 2 ≤ 4 := by
          nlinarith [Real.exp_pos (-lam θ (n + N) * t), Real.exp_pos (-lam θ₀ (n + N) * t₀)]
        exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
      have htail_lt : ∑' n : ℕ, (P2 (n + N)) ^ 2 < (ε / 6) ^ 2 / 2 := by linarith only [htail, htail_x0]
      have hsum_lt : (∑ n ∈ Finset.range N, (P2 n) ^ 2) + (∑' n : ℕ, (P2 (n + N)) ^ 2) < (ε / 6) ^ 2 := by
        linarith only [hhead, htail_lt]
      have hcmp : (ε / 6) ^ 2 ≤ (ε / 3) ^ 2 := by nlinarith only [hε]
      exact lt_of_lt_of_le hsum_lt hcmp
    nlinarith only [hsq, norm_nonneg P2, hε]
  have hP3 : ‖P3‖ < ε / 3 := by
    have hcoord : ∀ n : ℕ, |P3 n| ≤ ((KB / 2) * δ) * cSeq n := fun n => by
      dsimp only [P3]; rw [abs_mul, abs_cSeq]
      refine mul_le_mul_of_nonneg_right ?_ (cSeq_nonneg n)
      calc |θ * gFun t (lam θ n) - θ₀ * gFun t₀ (lam θ₀ n)|
          ≤ (R + 2 * R ^ 4) * |θ - θ₀| + R * |t - t₀| := phi_force_lip ht ht₀ hR htR hθR hθ0R n
        _ ≤ (R + 2 * R ^ 4) * δ + R * δ :=
            add_le_add (mul_le_mul_of_nonneg_left hdθ.le (by positivity))
              (mul_le_mul_of_nonneg_left hdt.le (by positivity))
        _ = (KB / 2) * δ := by dsimp only [KB]; ring
    have hnorm := lp_norm_le_of_bound P3 (by positivity) hcoord
    have hδKB : KB * δ ≤ ε / 6 := by
      have hδ_le : δ ≤ ε / (6 * KB) := le_trans (min_le_right _ _) (min_le_right _ _)
      have hmul := (le_div_iff₀ (by positivity : 0 < 6 * KB)).1 hδ_le
      linarith only [hmul]
    linarith only [hnorm, hδKB, hε]
  rw [dist_eq_norm, hdecomp]
  calc ‖P1 + P2 + P3‖
      ≤ ‖P1 + P2‖ + ‖P3‖ := norm_add_le _ _
    _ ≤ ‖P1‖ + ‖P2‖ + ‖P3‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < ε := by linarith only [hP1, hP2, hP3]

def Yfun (t θ : ℝ) (n : ℕ) : ℝ :=
  (gFun t (lam θ n) + 2 * θ ^ 2 * gDeriv t (lam θ n)) * cSeq n

lemma Yfun_mem {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : Memℓp (Yfun t θ) 2 := by
  refine lp_mem_of_bound (C := t + 2 * θ ^ 2 * t ^ 2) (by positivity) fun n => ?_
  unfold Yfun; rw [abs_mul, abs_cSeq]
  refine mul_le_mul_of_nonneg_right ?_ (cSeq_nonneg n)
  have hg := gFun_bounds ht (lam_pos θ n)
  have hgd := gDeriv_abs_le ht (lam_pos θ n)
  calc |gFun t (lam θ n) + 2 * θ ^ 2 * gDeriv t (lam θ n)|
      ≤ |gFun t (lam θ n)| + |2 * θ ^ 2 * gDeriv t (lam θ n)| := abs_add_le _ _
    _ = gFun t (lam θ n) + 2 * θ ^ 2 * |gDeriv t (lam θ n)| := by
        rw [abs_of_nonneg hg.1, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (sq_nonneg θ)]
    _ ≤ t + 2 * θ ^ 2 * t ^ 2 := by nlinarith [sq_nonneg θ]

def Yvec {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : S := ⟨Yfun t θ, Yfun_mem ht θ⟩

lemma hasDerivAt_Φ_zero {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivAt (fun η => Φ t η 0) (Yvec ht θ) θ := by
  let R : ℝ := |θ| + 1
  let K : ℝ := 6 * R * t ^ 2 + 4 * R ^ 3 * t ^ 3
  have hK : 0 ≤ K := by positivity
  have hθR : |θ| ≤ R := by linarith
  have hquad : ∀ η, |η - θ| ≤ 1 →
      ‖Φ t η 0 - Φ t θ 0 - (η - θ) • Yvec ht θ‖ ≤ 2 * K * |η - θ| ^ 2 := by
    intro η hη1
    have hηR : |η| ≤ R := by
      have : |η| ≤ |θ| + |η - θ| := by simpa using abs_add_le θ (η - θ)
      linarith
    refine (lp_norm_le_of_bound _ (C := K * |η - θ| ^ 2) (by positivity) fun n => ?_).trans_eq (by ring)
    change |Φ t η 0 n - Φ t θ 0 n - (η - θ) * Yfun t θ n| ≤ K * |η - θ| ^ 2 * cSeq n
    rw [Φ_apply ht, Φ_apply ht]
    have h0 : ∀ η', phiFun t η' 0 n = η' * gFun t (lam η' n) * cSeq n := fun η' => by simp [phiFun]
    rw [h0 η, h0 θ]
    unfold Yfun
    have hfac : η * gFun t (lam η n) * cSeq n - θ * gFun t (lam θ n) * cSeq n -
        (η - θ) * ((gFun t (lam θ n) + 2 * θ ^ 2 * gDeriv t (lam θ n)) * cSeq n) =
      ((η * gFun t (lam η n) - η * (gFun t (lam θ n) + 2 * θ ^ 2 * gDeriv t (lam θ n))) -
       (θ * gFun t (lam θ n) - θ * (gFun t (lam θ n) + 2 * θ ^ 2 * gDeriv t (lam θ n)))) * cSeq n := by ring
    rw [hfac, abs_mul, abs_cSeq]
    refine mul_le_mul_of_nonneg_right ?_ (cSeq_nonneg n)
    let χ : ℝ → ℝ := fun u => u * gFun t (lam u n) - u * (gFun t (lam θ n) + 2 * θ ^ 2 * gDeriv t (lam θ n))
    have hχd : ∀ u ∈ Set.Icc (min η θ) (max η θ),
        HasDerivAt χ ((gFun t (lam u n) + 2 * u ^ 2 * gDeriv t (lam u n)) -
          (gFun t (lam θ n) + 2 * θ ^ 2 * gDeriv t (lam θ n))) u := fun u _ => by
      have hlam_d : HasDerivAt (fun x => lam x n) (2 * u ^ (2 - 1) + 0) u :=
        (hasDerivAt_pow 2 u).add (hasDerivAt_const u _)
      have hg_d := (hasDerivAt_gFun t (lam_pos u n).ne').comp u hlam_d
      have h1 := (hasDerivAt_id u).mul hg_d
      have h2 := (hasDerivAt_id u).mul_const (gFun t (lam θ n) + 2 * θ ^ 2 * gDeriv t (lam θ n))
      exact (h1.sub h2).congr_deriv (by dsimp only [Function.comp_apply, id_eq]; ring)
    have hlip := abs_sub_le_of_hasDerivAt_le hχd (C := K * |η - θ|) fun u hu => by
      have huR : |u| ≤ R := abs_le.2
        ⟨le_trans (le_min (neg_le_of_abs_le hηR) (neg_le_of_abs_le hθR)) hu.1,
         le_trans hu.2 (max_le (le_of_abs_le hηR) (le_of_abs_le hθR))⟩
      have huθ : |u - θ| ≤ |η - θ| := by
        rw [abs_le]
        rcases le_total η θ with h | h
        · rw [min_eq_left h] at hu; rw [max_eq_right h] at hu
          rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · rw [min_eq_right h] at hu; rw [max_eq_left h] at hu
          rw [abs_of_nonneg (by linarith)]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact (Ycoeff_lip ht (by positivity) hθR huR n).trans (mul_le_mul_of_nonneg_left huθ hK)
    simpa [χ, sq, mul_assoc] using hlip
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨min 1 (c / (2 * K + 1)), by positivity, fun η hη => ?_⟩
  have h1 : |η - θ| < 1 := by simpa [Real.dist_eq] using lt_of_lt_of_le hη (min_le_left _ _)
  have h2 : |η - θ| < c / (2 * K + 1) := by simpa [Real.dist_eq] using lt_of_lt_of_le hη (min_le_right _ _)
  have hK2 : 2 * K * |η - θ| ≤ c := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * K + 1)).1 h2
    nlinarith [abs_nonneg (η - θ)]
  calc ‖Φ t η 0 - Φ t θ 0 - (η - θ) • Yvec ht θ‖
      ≤ 2 * K * |η - θ| ^ 2 := hquad η h1.le
    _ = (2 * K * |η - θ|) * |η - θ| := by ring
    _ ≤ c * ‖η - θ‖ := by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hK2 (abs_nonneg _)

lemma contDiff_Φ_zero {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ 1 (fun θ => Φ t θ 0) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun θ => (hasDerivAt_Φ_zero ht θ).differentiableAt, ?_⟩
  have hderiv : deriv (fun θ => Φ t θ 0) = Yvec ht := funext fun θ => (hasDerivAt_Φ_zero ht θ).deriv
  rw [hderiv, Metric.continuous_iff]
  intro θ ε hε
  let R : ℝ := |θ| + 1
  let K : ℝ := 6 * R * t ^ 2 + 4 * R ^ 3 * t ^ 3
  have hK : 0 ≤ K := by positivity
  refine ⟨min 1 (ε / (2 * K + 1)), by positivity, fun η hη => ?_⟩
  have h1 : |η - θ| < 1 := by simpa [Real.dist_eq] using lt_of_lt_of_le hη (min_le_left _ _)
  have h2 : |η - θ| < ε / (2 * K + 1) := by simpa [Real.dist_eq] using lt_of_lt_of_le hη (min_le_right _ _)
  have hθR : |θ| ≤ R := by linarith
  have hηR : |η| ≤ R := by
    have : |η| ≤ |θ| + |η - θ| := by simpa using abs_add_le θ (η - θ)
    linarith
  have hbound : ‖Yvec ht η - Yvec ht θ‖ ≤ 2 * (K * |η - θ|) := by
    refine lp_norm_le_of_bound _ (by positivity) fun n => ?_
    change |Yfun t η n - Yfun t θ n| ≤ K * |η - θ| * cSeq n
    unfold Yfun; rw [← sub_mul, abs_mul, abs_cSeq]
    exact mul_le_mul_of_nonneg_right (Ycoeff_lip ht (by positivity) hθR hηR n) (cSeq_nonneg n)
  rw [dist_eq_norm]
  have := (lt_div_iff₀ (by positivity : 0 < 2 * K + 1)).1 h2
  nlinarith [abs_nonneg (η - θ)]

lemma cesaro_tendsto {f : ℝ → ℝ} {L B : ℝ} (_hB : 0 ≤ B)
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_bdd : ∀ s, 0 ≤ s → |f s| ≤ B)
    (hf_lim : Tendsto f atTop (nhds L)) :
    Tendsto (fun t : ℝ => t⁻¹ * ∫ s in (0 : ℝ)..t, f s) atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.1 hf_lim (ε / 2) (by positivity)
  let T : ℝ := max 1 T₀
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C : ℝ := T * (B + |L|)
  refine ⟨max T (2 * (C + 1) / ε), fun t ht => ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos htT
  have hint1 : IntervalIntegrable f volume 0 T :=
    (hf_cont.mono (fun s hs => by rw [Set.uIcc_of_le hT_pos.le] at hs; exact hs.1)).intervalIntegrable
  have hint2 : IntervalIntegrable f volume T t :=
    (hf_cont.mono (fun s hs => by rw [Set.uIcc_of_le htT] at hs; exact le_trans hT_pos.le hs.1)).intervalIntegrable
  have hint : IntervalIntegrable f volume 0 t := hint1.trans hint2
  have hsub : t⁻¹ * (∫ s in (0 : ℝ)..t, f s) - L = t⁻¹ * ∫ s in (0 : ℝ)..t, (f s - L) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub]
    field_simp [ht_pos.ne']
  rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (inv_pos.2 ht_pos),
    ← intervalIntegral.integral_add_adjacent_intervals (hint1.sub intervalIntegrable_const)
      (hint2.sub intervalIntegrable_const)]
  have hb1 : |∫ s in (0 : ℝ)..T, (f s - L)| ≤ C := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
      (C := B + |L|) (f := fun s => f s - L) fun s hs => by
        rw [Set.uIoc_of_le hT_pos.le] at hs; rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add (hf_bdd s hs.1.le) le_rfl)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT_pos] at h; linarith
  have hb2 : |∫ s in T..t, (f s - L)| ≤ (ε / 2) * (t - T) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := t)
      (C := ε / 2) (f := fun s => f s - L) fun s hs => by
        rw [Set.uIoc_of_le htT] at hs
        simpa [Real.dist_eq, Real.norm_eq_abs] using (hT₀ s (le_trans (le_max_right _ _) hs.1.le)).le
    have habsT : |t - T| = t - T := abs_of_nonneg (sub_nonneg.2 htT)
    rw [Real.norm_eq_abs, habsT] at h; exact h
  have hsum_le : |∫ s in (0 : ℝ)..T, (f s - L)| + |∫ s in T..t, (f s - L)| ≤ C + (ε / 2) * t := by nlinarith
  have hCt : t⁻¹ * C < ε / 2 := by
    have h2 : 2 * (C + 1) ≤ t * ε := (div_le_iff₀ hε).1 (le_trans (le_max_right _ _) ht)
    rw [inv_mul_lt_iff₀ ht_pos]; linarith
  calc t⁻¹ * |(∫ s in (0 : ℝ)..T, (f s - L)) + ∫ s in T..t, (f s - L)|
      ≤ t⁻¹ * (C + (ε / 2) * t) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans hsum_le) (inv_nonneg.2 ht_pos.le)
    _ = t⁻¹ * C + ε / 2 := by field_simp [ht_pos.ne']
    _ < ε := by linarith

lemma unique_invariant_pair (θ θ' : ℝ) :
    letI : MeasurableSpace (S × S) := borel (S × S)
    ∃! μ : Measure (S × S), IsInvariantPairMeasure Φ θ θ' μ ∧
      ∀ (F : (S × S) →ᵇ ℝ),
        ∀ᵐ ω ∂(Measure.dirac PUnit.unit), Tendsto
          (fun t : ℝ => t⁻¹ * ∫ s in (0 : ℝ)..t, F (Φ s θ 0, Φ s θ' 0))
          atTop (nhds (∫ p, F p ∂μ)) := by
  let _ : MeasurableSpace (S × S) := borel (S × S)
  have _ : BorelSpace (S × S) := ⟨rfl⟩
  let pStar : S × S := (xStar θ, xStar θ')
  refine ⟨Measure.dirac pStar, ⟨⟨inferInstance, fun t ht => ?_⟩, fun F => ?_⟩, ?_⟩
  · have hcont : Continuous (fun p : S × S => (Φ t θ p.1, Φ t θ' p.2)) :=
      (Φ_continuous.comp
        ((continuous_const (y := (⟨t, ht⟩ : {r : ℝ // 0 ≤ r}))).prodMk
          (continuous_const.prodMk continuous_fst))).prodMk
        (Φ_continuous.comp
          ((continuous_const (y := (⟨t, ht⟩ : {r : ℝ // 0 ≤ r}))).prodMk
            (continuous_const.prodMk continuous_snd)))
    ext B hB
    rw [Measure.map_apply hcont.measurable hB, Measure.dirac_apply' _ (hcont.measurable hB),
      Measure.dirac_apply' _ hB]
    have hfix : (Φ t θ pStar.1, Φ t θ' pStar.2) = pStar :=
      Prod.ext (Φ_xStar ht θ) (Φ_xStar ht θ')
    have hmem : (pStar ∈ (fun p : S × S => (Φ t θ p.1, Φ t θ' p.2)) ⁻¹' B) ↔ (pStar ∈ B) := by
      show (Φ t θ pStar.1, Φ t θ' pStar.2) ∈ B ↔ pStar ∈ B
      rw [hfix]
    by_cases hp : pStar ∈ B
    · rw [Set.indicator_of_mem (hmem.2 hp), Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem (fun h => hp (hmem.1 h)), Set.indicator_of_notMem hp]
  · rw [ae_dirac_iff MeasurableSet.of_discrete, integral_dirac]
    have hpair_cont : ContinuousOn (fun s => F (Φ s θ 0, Φ s θ' 0)) (Set.Ici 0) := by
      have h1 : Continuous (fun s : Set.Ici (0 : ℝ) => F (Φ s.1 θ 0, Φ s.1 θ' 0)) :=
        F.continuous.comp
          ((Φ_continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).prodMk
            (Φ_continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))))
      exact continuousOn_iff_continuous_domRestrict.2 h1
    have hpair_lim : Tendsto (fun s => F (Φ s θ 0, Φ s θ' 0)) atTop (nhds (F pStar)) :=
      (F.continuous.tendsto pStar).comp ((Φ_tendsto_xStar θ 0).prodMk_nhds (Φ_tendsto_xStar θ' 0))
    exact cesaro_tendsto (norm_nonneg F) hpair_cont
      (fun s _ => by simpa [Real.norm_eq_abs] using F.norm_coe_le_norm (Φ s θ 0, Φ s θ' 0))
      hpair_lim
  · rintro μ ⟨⟨hprob, hinv⟩, -⟩
    have _ : IsProbabilityMeasure μ := hprob
    have hcompl : μ ({pStar}ᶜ) = 0 := by
      have hunion : ({pStar}ᶜ : Set (S × S)) =
          ⋃ k : ℕ, {p : S × S | ((k : ℝ) + 1)⁻¹ ≤ dist p pStar} := by
        ext p; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · intro hne; obtain ⟨k, hk⟩ := exists_nat_gt (dist p pStar)⁻¹
          refine ⟨k, ?_⟩; rw [inv_le_comm₀ (by positivity) (dist_pos.2 hne)]; linarith
        · rintro ⟨k, hk⟩ hp; subst hp; simp at hk
          linarith [inv_pos.2 (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      rw [hunion]
      refine measure_iUnion_null fun k => ?_
      let A : Set (S × S) := {p : S × S | ((k : ℝ) + 1)⁻¹ ≤ dist p pStar}
      have hA_meas : MeasurableSet A :=
        (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
      let T : ℕ → S × S → S × S := fun n p => (Φ (n : ℝ) θ p.1, Φ (n : ℝ) θ' p.2)
      have hT_cont : ∀ n : ℕ, Continuous (T n) := fun n =>
        (Φ_continuous.comp
          ((continuous_const (y := (⟨(n : ℝ), Nat.cast_nonneg n⟩ : {r : ℝ // 0 ≤ r}))).prodMk
            (continuous_const.prodMk continuous_fst))).prodMk
          (Φ_continuous.comp
            ((continuous_const (y := (⟨(n : ℝ), Nat.cast_nonneg n⟩ : {r : ℝ // 0 ≤ r}))).prodMk
              (continuous_const.prodMk continuous_snd)))
      have hconst : ∀ n : ℕ, (μ A).toReal = ∫ p, (A.indicator (fun _ => (1 : ℝ))) (T n p) ∂μ := by
        intro n
        have h1 : μ A = μ ((T n) ⁻¹' A) :=
          (congrArg (fun ν => ν A) (hinv (n : ℝ) (Nat.cast_nonneg n))).symm.trans
            (Measure.map_apply (hT_cont n).measurable hA_meas)
        have hcomp : (fun p => (A.indicator (fun _ => (1 : ℝ))) (T n p)) =
            ((T n) ⁻¹' A).indicator (fun _ => (1 : ℝ)) := by
          ext p; by_cases hp : T n p ∈ A <;> simp [Set.indicator, hp]
        rw [h1, hcomp, integral_indicator_const (1 : ℝ) ((hT_cont n).measurable hA_meas)]
        simp [Measure.real]
      have htend : Tendsto (fun n : ℕ => ∫ p, (A.indicator (fun _ => (1 : ℝ))) (T n p) ∂μ)
          atTop (nhds 0) := by
        have h0 : (0 : ℝ) = ∫ _ : S × S, (0 : ℝ) ∂μ := by simp
        rw [h0]
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun n => ((measurable_const.indicator hA_meas).comp (hT_cont n).measurable).aestronglyMeasurable)
          (integrable_const 1)
          (fun n => Filter.Eventually.of_forall fun p => by by_cases hp : T n p ∈ A <;> simp [Set.indicator, hp])
          (Filter.Eventually.of_forall fun p => ?_)
        have hlim : Tendsto (fun n : ℕ => T n p) atTop (nhds pStar) :=
          ((Φ_tendsto_xStar θ p.1).prodMk_nhds (Φ_tendsto_xStar θ' p.2)).comp tendsto_natCast_atTop_atTop
        have hdist_lim : Tendsto (fun n : ℕ => dist (T n p) pStar) atTop (nhds 0) := by
          simpa [dist_self] using (hlim.dist (tendsto_const_nhds (x := pStar)))
        have hev : ∀ᶠ n : ℕ in atTop, dist (T n p) pStar < ((k : ℝ) + 1)⁻¹ :=
          hdist_lim.eventually (gt_mem_nhds (by positivity))
        refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
        have hnot : T n p ∉ A := not_le.2 hn
        simp [Set.indicator, hnot]
      have hreal0 : (μ A).toReal = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr hconst) htend
      exact (ENNReal.toReal_eq_zero_iff (μ A)).1 hreal0 |>.resolve_right (measure_ne_top μ A)
    ext B hB
    by_cases hp : pStar ∈ B
    · rw [Measure.dirac_apply' _ hB, Set.indicator_of_mem hp, Pi.one_apply]
      have hμBc : μ Bᶜ = 0 := measure_mono_null (t := {pStar}ᶜ) (fun x hx hxp => by
        have heq : x = pStar := Set.mem_singleton_iff.1 hxp
        subst heq; exact hx hp) hcompl
      have hadd := measure_add_measure_compl hB (μ := μ)
      rw [hμBc, add_zero, measure_univ] at hadd; exact hadd
    · rw [Measure.dirac_apply' _ hB, Set.indicator_of_notMem hp]
      exact measure_mono_null (t := {pStar}ᶜ) (fun x hx hxp => by
        have heq : x = pStar := Set.mem_singleton_iff.1 hxp
        subst heq; exact hp hx) hcompl

lemma norm_Yvec_zero_sq_ge {t : ℝ} (ht : 1 ≤ t) (ht0 : 0 ≤ t) : t / 16 ≤ ‖Yvec ht0 0‖ ^ 2 := by
  let n : ℕ := Nat.log 4 ⌊t⌋₊
  have ht_fl : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have h4n_le : (4 : ℝ) ^ n ≤ t :=
    le_trans (by exact_mod_cast Nat.pow_log_le_self 4 (by omega)) (Nat.floor_le ht0)
  have ht_lt_4n1 : t < (4 : ℝ) ^ (n + 1) := by
    have h2 : ⌊t⌋₊ + 1 ≤ 4 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    exact lt_of_lt_of_le (Nat.lt_floor_add_one t) (by exact_mod_cast h2)
  have hcoord_le : |Yvec ht0 0 n| ≤ ‖Yvec ht0 0‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) (Yvec ht0 0) n
  have hYval : Yvec ht0 0 n = (2 : ℝ) ^ n * (1 - Real.exp (-(((1 : ℝ) / 4) ^ n * t))) := by
    change Yfun t 0 n = _; unfold Yfun gFun lam cSeq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_zero,
      zero_mul, add_zero, neg_mul]
    rw [one_div, one_div, inv_pow, inv_pow, div_inv_eq_mul, mul_comm, ← mul_assoc]
    have hpow : ((2 : ℝ) ^ n)⁻¹ * (4 : ℝ) ^ n = (2 : ℝ) ^ n := by
      have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      rw [h4]; field_simp
    rw [mul_right_comm, hpow]
  have hexp_le : Real.exp (-(((1 : ℝ) / 4) ^ n * t)) ≤ 1 / 2 := by
    have hu : 1 ≤ ((1 : ℝ) / 4) ^ n * t := by
      rw [one_div, inv_pow, inv_mul_eq_div, one_le_div (by positivity)]; exact h4n_le
    have h1 : Real.exp (-(((1 : ℝ) / 4) ^ n * t)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    exact le_trans h1 h2
  have hYge : (2 : ℝ) ^ n / 2 ≤ Yvec ht0 0 n := by
    rw [hYval]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
  have hsq1 : ((2 : ℝ) ^ n / 2) ^ 2 ≤ ‖Yvec ht0 0‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) ((hYge.trans (le_abs_self _)).trans hcoord_le) 2
  have hsq2 : ((2 : ℝ) ^ n / 2) ^ 2 = (4 : ℝ) ^ n / 4 := by
    rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have h4n1 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by rw [pow_succ]; ring
  nlinarith

lemma integral_pos_of_pos {α : Type} [TopologicalSpace α]
    (μ : @Measure α (borel α)) (hprob : @IsProbabilityMeasure α (borel α) μ)
    (G : α →ᵇ ℝ) (hG : ∀ p, 0 < G p) :
    letI : MeasurableSpace α := borel α
    ∫ p, G p ∂μ > 0 := by
  let _ : MeasurableSpace α := borel α
  have _ : BorelSpace α := ⟨rfl⟩
  have _ : IsProbabilityMeasure μ := hprob
  have hunion : (Set.univ : Set α) = ⋃ n : ℕ, {p : α | ((n : ℝ) + 1)⁻¹ ≤ G p} := by
    ext p; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt (G p)⁻¹
    refine ⟨n, ?_⟩; rw [inv_le_comm₀ (by positivity) (hG p)]; linarith
  have hex : ∃ n : ℕ, 0 < μ {p : α | ((n : ℝ) + 1)⁻¹ ≤ G p} := by
    by_contra h; push Not at h
    have h0 : μ Set.univ = 0 := by
      rw [hunion]; exact measure_iUnion_null fun n => le_antisymm (h n) bot_le
    rw [measure_univ] at h0; exact one_ne_zero h0
  obtain ⟨n, hn⟩ := hex
  let A : Set α := {p : α | ((n : ℝ) + 1)⁻¹ ≤ G p}
  have hA : MeasurableSet A := (isClosed_le continuous_const G.continuous).measurableSet
  have hle : ∫ p, A.indicator (fun _ => ((n : ℝ) + 1)⁻¹) p ∂μ ≤ ∫ p, G p ∂μ := by
    refine integral_mono ((integrable_const _).indicator hA) (G.integrable μ) fun p => ?_
    by_cases hp : p ∈ A
    · rw [Set.indicator_of_mem hp]; exact hp
    · rw [Set.indicator_of_notMem hp]; exact (hG p).le
  rw [integral_indicator_const _ hA, smul_eq_mul] at hle
  have hposA : 0 < (μ A).toReal := ENNReal.toReal_pos hn.ne' (measure_ne_top μ A)
  have hpos_prod : 0 < (μ A).toReal * ((n : ℝ) + 1)⁻¹ := mul_pos hposA (by positivity)
  simpa [Measure.real] using lt_of_lt_of_le hpos_prod hle

end Counterexample

end OMA.P_mo_303932

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303932.main) := by
  intro hmain
  open OMA.P_mo_303932 MeasureTheory Filter BoundedContinuousFunction in
  let _ : MeasurableSpace (S × (ℝ →L[ℝ] S)) := borel (S × (ℝ →L[ℝ] S))
  have _ : BorelSpace (S × (ℝ →L[ℝ] S)) := ⟨rfl⟩
  obtain ⟨μ', hprob', hSLLN'⟩ :=
    hmain S PUnit (Measure.dirac PUnit.unit) Φ (fun _ => 0)
      Φ_zero (fun _ _ _ _ hs ht => Φ_add hs ht _ _)
      Φ_continuous (fun t _ ht => contDiff_Φ_zero ht)
      unique_invariant_pair 0
  let G : (S × (ℝ →L[ℝ] S)) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun p => (1 + ‖p.2‖ ^ 2)⁻¹,
        Continuous.inv₀ (continuous_const.add ((continuous_snd.norm).pow 2))
          (fun p => by positivity)⟩ 1
      (fun p q => by
        change dist ((1 + ‖p.2‖ ^ 2)⁻¹) ((1 + ‖q.2‖ ^ 2)⁻¹) ≤ 1
        rw [Real.dist_eq]
        have hp1 : 0 ≤ (1 + ‖p.2‖ ^ 2)⁻¹ := by positivity
        have hp2 : (1 + ‖p.2‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖p.2‖])
        have hq1 : 0 ≤ (1 + ‖q.2‖ ^ 2)⁻¹ := by positivity
        have hq2 : (1 + ‖q.2‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖q.2‖])
        rw [abs_le]; constructor <;> linarith)
  have hG_pos : ∀ p, 0 < G p := fun p => by change 0 < (1 + ‖p.2‖ ^ 2)⁻¹; positivity
  have hint_pos : 0 < ∫ p, G p ∂μ' := integral_pos_of_pos μ' hprob' G hG_pos
  have hlim_μ := (ae_dirac_iff MeasurableSet.of_discrete).1 (hSLLN' G)
  have hf_eq : ∀ (s : ℝ) (hs : 0 ≤ s),
      G (Φ s 0 0, fderiv ℝ (fun η => Φ s η 0) 0) = (1 + ‖Yvec hs 0‖ ^ 2)⁻¹ := by
    intro s hs
    have hd := (hasDerivAt_Φ_zero hs 0).hasFDerivAt.fderiv
    have hnorm : ‖ContinuousLinearMap.toSpanSingleton ℝ (Yvec hs 0)‖ = ‖Yvec hs 0‖ :=
      le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun r => by
          simp [ContinuousLinearMap.toSpanSingleton_apply, norm_smul, mul_comm])
        (by
          have h := ContinuousLinearMap.le_opNorm (ContinuousLinearMap.toSpanSingleton ℝ (Yvec hs 0)) (1 : ℝ)
          simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, norm_one, mul_one] at h
          exact h)
    change (1 + ‖fderiv ℝ (fun η => Φ s η 0) 0‖ ^ 2)⁻¹ = _
    rw [hd, hnorm]
  have hf_cont : ContinuousOn (fun s => G (Φ s 0 0, fderiv ℝ (fun η => Φ s η 0) 0)) (Set.Ici 0) := by
    have hcontY : Continuous (fun s : Set.Ici (0 : ℝ) => Yvec s.2 0) := by
      rw [Metric.continuous_iff]
      rintro ⟨s₀, hs₀⟩ ε hε
      refine ⟨min 1 (ε / 3), by positivity, ?_⟩
      rintro ⟨s, hs⟩ hdist
      have hds : |s - s₀| < min 1 (ε / 3) := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
      rw [dist_eq_norm]
      have hle : ‖Yvec hs 0 - Yvec hs₀ 0‖ ≤ 2 * |s - s₀| := by
        refine lp_norm_le_of_bound _ (abs_nonneg _) fun n => ?_
        change |Yfun s 0 n - Yfun s₀ 0 n| ≤ |s - s₀| * cSeq n
        unfold Yfun; simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, add_zero]
        rw [← sub_mul, abs_mul, abs_cSeq]
        exact mul_le_mul_of_nonneg_right (gFun_lip_t hs hs₀ (lam_pos 0 n)) (cSeq_nonneg n)
      have hlt : |s - s₀| < ε / 3 := lt_of_lt_of_le hds (min_le_right _ _)
      linarith
    have hcont_fn : Continuous (fun s : Set.Ici (0 : ℝ) => (1 + ‖Yvec s.2 0‖ ^ 2)⁻¹) :=
      Continuous.inv₀ (continuous_const.add ((hcontY.norm).pow 2)) (fun _ => by positivity)
    have hcont_on : ContinuousOn (fun s : ℝ => if hs : 0 ≤ s then (1 + ‖Yvec hs 0‖ ^ 2)⁻¹ else 0)
        (Set.Ici 0) := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert hcont_fn using 1
      ext ⟨s, hs⟩
      dsimp only [Set.domRestrict]
      rw [dif_pos (Set.mem_Ici.1 hs)]
    exact hcont_on.congr fun s hs => by
      dsimp only
      rw [dif_pos (Set.mem_Ici.1 hs)]
      exact hf_eq s (Set.mem_Ici.1 hs)
  have hf_lim0 : Tendsto (fun s => G (Φ s 0 0, fderiv ℝ (fun η => Φ s η 0) 0)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 (16 / ε + 1), fun s hs => ?_⟩
    have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
    have hs0 : 0 ≤ s := by linarith
    have hsε : 16 / ε + 1 ≤ s := le_trans (le_max_right _ _) hs
    rw [hf_eq s hs0, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hY := norm_Yvec_zero_sq_ge hs1 hs0
    have h1 : (1 + ‖Yvec hs0 0‖ ^ 2)⁻¹ ≤ (s / 16)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have h2 : (s / 16)⁻¹ < ε := by
      rw [inv_div, div_lt_iff₀ (by linarith)]
      have := (div_le_iff₀ hε).1 (by linarith : 16 / ε ≤ s - 1)
      linarith
    exact lt_of_le_of_lt h1 h2
  have hlim_zero : Tendsto
      (fun t : ℝ => t⁻¹ * ∫ s in (0 : ℝ)..t, G (Φ s 0 0, fderiv ℝ (fun η => Φ s η 0) 0))
      atTop (nhds 0) :=
    cesaro_tendsto zero_le_one hf_cont (fun s hs => by
      rw [hf_eq s hs, abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖Yvec hs 0‖])) hf_lim0
  have heq0 : ∫ p, G p ∂μ' = 0 := tendsto_nhds_unique hlim_μ hlim_zero
  linarith
