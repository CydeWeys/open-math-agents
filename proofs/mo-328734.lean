import OMAStatements.S_mo_328734

namespace OMA.P_mo_328734

open scoped ContDiff

noncomputable section

private def bump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma bump_half : bump (1 / 2 : ℝ) = 1 :=
  bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)

private lemma bump_zero_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) : bump t = 0 := by
  apply bump.zero_of_le_dist
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  change (1 / 4 : ℝ) ≤ -(t - 1 / 2)
  linarith

private def term (n m : ℕ) (p : ℝ × ℝ) : ℝ :=
  bump (p.2 - (m : ℝ)) * ((Nat.descFactorial m n : ℝ) * p.1 ^ (m - n))

private def P (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ m ∈ Finset.range (Nat.ceil (max p.2 0) + 1), term n m p

private lemma term_eq_zero_of_lt {n m : ℕ} {p : ℝ × ℝ} (hp : p.2 < (m : ℝ)) :
    term n m p = 0 := by
  unfold term
  rw [bump_zero_of_le_quarter (by linarith), zero_mul]

private lemma P_eq_sum_of_lt (n N : ℕ) {p : ℝ × ℝ} (hp : p.2 < (N : ℝ)) :
    P n p = ∑ m ∈ Finset.range N, term n m p := by
  unfold P
  let M : ℕ := Nat.ceil (max p.2 0) + 1
  have hM : p.2 < (M : ℝ) := by
    have h1 : max p.2 0 ≤ (Nat.ceil (max p.2 0) : ℝ) := Nat.le_ceil _
    have h2 : p.2 ≤ max p.2 0 := le_max_left _ _
    dsimp [M]
    push_cast
    linarith
  have hsub1 : Finset.range M ⊆ Finset.range (max M N) :=
    Finset.range_mono (le_max_left _ _)
  have hsub2 : Finset.range N ⊆ Finset.range (max M N) :=
    Finset.range_mono (le_max_right _ _)
  have eq1 : ∑ m ∈ Finset.range M, term n m p = ∑ m ∈ Finset.range (max M N), term n m p := by
    refine Finset.sum_subset hsub1 fun m hm hmnot => ?_
    rw [Finset.mem_range, not_lt] at hmnot
    exact term_eq_zero_of_lt (lt_of_lt_of_le hM (by exact_mod_cast hmnot))
  have eq2 : ∑ m ∈ Finset.range N, term n m p = ∑ m ∈ Finset.range (max M N), term n m p := by
    refine Finset.sum_subset hsub2 fun m hm hmnot => ?_
    rw [Finset.mem_range, not_lt] at hmnot
    exact term_eq_zero_of_lt (lt_of_lt_of_le hp (by exact_mod_cast hmnot))
  exact eq1.trans eq2.symm

private lemma contDiff_sum (n N : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => ∑ m ∈ Finset.range N, term n m p) := by
  refine ContDiff.sum fun m _ => ?_
  have hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => bump (p.2 - (m : ℝ))) :=
    bump.contDiff.comp (contDiff_snd.sub contDiff_const)
  have hpoly : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => (Nat.descFactorial m n : ℝ) * p.1 ^ (m - n)) :=
    contDiff_const.mul (contDiff_fst.pow _)
  exact hb.mul hpoly

private lemma contDiff_P (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (P n) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let N : ℕ := Nat.ceil (max p.2 0) + 2
  have hpN : p.2 < (N : ℝ) := by
    have h1 : max p.2 0 ≤ (Nat.ceil (max p.2 0) : ℝ) := Nat.le_ceil _
    have h2 : p.2 ≤ max p.2 0 := le_max_left _ _
    dsimp [N]
    push_cast
    linarith
  have hopen : IsOpen {q : ℝ × ℝ | q.2 < (N : ℝ)} := isOpen_lt continuous_snd continuous_const
  have hnhds : {q : ℝ × ℝ | q.2 < (N : ℝ)} ∈ nhds p := hopen.mem_nhds hpN
  have hev : P n =ᶠ[nhds p] fun q : ℝ × ℝ => ∑ m ∈ Finset.range N, term n m q :=
    Filter.eventually_of_mem hnhds fun q hq => P_eq_sum_of_lt n N hq
  exact ((contDiff_sum n N).contDiffAt).congr_of_eventuallyEq hev

private def V : ℝ × ℝ → ℝ × ℝ := fun _ => (1, 0)

private lemma contDiff_V : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V :=
  contDiff_const

private lemma hasDerivAt_term_fst (n m : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => term n m (t, y)) (term (n + 1) m (x, y)) x := by
  unfold term
  dsimp
  by_cases hmn : m ≤ n
  · have h1 : Nat.descFactorial m n = 0 ∨ m = n := by
      rcases lt_or_eq_of_le hmn with hlt | rfl
      · exact Or.inl (Nat.descFactorial_eq_zero_iff_lt.mpr hlt)
      · exact Or.inr rfl
    have h2 : Nat.descFactorial m (n + 1) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rcases h1 with hzero | rfl
    · simp [hzero, hasDerivAt_const]
    · simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero]
      exact hasDerivAt_const x _
  · have hgt : n < m := by omega
    have hpow : HasDerivAt (fun t : ℝ => t ^ (m - n)) (((m - n : ℕ) : ℝ) * x ^ (m - n - 1)) x :=
      hasDerivAt_pow (m - n) x
    have hmul1 := hpow.const_mul (Nat.descFactorial m n : ℝ)
    have hmul2 := hmul1.const_mul (bump (y - (m : ℝ)))
    have hval : bump (y - (m : ℝ)) * ((Nat.descFactorial m n : ℝ) *
        (((m - n : ℕ) : ℝ) * x ^ (m - n - 1))) =
        bump (y - (m : ℝ)) * ((Nat.descFactorial m (n + 1) : ℝ) * x ^ (m - (n + 1))) := by
      have hdesc : Nat.descFactorial m (n + 1) = (m - n) * Nat.descFactorial m n :=
        Nat.descFactorial_succ m n
      have hsub : m - (n + 1) = m - n - 1 := by omega
      rw [hdesc, hsub]
      push_cast
      ring
    change HasDerivAt (fun t => bump (y - (m : ℝ)) * ((Nat.descFactorial m n : ℝ) * t ^ (m - n)))
      (bump (y - (m : ℝ)) * ((Nat.descFactorial m (n + 1) : ℝ) * x ^ (m - (n + 1)))) x
    rw [← hval]
    exact hmul2

private lemma lieD_P (n : ℕ) : OMA.S_mo_328734.lieD V (P n) = P (n + 1) := by
  ext ⟨x, y⟩
  unfold OMA.S_mo_328734.lieD V
  let N : ℕ := Nat.ceil (max y 0) + 2
  have hyN : y < (N : ℝ) := by
    have h1 : max y 0 ≤ (Nat.ceil (max y 0) : ℝ) := Nat.le_ceil _
    have h2 : y ≤ max y 0 := le_max_left _ _
    dsimp [N]
    push_cast
    linarith
  have hdiff : DifferentiableAt ℝ (P n) (x, y) :=
    (contDiff_P n).differentiable (by simp) (x, y)
  have hline : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt x hline
  change HasDerivAt (fun t : ℝ => P n (t, y)) (fderiv ℝ (P n) (x, y) (1, 0)) x at hcomp
  have hsum_eq : (fun t : ℝ => P n (t, y)) =
      fun t : ℝ => ∑ m ∈ Finset.range N, term n m (t, y) := by
    funext t
    exact P_eq_sum_of_lt n N (p := (t, y)) hyN
  have hderiv_sum : HasDerivAt (fun t : ℝ => ∑ m ∈ Finset.range N, term n m (t, y))
      (∑ m ∈ Finset.range N, term (n + 1) m (x, y)) x :=
    HasDerivAt.fun_sum fun m _ => hasDerivAt_term_fst n m x y
  rw [← hsum_eq] at hderiv_sum
  have heq := hcomp.unique hderiv_sum
  rw [heq]
  exact (P_eq_sum_of_lt (n + 1) N (p := (x, y)) hyN).symm

private lemma iterate_lieD_s (n : ℕ) :
    (OMA.S_mo_328734.lieD V)^[n] (P 0) = P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, lieD_P]

theorem main_disproof : ¬ type_of% @OMA.S_mo_328734.main := by
  intro hmain
  have hspec := hmain (ℝ × ℝ) V (P 0) contDiff_V (contDiff_P 0)
  have hpt : ∀ p : ℝ × ℝ, ∃ n : ℕ, ((OMA.S_mo_328734.lieD V)^[n] (P 0)) p = 0 := by
    intro p
    let n : ℕ := Nat.ceil (max p.2 0) + 1
    refine ⟨n, ?_⟩
    rw [iterate_lieD_s]
    unfold P
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hzero : Nat.descFactorial m n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hm
    simp [term, hzero]
  obtain ⟨k, hk⟩ := hspec hpt
  have hval := hk (0, (k : ℝ) + 1 / 2)
  rw [iterate_lieD_s] at hval
  have hN : (k : ℝ) + 1 / 2 < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [P_eq_sum_of_lt k (k + 1) hN] at hval
  have hsum : ∑ m ∈ Finset.range (k + 1), term k m (0, (k : ℝ) + 1 / 2) =
      (Nat.factorial k : ℝ) := by
    rw [Finset.sum_eq_single k]
    · simp only [term, add_sub_cancel_left, Nat.sub_self, pow_zero, mul_one,
        Nat.descFactorial_self]
      rw [bump_half, one_mul]
    · intro m hm hmne
      rw [Finset.mem_range] at hm
      have hmlt : m < k := by omega
      have hzero : Nat.descFactorial m k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hmlt
      simp [term, hzero]
    · intro hknot
      exfalso
      exact hknot (Finset.mem_range.mpr (Nat.lt_succ_self k))
  rw [hsum] at hval
  have hpos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  linarith

end

end OMA.P_mo_328734

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328734.main) :=
  OMA.P_mo_328734.main_disproof
