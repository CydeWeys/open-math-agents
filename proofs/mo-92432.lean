import OMAStatements.S_mo_92432

open Polynomial

private lemma contDiff_poly_eval (P : ℂ[X]) : ContDiff ℂ ⊤ (fun z : ℂ => P.eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

private lemma iteratedDeriv_poly_eval (P : ℂ[X]) :
    ∀ m w, iteratedDeriv m (fun u : ℂ => P.eval u) w = (Polynomial.derivative^[m] P).eval w := by
  intro m
  induction m generalizing P with
  | zero => intro w; rfl
  | succ m ih =>
    intro w
    rw [iteratedDeriv_succ']
    have hfun : deriv (fun v : ℂ => P.eval v) = fun u => (Polynomial.derivative P).eval u := by
      ext u; exact (Polynomial.hasDerivAt P u).deriv
    rw [hfun, ih (Polynomial.derivative P), Function.iterate_succ_apply]

private lemma coeff_iterate_derivative_zero (P : ℂ[X]) :
    ∀ m, (Polynomial.derivative^[m] P).coeff 0 = (m.factorial : ℂ) * P.coeff m := by
  intro m
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (Polynomial.derivative P), Polynomial.coeff_derivative]
    simp [Nat.factorial_succ]
    ring

private lemma iteratedDeriv_inv_pow (c r : ℂ) (hc : c ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, ∃ a : ℂ, a ≠ 0 ∧
      ∀ w : ℂ, w ≠ r → iteratedDeriv k (fun u : ℂ => 1 / (c * (u - r) ^ m)) w = a / (w - r) ^ (m + k) := by
  intro k
  induction k with
  | zero =>
    refine ⟨c⁻¹, inv_ne_zero hc, fun w _ => ?_⟩
    simp [div_eq_mul_inv, mul_comm]
  | succ k ih =>
    obtain ⟨a, ha, hih⟩ := ih
    refine ⟨-(a * ((m + k : ℕ) : ℂ)), ?_, fun w hw => ?_⟩
    · refine neg_ne_zero.mpr (mul_ne_zero ha ?_)
      exact_mod_cast (by omega : m + k ≠ 0)
    · rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k (fun u : ℂ => 1 / (c * (u - r) ^ m)) =ᶠ[nhds w]
          fun u => a / (u - r) ^ (m + k) := by
        filter_upwards [isOpen_ne.mem_nhds hw] with u hu
        exact hih u hu
      rw [hev.deriv_eq]
      have hd1 := ((hasDerivAt_id w).sub_const r).pow (m + k)
      have hd := (hasDerivAt_const w a).div hd1 (pow_ne_zero (m + k) (sub_ne_zero.mpr hw))
      have hderiv_eq : deriv (fun u : ℂ => a / (u - r) ^ (m + k)) w =
          (0 * (w - r) ^ (m + k) - a * (((m + k : ℕ) : ℂ) * (w - r) ^ (m + k - 1) * 1)) /
            ((w - r) ^ (m + k)) ^ 2 := hd.deriv
      rw [hderiv_eq]
      have hne : w - r ≠ 0 := sub_ne_zero.mpr hw
      have hmk : m + k = (m + k - 1) + 1 := by omega
      have hp : (w - r) ^ (m + k) = (w - r) ^ (m + k - 1) * (w - r) := by
        nth_rw 1 [hmk]; rw [pow_succ]
      rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero (m + k) hne))
          (pow_ne_zero (m + (k + 1)) hne)]
      rw [show m + (k + 1) = (m + k) + 1 by omega, pow_succ]
      linear_combination (a * ((m + k : ℕ) : ℂ) * (w - r) ^ (m + k)) * hp

private lemma iteratedDeriv_pow_mul_zero {M j : ℕ} (hj : j < M) {φ : ℂ → ℂ}
    (hφ : ContDiffAt ℂ (j : WithTop ℕ∞) φ 0) :
    iteratedDeriv j (fun u : ℂ => u ^ M * φ u) 0 = 0 := by
  have hpow : ContDiffAt ℂ (j : WithTop ℕ∞) (fun u : ℂ => u ^ M) 0 :=
    (contDiff_id.pow M).contDiffAt.of_le le_top
  change iteratedDeriv j ((fun u : ℂ => u ^ M) * φ) 0 = 0
  rw [iteratedDeriv_mul hpow hφ]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi_lt : i < M := by
    rw [Finset.mem_range] at hi
    omega
  have hp : iteratedDeriv i (fun u : ℂ => u ^ M) 0 = 0 := by
    have heq : (fun u : ℂ => u ^ M) = fun u => (X ^ M : ℂ[X]).eval u := by
      ext u; simp
    rw [heq, iteratedDeriv_poly_eval, ← Polynomial.coeff_zero_eq_eval_zero,
        coeff_iterate_derivative_zero, Polynomial.coeff_X_pow]
    simp [Nat.ne_of_lt hi_lt]
  simp [hp]

private lemma polynomial_derivative_prod_finset {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℂ[X]) :
    Polynomial.derivative (∏ r ∈ S, f r) =
      ∑ r ∈ S, (∏ r' ∈ S.erase r, f r') * Polynomial.derivative (f r) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Polynomial.derivative_mul, ih, Finset.sum_insert has]
    rw [Finset.erase_insert has, Finset.mul_sum]
    have hsum : ∑ r ∈ s, (∏ r' ∈ (insert a s).erase r, f r') * Polynomial.derivative (f r) =
        ∑ r ∈ s, f a * ((∏ r' ∈ s.erase r, f r') * Polynomial.derivative (f r)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have har : a ≠ r := fun h => has (h ▸ hr)
      rw [Finset.erase_insert_of_ne har, Finset.prod_insert (by simp [has])]
      ring
    rw [hsum]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_92432.main := by
  classical
  intro p k hk hne
  by_contra hcon
  push_neg at hcon
  obtain ⟨z0, hz0⟩ := hne
  let p0 : ℂ[X] := p.comp (X + C z0)
  have hz0_shift : ∀ w : ℂ, w ∈ OMA.S_mo_92432.zeroSet p0 k ↔
      (w + z0) ∈ OMA.S_mo_92432.zeroSet p k := by
    intro w
    simp only [OMA.S_mo_92432.zeroSet, Set.mem_setOf_eq, p0, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have heq : (fun u => 1 / p.eval (u + z0)) = fun u => (fun v => 1 / p.eval v) (u + z0) := rfl
    rw [heq, congrFun (iteratedDeriv_comp_add_const k (fun v => 1 / p.eval v) z0) w]
  have h0_mem : (0 : ℂ) ∈ OMA.S_mo_92432.zeroSet p0 k := by
    rw [hz0_shift, zero_add]; exact hz0
  have h0_uniq : ∀ w ∈ OMA.S_mo_92432.zeroSet p0 k, w = 0 := by
    intro w hw
    have h1 := hcon (w + z0) ((hz0_shift w).mp hw) z0 hz0
    simpa using h1
  have hp0_eval0 : p0.eval 0 ≠ 0 := h0_mem.1
  have hp0_ne0 : p0 ≠ 0 := fun h => hp0_eval0 (by simp [h])
  have hsplits : p0.Splits := IsAlgClosed.splits p0
  let S : Finset ℂ := p0.roots.toFinset
  let m : ℂ → ℕ := fun r => p0.rootMultiplicity r
  have hm_pos : ∀ r ∈ S, 1 ≤ m r := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0_ne0] at hr
    exact (Polynomial.rootMultiplicity_pos hp0_ne0).mpr hr
  have hS_not0 : (0 : ℂ) ∉ S := by
    intro h
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0_ne0, Polynomial.IsRoot] at h
    exact hp0_eval0 h
  have hp0_prod : p0 = C p0.leadingCoeff * ∏ r ∈ S, (X - C r) ^ (m r) := by
    have h1 := hsplits.eq_prod_roots
    nth_rw 1 [h1]
    congr 1
    have h2 : (Multiset.map (fun x => X - C x) p0.roots).prod =
        ∏ r ∈ S, (X - C r) ^ (p0.roots.count r) := by
      have hcard : ∀ (M : Multiset ℂ), (Multiset.map (fun x => X - C x) M).prod =
          ∏ r ∈ M.toFinset, (X - C r) ^ (M.count r) := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp
        | @cons a t ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, ih]
          by_cases ha : a ∈ t
          · have hfin : (a ::ₘ t).toFinset = t.toFinset := by
              ext x; simp [Multiset.mem_toFinset, ha]
            rw [hfin, ← Finset.mul_prod_erase t.toFinset _ (Multiset.mem_toFinset.mpr ha)]
            have hrest : ∏ r ∈ t.toFinset.erase a, (X - C r) ^ ((a ::ₘ t).count r) =
                ∏ r ∈ t.toFinset.erase a, (X - C r) ^ (t.count r) := by
              refine Finset.prod_congr rfl fun r hr => ?_
              have har : r ≠ a := (Finset.mem_erase.mp hr).1
              rw [Multiset.count_cons_of_ne har]
            rw [← Finset.mul_prod_erase t.toFinset _ (Multiset.mem_toFinset.mpr ha),
                Multiset.count_cons_self, pow_succ', hrest]
            ring
          · have hfin : (a ::ₘ t).toFinset = insert a t.toFinset := by
              ext x; simp [Multiset.mem_toFinset]
            have ha_fin : a ∉ t.toFinset := by simpa [Multiset.mem_toFinset] using ha
            rw [hfin, Finset.prod_insert ha_fin, Multiset.count_cons_self,
                Multiset.count_eq_zero_of_notMem ha, zero_add, pow_one]
            congr 1
            refine Finset.prod_congr rfl fun r hr => ?_
            have har : r ≠ a := fun h => ha_fin (h ▸ hr)
            rw [Multiset.count_cons_of_ne har]
      exact hcard p0.roots
    rw [h2]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Polynomial.count_roots]
  have hsum_m : ∑ r ∈ S, m r = p0.natDegree := by
    have hdeg := congrArg Polynomial.natDegree hp0_prod
    rw [Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hp0_ne0),
        Polynomial.natDegree_prod] at hdeg
    · simp_rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
      exact hdeg.symm
    · intro r _
      exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r)
  have hd_ge2 : 2 ≤ S.card := by
    by_contra hlt
    have hd_le1 : S.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd_le1 with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      rw [h0, Finset.prod_empty, mul_one] at hp0_prod
      have h1_mem : (1 : ℂ) ∈ OMA.S_mo_92432.zeroSet p0 k := by
        refine ⟨?_, ?_⟩
        · rw [hp0_prod, Polynomial.eval_C]
          exact Polynomial.leadingCoeff_ne_zero.mpr hp0_ne0
        · have hfun : (fun w : ℂ => 1 / p0.eval w) = fun _ => 1 / p0.leadingCoeff := by
            ext w; conv_lhs => rw [hp0_prod]; rw [Polynomial.eval_C]
          rw [hfun]
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rw [iteratedDeriv_succ']
          simp [deriv_const]
      exact one_ne_zero (h0_uniq 1 h1_mem)
    · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp h1
      have hrS : r ∈ S := by rw [hr_eq]; simp
      have hm_ge1 : 1 ≤ m r := hm_pos r hrS
      have hr_ne0 : r ≠ 0 := fun h => hS_not0 (h ▸ hrS)
      rw [hr_eq, Finset.prod_singleton] at hp0_prod
      obtain ⟨a, ha, hval⟩ := iteratedDeriv_inv_pow p0.leadingCoeff r
        (Polynomial.leadingCoeff_ne_zero.mpr hp0_ne0) hm_ge1 k
      have heq : (fun u : ℂ => 1 / p0.eval u) =
          fun u => 1 / (p0.leadingCoeff * (u - r) ^ m r) := by
        ext u; nth_rw 1 [hp0_prod]; simp
      have h0_val := h0_mem.2
      rw [heq, hval 0 hr_ne0.symm] at h0_val
      exact div_ne_zero ha (pow_ne_zero _ (sub_ne_zero.mpr hr_ne0.symm)) h0_val
  let d := S.card
  let N := p0.natDegree
  have hN_ge : d ≤ N := by
    dsimp only [N]
    rw [← hsum_m]
    calc
      d = ∑ _ ∈ S, 1 := by simp [d]
      _ ≤ ∑ r ∈ S, m r := Finset.sum_le_sum fun r hr => hm_pos r hr
  let Q : ℂ[X] := ∏ r ∈ S, (X - C r)
  let H : ℕ → ℂ[X] := fun j => ∏ r ∈ S, (X - C r) ^ (m r + j)
  let P : ℕ → ℂ[X] := fun j =>
    ∑ r ∈ S, C ((m r + j : ℕ) : ℂ) * ∏ r' ∈ S.erase r, (X - C r')
  let g : ℕ → ℂ[X] := Nat.rec (C p0.leadingCoeff⁻¹) (fun j gj => derivative gj * Q - gj * P j)
  have hH_succ : ∀ j, H (j + 1) = H j * Q := by
    intro j
    simp only [H, Q, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [show m r + (j + 1) = (m r + j) + 1 by omega, pow_succ]
  have hderiv_H : ∀ j, derivative (H j) * Q = H j * P j := by
    intro j
    dsimp only [H]
    rw [polynomial_derivative_prod_finset]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one]
    have hQ : Q = (X - C r) * ∏ r' ∈ S.erase r, (X - C r') :=
      (Finset.mul_prod_erase S (fun x => X - C x) hr).symm
    have hH : (∏ r' ∈ S, (X - C r') ^ (m r' + j)) =
        (X - C r) ^ (m r + j) * ∏ r' ∈ S.erase r, (X - C r') ^ (m r' + j) :=
      (Finset.mul_prod_erase S (fun x => (X - C x) ^ (m x + j)) hr).symm
    have hpow : (X - C r) ^ (m r + j - 1) * (X - C r) = (X - C r) ^ (m r + j) := by
      have hm1 : 1 ≤ m r + j := by have := hm_pos r hr; omega
      rw [← pow_succ, show m r + j - 1 + 1 = m r + j by omega]
    conv_lhs => rw [hQ]
    rw [hH]
    calc
      (∏ r' ∈ S.erase r, (X - C r') ^ (m r' + j)) * (↑(m r + j) * (X - C r) ^ (m r + j - 1)) *
          ((X - C r) * ∏ r' ∈ S.erase r, (X - C r'))
        = ((X - C r) ^ (m r + j - 1) * (X - C r)) *
            (∏ r' ∈ S.erase r, (X - C r') ^ (m r' + j)) *
            (↑(m r + j) * ∏ r' ∈ S.erase r, (X - C r')) := by ring
      _ = (X - C r) ^ (m r + j) * (∏ r' ∈ S.erase r, (X - C r') ^ (m r' + j)) *
            (C ((m r + j : ℕ) : ℂ) * ∏ r' ∈ S.erase r, (X - C r')) := by
          rw [hpow]; simp [Polynomial.C_eq_natCast]
  have hp0_H0 : ∀ w, p0.eval w = p0.leadingCoeff * (H 0).eval w := by
    intro w
    nth_rw 1 [hp0_prod]
    simp [H]
  have hH_eval_ne : ∀ j w, p0.eval w ≠ 0 → (H j).eval w ≠ 0 := by
    intro j w hw
    have hwS : ∀ r ∈ S, w ≠ r := by
      intro r hr heq
      subst heq
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0_ne0, Polynomial.IsRoot] at hr
      exact hw hr
    simp only [H, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Finset.prod_ne_zero_iff]
    intro r hr
    exact pow_ne_zero _ (sub_ne_zero.mpr (hwS r hr))
  have hQ_eval_ne : ∀ w, p0.eval w ≠ 0 → Q.eval w ≠ 0 := by
    intro w hw
    have hwS : ∀ r ∈ S, w ≠ r := by
      intro r hr heq
      subst heq
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0_ne0, Polynomial.IsRoot] at hr
      exact hw hr
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_ne_zero_iff]
    intro r hr
    exact sub_ne_zero.mpr (hwS r hr)
  have hg_deriv : ∀ j w, p0.eval w ≠ 0 →
      iteratedDeriv j (fun u : ℂ => 1 / p0.eval u) w = (g j).eval w / (H j).eval w := by
    intro j
    induction j with
    | zero =>
      intro w _
      simp [g, hp0_H0, div_eq_mul_inv, mul_comm]
    | succ j ih =>
      intro w hw
      rw [iteratedDeriv_succ]
      have hopen : IsOpen {u : ℂ | p0.eval u ≠ 0} :=
        isOpen_ne.preimage (contDiff_poly_eval p0).continuous
      have hev : iteratedDeriv j (fun u : ℂ => 1 / p0.eval u) =ᶠ[nhds w]
          fun u => (g j).eval u / (H j).eval u := by
        filter_upwards [hopen.mem_nhds hw] with u hu
        exact ih u hu
      rw [hev.deriv_eq]
      have hHd : HasDerivAt (fun u : ℂ => (H j).eval u) ((derivative (H j)).eval w) w :=
        Polynomial.hasDerivAt (H j) w
      have hgd : HasDerivAt (fun u : ℂ => (g j).eval u) ((derivative (g j)).eval w) w :=
        Polynomial.hasDerivAt (g j) w
      have hdiv := hgd.div hHd (hH_eval_ne j w hw)
      have hdiv_deriv : deriv (fun u => (g j).eval u / (H j).eval u) w =
          ((derivative (g j)).eval w * (H j).eval w - (g j).eval w * (derivative (H j)).eval w) /
            ((H j).eval w) ^ 2 := hdiv.deriv
      rw [hdiv_deriv]
      have hid := congrArg (Polynomial.eval w) (hderiv_H j)
      simp only [Polynomial.eval_mul] at hid
      have hHsucc_w := congrArg (Polynomial.eval w) (hH_succ j)
      simp only [Polynomial.eval_mul] at hHsucc_w
      change (((derivative (g j)).eval w * (H j).eval w - (g j).eval w * (derivative (H j)).eval w) /
          ((H j).eval w) ^ 2) =
        ((derivative (g j) * Q - g j * P j).eval w) / (H (j + 1)).eval w
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, hHsucc_w]
      have hHne := hH_eval_ne j w hw
      have hQne := hQ_eval_ne w hw
      rw [div_eq_div_iff (pow_ne_zero 2 hHne) (mul_ne_zero hHne hQne)]
      linear_combination -((g j).eval w * (H j).eval w) * hid
  have hQ_monic : Q.Monic := Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul hb)
    Polynomial.monic_one fun _ _ => Polynomial.monic_X_sub_C _
  have hQ_deg : Q.natDegree = d := by
    rw [Polynomial.natDegree_prod _ _ fun r _ => Polynomial.X_sub_C_ne_zero r]
    simp [d]
  have hP_deg_coeff : ∀ j, (P j).natDegree ≤ d - 1 ∧ (P j).coeff (d - 1) = ((N + d * j : ℕ) : ℂ) := by
    intro j
    have hterm_deg : ∀ r ∈ S, (C ((m r + j : ℕ) : ℂ) * ∏ r' ∈ S.erase r, (X - C r')).natDegree ≤ d - 1 := by
      intro r hr
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_prod _ _ fun r' _ => Polynomial.X_sub_C_ne_zero r']
      simp [Finset.card_erase_of_mem hr, d]
    refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ hterm_deg, ?_⟩
    rw [Polynomial.finsetSum_coeff]
    have hcoeff : ∀ r ∈ S,
        (C ((m r + j : ℕ) : ℂ) * ∏ r' ∈ S.erase r, (X - C r')).coeff (d - 1) = ((m r + j : ℕ) : ℂ) := by
      intro r hr
      rw [Polynomial.coeff_C_mul]
      let Pr := ∏ r' ∈ S.erase r, (X - C r')
      have hPr_monic : Pr.Monic := Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul hb)
        Polynomial.monic_one fun _ _ => Polynomial.monic_X_sub_C _
      have hPr_deg : Pr.natDegree = d - 1 := by
        rw [Polynomial.natDegree_prod _ _ fun r' _ => Polynomial.X_sub_C_ne_zero r']
        simp [Finset.card_erase_of_mem hr, d]
      have hc1 : Pr.coeff (d - 1) = 1 := by rw [← hPr_deg]; exact hPr_monic.leadingCoeff
      rw [hc1, mul_one]
    rw [Finset.sum_congr rfl hcoeff]
    push_cast
    rw [Finset.sum_add_distrib, ← Nat.cast_sum, hsum_m, Finset.sum_const, nsmul_eq_mul]
  have hg_deg : ∀ j, (g j).natDegree ≤ (d - 1) * j ∧ (g j).coeff ((d - 1) * j) ≠ 0 := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simp [g], ?_⟩
      simp [g, Polynomial.leadingCoeff_ne_zero.mpr hp0_ne0]
    | succ j ih =>
      obtain ⟨hdeg_j, hcoeff_j⟩ := ih
      have hPQ_le : (derivative (g j) * Q).natDegree ≤ (d - 1) * (j + 1) := by
        rcases eq_or_ne j 0 with rfl | hj0
        · simp [g]
        · refine Polynomial.natDegree_mul_le.trans ?_
          rw [Polynomial.natDegree_derivative, hQ_deg]
          have hpos : 1 ≤ (d - 1) * j := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hj0)
          have hmul_eq : (d - 1) * (j + 1) = (d - 1) * j - 1 + d := by
            zify [hpos, show 1 ≤ d by omega]; ring
          omega
      have hGP_le : (g j * P j).natDegree ≤ (d - 1) * (j + 1) := by
        refine Polynomial.natDegree_mul_le.trans ?_
        have hPle := (hP_deg_coeff j).1
        have hmul_eq : (d - 1) * (j + 1) = (d - 1) * j + (d - 1) := by ring
        omega
      have hdeg_succ : (g (j + 1)).natDegree ≤ (d - 1) * (j + 1) := by
        change (derivative (g j) * Q - g j * P j).natDegree ≤ (d - 1) * (j + 1)
        exact Polynomial.natDegree_sub_le_iff_left hGP_le |>.mpr hPQ_le
      have hcoeff_PQ : (derivative (g j) * Q).coeff ((d - 1) * (j + 1)) =
          (((d - 1) * j : ℕ) : ℂ) * (g j).coeff ((d - 1) * j) := by
        rcases eq_or_ne j 0 with rfl | hj0
        · simp [g]
        · have hdeg_eq : (g j).natDegree = (d - 1) * j :=
            le_antisymm hdeg_j (Polynomial.le_natDegree_of_ne_zero hcoeff_j)
          have hdeg_deriv_eq : (derivative (g j)).natDegree = (d - 1) * j - 1 := by
            rw [Polynomial.natDegree_derivative, hdeg_eq]
          have hpos : 1 ≤ (d - 1) * j := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hj0)
          have hd_coeff_ne0 : (derivative (g j)).coeff ((d - 1) * j - 1) ≠ 0 := by
            rw [Polynomial.coeff_derivative]
            rw [show (d - 1) * j - 1 + 1 = (d - 1) * j by omega]
            exact mul_ne_zero hcoeff_j (Nat.cast_add_one_ne_zero ((d - 1) * j - 1))
          have hdg_ne0 : derivative (g j) ≠ 0 := fun h0 => hd_coeff_ne0 (by simp [h0])
          have hQ_ne0 : Q ≠ 0 := hQ_monic.ne_zero
          have hsum_deg : (derivative (g j) * Q).natDegree = (d - 1) * (j + 1) := by
            rw [Polynomial.natDegree_mul hdg_ne0 hQ_ne0, hdeg_deriv_eq, hQ_deg]
            zify [hpos, show 1 ≤ d by omega]; ring
          rw [← hsum_deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul,
              hQ_monic.leadingCoeff, mul_one, Polynomial.leadingCoeff, hdeg_deriv_eq,
              Polynomial.coeff_derivative, show (d - 1) * j - 1 + 1 = (d - 1) * j by omega]
          push_cast [Nat.cast_sub hpos]; ring
      have hcoeff_GP : (g j * P j).coeff ((d - 1) * (j + 1)) =
          (g j).coeff ((d - 1) * j) * ((N + d * j : ℕ) : ℂ) := by
        have hdeg_gj : (g j).natDegree = (d - 1) * j :=
          le_antisymm hdeg_j (Polynomial.le_natDegree_of_ne_zero hcoeff_j)
        have hP_ne0 : ((N + d * j : ℕ) : ℂ) ≠ 0 := by
          exact_mod_cast (by omega : N + d * j ≠ 0)
        have hdeg_P : (P j).natDegree = d - 1 :=
          le_antisymm (hP_deg_coeff j).1
            (Polynomial.le_natDegree_of_ne_zero (by rw [(hP_deg_coeff j).2]; exact hP_ne0))
        have hgj_ne0 : g j ≠ 0 := fun h0 => hcoeff_j (by simp [h0])
        have hPj_ne0 : P j ≠ 0 := fun h0 => hP_ne0 (by rw [← (hP_deg_coeff j).2, h0]; simp)
        have hsum_deg : (g j * P j).natDegree = (d - 1) * (j + 1) := by
          rw [Polynomial.natDegree_mul hgj_ne0 hPj_ne0, hdeg_gj, hdeg_P]; ring
        rw [← hsum_deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul,
            Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdeg_gj, hdeg_P, (hP_deg_coeff j).2]
      refine ⟨hdeg_succ, ?_⟩
      change (derivative (g j) * Q - g j * P j).coeff ((d - 1) * (j + 1)) ≠ 0
      rw [Polynomial.coeff_sub, hcoeff_PQ, hcoeff_GP]
      have hfact : (((d - 1) * j : ℕ) : ℂ) * (g j).coeff ((d - 1) * j) -
          (g j).coeff ((d - 1) * j) * ((N + d * j : ℕ) : ℂ) =
          -((N + j : ℕ) : ℂ) * (g j).coeff ((d - 1) * j) := by
        have hzd : (1 : ℕ) ≤ d := by omega
        push_cast [Nat.cast_sub hzd]
        ring
      rw [hfact]
      refine mul_ne_zero (neg_ne_zero.mpr ?_) hcoeff_j
      exact_mod_cast (by omega : N + j ≠ 0)
  have hg_eval_S : ∀ j, ∀ r ∈ S, (g j).eval r ≠ 0 := by
    intro j
    induction j with
    | zero =>
      intro r _
      simp [g, Polynomial.leadingCoeff_ne_zero.mpr hp0_ne0]
    | succ j ih =>
      intro r hr
      change (derivative (g j) * Q - g j * P j).eval r ≠ 0
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul]
      have hQ_r : Q.eval r = 0 := by
        simp only [Q, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hr (by simp)
      have hP_r : (P j).eval r ≠ 0 := by
        simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
        rw [← Finset.add_sum_erase S _ hr]
        have hzero : ∑ x ∈ S.erase r,
            ((m x + j : ℕ) : ℂ) * ∏ r' ∈ S.erase x, (r - r') = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxr : r ∈ S.erase x := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1.symm, hr⟩
          have hprod0 : ∏ r' ∈ S.erase x, (r - r') = 0 := Finset.prod_eq_zero hxr (sub_self r)
          rw [hprod0, mul_zero]
        rw [hzero, add_zero]
        refine mul_ne_zero ?_ ?_
        · exact_mod_cast (by have := hm_pos r hr; omega : m r + j ≠ 0)
        · rw [Finset.prod_ne_zero_iff]
          intro r' hr'
          exact sub_ne_zero.mpr (Finset.mem_erase.mp hr').1.symm
      rw [hQ_r, mul_zero, zero_sub, neg_ne_zero]
      exact mul_ne_zero (ih r hr) hP_r
  have hgk_roots : ∀ w, (g k).IsRoot w → w = 0 := by
    intro w hw
    have hw_not_S : w ∉ S := fun h => hg_eval_S k w h hw
    have hp0_w : p0.eval w ≠ 0 := by
      intro hpw
      apply hw_not_S
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0_ne0]
      exact hpw
    have hw_mem : w ∈ OMA.S_mo_92432.zeroSet p0 k := by
      refine ⟨hp0_w, ?_⟩
      rw [hg_deriv k w hp0_w, hw, zero_div]
    exact h0_uniq w hw_mem
  have hgk_ne0 : g k ≠ 0 := fun h => (hg_deg k).2 (by simp [h])
  have hgk_deg_eq : (g k).natDegree = (d - 1) * k :=
    le_antisymm (hg_deg k).1 (Polynomial.le_natDegree_of_ne_zero (hg_deg k).2)
  have hgk_form : g k = C (g k).leadingCoeff * X ^ ((d - 1) * k) := by
    have hsplits_gk : (g k).Splits := IsAlgClosed.splits (g k)
    have h1 := hsplits_gk.eq_prod_roots
    have hroots_zero : ∀ r ∈ (g k).roots, r = 0 := by
      intro r hr
      exact hgk_roots r ((Polynomial.mem_roots hgk_ne0).mp hr)
    have hcard : (g k).roots.card = (d - 1) * k := by
      rw [← hsplits_gk.natDegree_eq_card_roots, hgk_deg_eq]
    have hmult : (g k).roots = Multiset.replicate ((d - 1) * k) (0 : ℂ) := by
      rw [Multiset.eq_replicate]
      exact ⟨hcard, hroots_zero⟩
    rw [h1, hmult]
    simp
  have hderiv_vanish : ∀ m_idx : ℕ, k ≤ m_idx → m_idx < d * k →
      iteratedDeriv m_idx (fun u : ℂ => 1 / p0.eval u) 0 = 0 := by
    intro m_idx hm_ge hm_lt
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm_ge
    have hj_lt : j < (d - 1) * k := by
      have : (d - 1) * k + k = d * k := by
        have h1 : 1 ≤ d := by omega
        calc (d - 1) * k + k = (d - 1 + 1) * k := by ring
          _ = d * k := by rw [Nat.sub_add_cancel h1]
      omega
    have hiter_add : ∀ a b : ℕ, ∀ f : ℂ → ℂ, ∀ x : ℂ,
        iteratedDeriv (a + b) f x = iteratedDeriv a (iteratedDeriv b f) x := by
      intro a b f x
      induction a generalizing x with
      | zero => simp
      | succ a iha =>
        rw [Nat.succ_add, iteratedDeriv_succ, iteratedDeriv_succ]
        have hfun : iteratedDeriv (a + b) f = iteratedDeriv a (iteratedDeriv b f) := funext iha
        rw [hfun]
    rw [add_comm, hiter_add]
    have hopen : IsOpen {u : ℂ | p0.eval u ≠ 0} :=
      isOpen_ne.preimage (contDiff_poly_eval p0).continuous
    let φ : ℂ → ℂ := fun u => (g k).leadingCoeff / (H k).eval u
    have hev : iteratedDeriv k (fun u : ℂ => 1 / p0.eval u) =ᶠ[nhds 0]
        fun u => u ^ ((d - 1) * k) * φ u := by
      filter_upwards [hopen.mem_nhds hp0_eval0] with u hu
      rw [hg_deriv k u hu, hgk_form]
      simp only [φ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [hev.iteratedDeriv_eq]
    refine iteratedDeriv_pow_mul_zero hj_lt ?_
    exact contDiff_const.contDiffAt.div (contDiff_poly_eval (H k)).contDiffAt
      (hH_eval_ne k 0 hp0_eval0) |>.of_le le_top
  let q : ℂ[X] := ∑ m_idx ∈ Finset.range k,
    C (iteratedDeriv m_idx (fun u : ℂ => 1 / p0.eval u) 0 / (m_idx.factorial : ℂ)) * X ^ m_idx
  have hq_deg : q.natDegree ≤ k - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hq_ne0 : q ≠ 0 := by
    intro hq0
    have hc0 := congrArg (fun f : ℂ[X] => f.coeff 0) hq0
    rw [Polynomial.finsetSum_coeff] at hc0
    have hsum0 : (∑ m_idx ∈ Finset.range k,
        (C (iteratedDeriv m_idx (fun u : ℂ => 1 / p0.eval u) 0 / (m_idx.factorial : ℂ)) * X ^ m_idx).coeff 0) =
        iteratedDeriv 0 (fun u : ℂ => 1 / p0.eval u) 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb0; simp [Polynomial.coeff_C_mul_X_pow, hb0.symm]
      · intro h0k; exact False.elim (h0k (Finset.mem_range.mpr (by omega)))
    rw [hsum0, Polynomial.coeff_zero, iteratedDeriv_zero] at hc0
    exact (div_ne_zero one_ne_zero hp0_eval0) hc0
  have hdiff_vanish : ∀ m_idx : ℕ, m_idx < d * k →
      iteratedDeriv m_idx (fun u : ℂ => 1 / p0.eval u - q.eval u) 0 = 0 := by
    intro m_idx hm_lt
    have hinv_cd : ContDiffAt ℂ (m_idx : WithTop ℕ∞) (fun u : ℂ => 1 / p0.eval u) 0 :=
      (contDiff_const.contDiffAt.div (contDiff_poly_eval p0).contDiffAt hp0_eval0).of_le le_top
    have hq_cd : ContDiffAt ℂ (m_idx : WithTop ℕ∞) (fun u : ℂ => q.eval u) 0 :=
      (contDiff_poly_eval q).contDiffAt.of_le le_top
    change iteratedDeriv m_idx ((fun u : ℂ => 1 / p0.eval u) - (fun u : ℂ => q.eval u)) 0 = 0
    rw [iteratedDeriv_sub hinv_cd hq_cd]
    have hq_val : iteratedDeriv m_idx (fun u : ℂ => q.eval u) 0 = (m_idx.factorial : ℂ) * q.coeff m_idx := by
      rw [iteratedDeriv_poly_eval, ← Polynomial.coeff_zero_eq_eval_zero]
      exact coeff_iterate_derivative_zero q m_idx
    rw [hq_val]
    by_cases hmk : m_idx < k
    · have hqc : q.coeff m_idx =
          iteratedDeriv m_idx (fun u : ℂ => 1 / p0.eval u) 0 / (m_idx.factorial : ℂ) := by
        simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single m_idx]
        · simp
        · intro b _ hbm; simp [hbm.symm]
        · intro h; exact False.elim (h (Finset.mem_range.mpr hmk))
      rw [hqc, mul_div_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero m_idx), sub_self]
    · have hm_ge : k ≤ m_idx := by omega
      have hqc : q.coeff m_idx = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_deg (by omega))
      rw [hderiv_vanish m_idx hm_ge hm_lt, hqc, mul_zero, sub_zero]
  have hdvd_Xpow : X ^ (d * k) ∣ (1 - p0 * q) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro m_idx hm_lt
    have hopen : IsOpen {u : ℂ | p0.eval u ≠ 0} :=
      isOpen_ne.preimage (contDiff_poly_eval p0).continuous
    have hev : (fun u : ℂ => (1 - p0 * q).eval u) =ᶠ[nhds 0]
        fun u => p0.eval u * (1 / p0.eval u - q.eval u) := by
      filter_upwards [hopen.mem_nhds hp0_eval0] with u hu
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul]
      field_simp [hu]
    have hm_deriv : iteratedDeriv m_idx (fun u : ℂ => (1 - p0 * q).eval u) 0 = 0 := by
      rw [hev.iteratedDeriv_eq]
      have hp0_cd : ContDiffAt ℂ (m_idx : WithTop ℕ∞) (fun u : ℂ => p0.eval u) 0 :=
        (contDiff_poly_eval p0).contDiffAt.of_le le_top
      have hdiff_cd : ContDiffAt ℂ (m_idx : WithTop ℕ∞)
          (fun u : ℂ => 1 / p0.eval u - q.eval u) 0 :=
        (contDiff_const.contDiffAt.div hp0_cd hp0_eval0).sub
          ((contDiff_poly_eval q).contDiffAt.of_le le_top)
      change iteratedDeriv m_idx ((fun u => p0.eval u) * (fun u => 1 / p0.eval u - q.eval u)) 0 = 0
      rw [iteratedDeriv_mul hp0_cd hdiff_cd]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_lt : i < d * k := by rw [Finset.mem_range] at hi; omega
      have hmi_lt : m_idx - i < d * k := by omega
      rw [hdiff_vanish (m_idx - i) hmi_lt, mul_zero]
    rw [iteratedDeriv_poly_eval, ← Polynomial.coeff_zero_eq_eval_zero,
        coeff_iterate_derivative_zero] at hm_deriv
    exact (mul_eq_zero.mp hm_deriv).resolve_left (by exact_mod_cast Nat.factorial_ne_zero m_idx)
  obtain ⟨S_rem, hS_rem⟩ := hdvd_Xpow
  let A := p0 * q
  let B := X ^ (d * k) * S_rem
  have hAB : A + B = 1 := by
    dsimp only [A, B]
    rw [← hS_rem]
    ring
  have hderiv_AB : derivative A = - derivative B := by
    have h1 := congrArg Polynomial.derivative hAB
    rw [Polynomial.derivative_add, Polynomial.derivative_one] at h1
    exact eq_neg_of_add_eq_zero_left h1
  let D_p : ℂ[X] := ∏ r ∈ S, (X - C r) ^ (m r - 1)
  let D_X : ℂ[X] := X ^ (d * k - 1)
  have hDX_dvd : D_X ∣ derivative A := by
    rw [hderiv_AB]
    refine dvd_neg.mpr ?_
    dsimp only [B, D_X]
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    refine dvd_add ?_ ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · have hpow : (X : ℂ[X]) ^ (d * k - 1) ∣ (X : ℂ[X]) ^ (d * k) :=
        pow_dvd_pow _ (Nat.sub_le _ _)
      exact dvd_mul_of_dvd_left hpow _
  have hDp_dvd_p0 : D_p ∣ p0 := by
    rw [hp0_prod]
    refine dvd_mul_of_dvd_right ?_ _
    refine Finset.prod_dvd_prod_of_dvd _ _ fun r _ => ?_
    exact pow_dvd_pow _ (Nat.sub_le _ _)
  have hDp_dvd_dp0 : D_p ∣ derivative p0 := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro r1 hr1 r2 hr2 hne
      have hcop : IsCoprime (X - C r1) (X - C r2) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 (r1 - r2) (sub_ne_zero.mpr hne))
      exact hcop.pow
    · intro r hr
      have hdvd : (X - C r) ^ (m r) ∣ p0 := by
        rw [hp0_prod]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hr) _
      obtain ⟨u, hu⟩ := hdvd
      rw [hu, Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_X_sub_C, mul_one]
      refine dvd_add ?_ ?_
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · have hpow : (X - C r) ^ (m r - 1) ∣ (X - C r) ^ (m r) :=
          pow_dvd_pow _ (Nat.sub_le _ _)
        exact dvd_mul_of_dvd_left hpow _
  have hDp_dvd : D_p ∣ derivative A := by
    dsimp only [A]
    rw [Polynomial.derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_left hDp_dvd_dp0 _) (dvd_mul_of_dvd_left hDp_dvd_p0 _)
  have hcop_Dp_DX : IsCoprime D_p D_X := by
    refine IsCoprime.prod_left fun r hr => ?_
    have hr0 : r ≠ 0 := fun h => hS_not0 (h ▸ hr)
    have hcop : IsCoprime (X - C r) X := by
      simpa using Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 (r - 0) (sub_ne_zero.mpr hr0))
    exact hcop.pow
  have hmul_dvd : D_p * D_X ∣ derivative A := hcop_Dp_DX.mul_dvd hDp_dvd hDX_dvd
  have hA_ne0 : A ≠ 0 := mul_ne_zero hp0_ne0 hq_ne0
  have hA_deg : A.natDegree = N + q.natDegree := Polynomial.natDegree_mul hp0_ne0 hq_ne0
  have hdA_ne0 : derivative A ≠ 0 := by
    intro h0
    have hdeg0 := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h0
    rw [hA_deg] at hdeg0
    omega
  have hdeg_le := Polynomial.natDegree_le_of_dvd hmul_dvd hdA_ne0
  have hDp_ne0 : D_p ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r _
    exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r)
  have hDX_ne0 : D_X ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hDp_deg : D_p.natDegree = N - d := by
    rw [Polynomial.natDegree_prod _ _ fun r _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r)]
    simp_rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hadd : (∑ r ∈ S, (m r - 1)) + d = ∑ r ∈ S, m r := by
      calc
        (∑ r ∈ S, (m r - 1)) + d = (∑ r ∈ S, (m r - 1)) + ∑ _ ∈ S, 1 := by simp [d]
        _ = ∑ r ∈ S, ((m r - 1) + 1) := by rw [← Finset.sum_add_distrib]
        _ = ∑ r ∈ S, m r := Finset.sum_congr rfl fun r hr => Nat.sub_add_cancel (hm_pos r hr)
    rw [hsum_m] at hadd
    omega
  have hDX_deg : D_X.natDegree = d * k - 1 := by simp [D_X]
  rw [Polynomial.natDegree_mul hDp_ne0 hDX_ne0, hDp_deg, hDX_deg,
      Polynomial.natDegree_derivative, hA_deg] at hdeg_le
  have hdk_ge : 1 ≤ d * k := by nlinarith
  have hnq_ge : 1 ≤ N + q.natDegree := by omega
  zify [hN_ge, hdk_ge, hnq_ge] at hdeg_le
  have hqd_z : (q.natDegree : ℤ) ≤ (k : ℤ) - 1 := by omega
  have hd_z : (2 : ℤ) ≤ d := by exact_mod_cast hd_ge2
  have hk_z : (2 : ℤ) ≤ k := by exact_mod_cast hk
  nlinarith
