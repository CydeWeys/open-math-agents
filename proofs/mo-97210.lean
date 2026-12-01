import OMAStatements.S_mo_97210

/-!
Counterexample to `OMA.S_mo_97210.main`: take `B = ULift ℚ` and `R = ⊤`.
Transporting the assumed positive grading to `Polynomial ℚ`, each graded piece is closed
under `ℚ`-scalar multiplication, yielding mutually inverse `ℚ`-algebra automorphisms `σ₂`
and `σ₁/₂` of the ideal `(X^2 - X) ℚ[X]` (`p ↦ ∑ 2^i p_i`). Using `(X^k u) u^(k-1) = (X u)^k`
shows `σ₂(u) ∣ σ₂(X u)` and `σ₂(p) = p.comp R₂` for a polynomial `R₂` with `R₂^2 - R₂ = σ₂(u)`.
Similarly `σ₁/₂(p) = p.comp S₂`, forcing `deg(R₂) = 1` and `R₂ ∈ {X, 1 - X}`, hence
`σ₂(X^2 - X) = X^2 - X`, contradicting `G 0 = ⊥` and `X^2 - X ≠ 0`.
-/

namespace OMA.P_mo_97210

open Polynomial

private lemma loopSet_top_iff {R₀ : Type*} [Ring R₀] (p : Polynomial R₀) :
    p ∈ OMA.S_mo_97210.loopSet (⊤ : NonUnitalSubring R₀) ↔ (X ^ 2 - X : Polynomial R₀) ∣ p := by
  constructor
  · rintro ⟨q, _, hq⟩
    exact ⟨q, hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, fun _ => trivial, hq⟩

private lemma gcd_dvd_of_pow_dvd {A B : Polynomial ℚ} (hA : A ≠ 0)
    (h : ∀ k : ℕ, 1 ≤ k → A ^ (k - 1) ∣ B ^ k) : A ∣ B := by
  by_cases hB : B = 0
  · simp [hB]
  let g := EuclideanDomain.gcd A B
  have hg_dvd_A : g ∣ A := EuclideanDomain.gcd_dvd_left A B
  have hg_dvd_B : g ∣ B := EuclideanDomain.gcd_dvd_right A B
  obtain ⟨a, ha⟩ := hg_dvd_A
  obtain ⟨b, hb⟩ := hg_dvd_B
  have hg_ne : g ≠ 0 := fun h0 => hA (by simp [ha, h0])
  have hcop : IsCoprime a b := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab A B
    have hmul : g * (a * EuclideanDomain.gcdA A B + b * EuclideanDomain.gcdB A B) = g * 1 := by
      calc
        g * (a * EuclideanDomain.gcdA A B + b * EuclideanDomain.gcdB A B)
            = (g * a) * EuclideanDomain.gcdA A B + (g * b) * EuclideanDomain.gcdB A B := by ring
        _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [← ha, ← hb]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B,
      by rw [mul_comm (EuclideanDomain.gcdA A B) a, mul_comm (EuclideanDomain.gcdB A B) b]
         exact mul_left_cancel₀ hg_ne hmul⟩
  have hdvd_g : ∀ k : ℕ, 1 ≤ k → a ^ (k - 1) ∣ g := by
    intro k hk
    have hk_pow := h k hk
    rw [ha, hb, mul_pow, mul_pow] at hk_pow
    have hsplit : g ^ k * b ^ k = g ^ (k - 1) * (g * b ^ k) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hk1, pow_succ]
      ring
    rw [hsplit] at hk_pow
    have ha_pow : a ^ (k - 1) ∣ g * b ^ k :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ hg_ne)).mp hk_pow
    exact (hcop.pow (m := k - 1) (n := k)).dvd_of_dvd_mul_right ha_pow
  have ha_ne : a ≠ 0 := fun h0 => hA (by simp [ha, h0])
  have ha_deg : a.natDegree = 0 := by
    by_contra hdeg
    have hpos : 1 ≤ a.natDegree := Nat.pos_of_ne_zero hdeg
    let k := g.natDegree + 2
    have hle := Polynomial.natDegree_le_of_dvd (hdvd_g k (by omega)) hg_ne
    rw [Polynomial.natDegree_pow] at hle
    have hk1 : k - 1 = g.natDegree + 1 := rfl
    rw [hk1] at hle
    nlinarith
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp ha_deg
  have hc_ne : c ≠ 0 := fun h0 => ha_ne (by simp [← hc, h0])
  have ha_unit : IsUnit a := by
    rw [← hc]
    exact Polynomial.isUnit_C.mpr (Ne.isUnit hc_ne)
  obtain ⟨u, hu⟩ := ha_unit
  refine ⟨↑u⁻¹ * b, ?_⟩
  calc
    B = g * b := hb
    _ = g * (a * (↑u⁻¹ * b)) := by rw [← hu, ← mul_assoc ↑u ↑u⁻¹ b, Units.mul_inv, one_mul]
    _ = A * (↑u⁻¹ * b) := by rw [ha, mul_assoc]

open Classical in
private lemma grading_contradiction
    (G : ℕ → AddSubgroup (Polynomial ℚ))
    (hG0 : G 0 = ⊥)
    (hG_ideal : ∀ (i : ℕ) (p : Polynomial ℚ), p ∈ G i → (X ^ 2 - X : Polynomial ℚ) ∣ p)
    (hG_uniq : ∀ p : Polynomial ℚ, (X ^ 2 - X : Polynomial ℚ) ∣ p →
      ∃! h : Polynomial (Polynomial ℚ), h.eval 1 = p ∧ ∀ i : ℕ, h.coeff i ∈ G i)
    (hG_mul : ∀ (i j : ℕ) (p q : Polynomial ℚ), p ∈ G i → q ∈ G j → p * q ∈ G (i + j)) :
    False := by
  let u : Polynomial ℚ := X ^ 2 - X
  let v : Polynomial ℚ := X * u
  have hu_mem : u ∣ u := dvd_rfl
  have hu_ne : u ≠ 0 := by
    intro h0
    have := congr_arg (fun p : Polynomial ℚ => p.eval 2) h0
    norm_num [u] at this
  have hG_smul : ∀ (i : ℕ) (c : ℚ) (p : Polynomial ℚ), p ∈ G i → c • p ∈ G i := by
    intro i c p hp
    have hdiv_num : (c.num : ℤ) • p ∈ G i := (G i).zsmul_mem hp c.num
    have hdiv_num' : (c.num : ℚ) • p ∈ G i := by
      have hcast : (c.num : ℤ) • p = (c.num : ℚ) • p := by
        rw [zsmul_eq_mul, smul_eq_C_mul, map_intCast]
      rwa [← hcast]
    have hc_eq : c = (c.num : ℚ) / (c.den : ℚ) := (Rat.num_div_den c).symm
    have hden_ne : c.den ≠ 0 := c.den_nz
    let r : Polynomial ℚ := ((c.den : ℚ)⁻¹) • ((c.num : ℚ) • p)
    have hr_eq : c • p = r := by
      dsimp [r]
      conv_lhs => rw [hc_eq, div_eq_inv_mul, mul_comm]
      rw [mul_smul, smul_comm]
    rw [hr_eq]
    have hr_ideal : u ∣ r := by
      obtain ⟨q, hq⟩ := hG_ideal i p hp
      refine ⟨((c.den : ℚ)⁻¹ * (c.num : ℚ)) • q, ?_⟩
      dsimp [r]
      rw [hq, ← mul_smul, smul_eq_C_mul, smul_eq_C_mul]
      dsimp [u]; ring
    obtain ⟨h, ⟨hh_eval, hh_coeff⟩, hh_uniq⟩ := hG_uniq r hr_ideal
    let h₀ : Polynomial (Polynomial ℚ) := Polynomial.monomial i ((c.num : ℚ) • p)
    have hh₀_eval : h₀.eval 1 = (c.num : ℚ) • p := by
      simp [h₀]
    have hh₀_coeff : ∀ k : ℕ, h₀.coeff k ∈ G k := by
      intro k
      by_cases hk : k = i
      · subst hk; simpa [h₀] using hdiv_num'
      · rw [coeff_monomial, if_neg (Ne.symm hk)]
        exact (G k).zero_mem
    have hc_den_h_eval : (c.den • h).eval 1 = (c.num : ℚ) • p := by
      rw [nsmul_eq_mul, eval_mul, eval_natCast, hh_eval]
      dsimp [r]
      simp only [smul_eq_C_mul]
      rw [← mul_assoc, ← mul_assoc, ← C_eq_natCast, ← C_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hden_ne), C_1, one_mul]
    have hc_den_h_coeff : ∀ k : ℕ, (c.den • h).coeff k ∈ G k := by
      intro k
      simpa using (G k).nsmul_mem (hh_coeff k) c.den
    have heq : c.den • h = h₀ := by
      have hp_ideal : u ∣ (c.num : ℚ) • p := by
        obtain ⟨q, hq⟩ := hG_ideal i p hp
        exact ⟨(c.num : ℚ) • q, by rw [hq, smul_eq_C_mul, smul_eq_C_mul]; dsimp [u]; ring⟩
      obtain ⟨g, _, hg_uniq⟩ := hG_uniq ((c.num : ℚ) • p) hp_ideal
      exact (hg_uniq (c.den • h) ⟨hc_den_h_eval, hc_den_h_coeff⟩).trans
        (hg_uniq h₀ ⟨hh₀_eval, hh₀_coeff⟩).symm
    have hsupp : ∀ k : ℕ, k ≠ i → h.coeff k = 0 := by
      intro k hk
      have hck := congr_arg (fun f : Polynomial (Polynomial ℚ) => f.coeff k) heq
      have hck_l : (c.den • h).coeff k = (c.den : ℚ) • h.coeff k := by
        simp [nsmul_eq_mul, smul_eq_C_mul]
      simp only [h₀, coeff_monomial, if_neg (Ne.symm hk)] at hck
      rw [hck_l] at hck
      exact (smul_eq_zero.mp hck).resolve_left (Nat.cast_ne_zero.mpr hden_ne)
    have hr_coeff : r = h.coeff i := by
      rw [← hh_eval, eval_eq_sum]
      dsimp [Polynomial.sum]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [hsupp k hk]
      · intro hi
        simp only [mem_support_iff, ne_eq, not_not] at hi
        simp [hi]
    rw [hr_coeff]
    exact hh_coeff i
  choose H hH_spec hH_uniq using fun p hp => hG_uniq p hp
  let applyScale (β : ℚ) (p : Polynomial ℚ) (hp : u ∣ p) : Polynomial ℚ :=
    (H p hp).eval (C β)
  have hscale_ideal : ∀ β p (hp : u ∣ p), u ∣ applyScale β p hp := by
    intro β p hp
    dsimp [applyScale]
    rw [eval_eq_sum]
    dsimp [Polynomial.sum]
    apply Finset.dvd_sum
    intro i _
    have hi : (H p hp).coeff i ∈ G i := (hH_spec p hp).2 i
    have hmul : (H p hp).coeff i * (C β) ^ i = (β ^ i) • (H p hp).coeff i := by
      rw [← C_pow, mul_comm, smul_eq_C_mul]
    rw [hmul]
    exact hG_ideal i _ (hG_smul i (β ^ i) _ hi)
  have hscale_add : ∀ β p q (hp : u ∣ p) (hq : u ∣ q),
      applyScale β (p + q) (dvd_add hp hq) = applyScale β p hp + applyScale β q hq := by
    intro β p q hp hq
    have hsum : H (p + q) (dvd_add hp hq) = H p hp + H q hq := by
      refine (hH_uniq (p + q) (dvd_add hp hq) (H p hp + H q hq) ⟨?_, ?_⟩).symm
      · simp [(hH_spec p hp).1, (hH_spec q hq).1]
      · intro i
        simpa using (G i).add_mem ((hH_spec p hp).2 i) ((hH_spec q hq).2 i)
    simp [applyScale, hsum]
  have hscale_mul : ∀ β p q (hp : u ∣ p) (hq : u ∣ q),
      applyScale β (p * q) (dvd_mul_of_dvd_left hp q) =
        applyScale β p hp * applyScale β q hq := by
    intro β p q hp hq
    have hprod : H (p * q) (dvd_mul_of_dvd_left hp q) = H p hp * H q hq := by
      refine (hH_uniq (p * q) (dvd_mul_of_dvd_left hp q) (H p hp * H q hq) ⟨?_, ?_⟩).symm
      · simp [(hH_spec p hp).1, (hH_spec q hq).1]
      · intro k
        have hsum : H p hp = ∑ i ∈ (H p hp).support, Polynomial.monomial i ((H p hp).coeff i) :=
          (H p hp).sum_monomial_eq.symm
        rw [show H p hp * H q hq =
          (∑ i ∈ (H p hp).support, Polynomial.monomial i ((H p hp).coeff i)) * H q hq by
          rw [← hsum]]
        rw [Finset.sum_mul, finsetSum_coeff]
        apply (G k).sum_mem
        intro i _
        rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, mul_comm (X ^ i)]
        by_cases hik : i ≤ k
        · have hk_eq : k = (k - i) + i := (Nat.sub_add_cancel hik).symm
          have hadd : i + (k - i) = k := by omega
          have hc_mul : (H q hq * X ^ i).coeff k = (H q hq).coeff (k - i) := by
            rw [hk_eq, coeff_mul_X_pow]
            simp
          rw [hc_mul]
          simpa [hadd] using hG_mul i (k - i) _ _ ((hH_spec p hp).2 i) ((hH_spec q hq).2 (k - i))
        · have hzero : ∀ (m : ℕ) (f : Polynomial (Polynomial ℚ)) (n : ℕ),
              n < m → (f * X ^ m).coeff n = 0 := by
            intro m
            induction m with
            | zero => intro _ _ h; omega
            | succ m ih =>
              intro f n hn
              rcases n with _ | n
              · simp [pow_succ, ← mul_assoc]
              · rw [pow_succ, ← mul_assoc, coeff_mul_X]
                exact ih f n (by omega)
          rw [hzero i (H q hq) k (by omega), mul_zero]
          exact (G k).zero_mem
    simp [applyScale, hprod]
  have hscale_smul : ∀ β (c : ℚ) p (hp : u ∣ p),
      applyScale β (c • p) (dvd_trans hp (by rw [smul_eq_C_mul]; exact dvd_mul_left p (C c))) =
        c • applyScale β p hp := by
    intro β c p hp
    have hcp_dvd : u ∣ c • p := by
      rw [smul_eq_C_mul]
      exact dvd_mul_of_dvd_right hp (C c)
    have hsmul : H (c • p) hcp_dvd = C c • H p hp := by
      refine (hH_uniq (c • p) hcp_dvd (C c • H p hp) ⟨?_, ?_⟩).symm
      · rw [eval_smul, smul_eq_mul, ← smul_eq_C_mul, (hH_spec p hp).1]
      · intro i
        rw [coeff_smul, smul_eq_mul, ← smul_eq_C_mul]
        exact hG_smul i c _ ((hH_spec p hp).2 i)
    dsimp [applyScale]
    rw [hsmul, eval_smul, smul_eq_mul, ← smul_eq_C_mul]
  have hscale_inv : ∀ β γ : ℚ, β * γ = 1 → ∀ p (hp : u ∣ p),
      applyScale γ (applyScale β p hp) (hscale_ideal β p hp) = p := by
    intro β γ hβγ p hp
    let h' : Polynomial (Polynomial ℚ) :=
      ∑ i ∈ (H p hp).support, Polynomial.monomial i ((β ^ i) • (H p hp).coeff i)
    have hh'_eval : h'.eval 1 = applyScale β p hp := by
      dsimp [h', applyScale]
      rw [eval_finsetSum, eval_eq_sum]
      dsimp [Polynomial.sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [eval_monomial, one_pow, mul_one, smul_eq_C_mul, C_pow, mul_comm]
    have hh'_coeff : ∀ i : ℕ, h'.coeff i ∈ G i := by
      intro i
      dsimp [h']
      rw [finsetSum_coeff]
      by_cases hi : i ∈ (H p hp).support
      · rw [Finset.sum_eq_single i]
        · simp only [coeff_monomial]
          exact hG_smul i (β ^ i) _ ((hH_spec p hp).2 i)
        · intro j _ hji
          simp [coeff_monomial, hji]
        · intro hi'; exact False.elim (hi' hi)
      · rw [Finset.sum_eq_zero]
        · exact (G i).zero_mem
        · intro j hj
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simp [coeff_monomial, hji]
    have hH_eq : H (applyScale β p hp) (hscale_ideal β p hp) = h' :=
      (hH_uniq _ _ h' ⟨hh'_eval, hh'_coeff⟩).symm
    dsimp [applyScale]
    rw [hH_eq]
    dsimp [h']
    rw [eval_finsetSum]
    calc
      ∑ i ∈ (H p hp).support, (Polynomial.monomial i ((β ^ i) • (H p hp).coeff i)).eval (C γ)
          = ∑ i ∈ (H p hp).support, (H p hp).coeff i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [eval_monomial, smul_eq_C_mul, C_pow, mul_assoc, mul_comm ((H p hp).coeff i),
              ← mul_assoc, ← mul_pow, ← C_mul, hβγ, C_1, one_pow, one_mul]
      _ = (H p hp).eval 1 := by
            rw [eval_eq_sum]
            dsimp [Polynomial.sum]
            simp
      _ = p := (hH_spec p hp).1
  let scaleMap (β : ℚ) (p : Polynomial ℚ) : Polynomial ℚ :=
    if hp : u ∣ p then applyScale β p hp else 0
  have hscaleMap_inj : ∀ β : ℚ, β ≠ 0 → ∀ p, u ∣ p → scaleMap β p = 0 → p = 0 := by
    intro β hβ p hp h0
    have h1 : applyScale β⁻¹ (applyScale β p hp) (hscale_ideal β p hp) = p :=
      hscale_inv β β⁻¹ (mul_inv_cancel₀ hβ) p hp
    have h0' : applyScale β p hp = 0 := by simpa [scaleMap, hp] using h0
    have hz : H 0 (dvd_zero u) = 0 :=
      (hH_uniq 0 (dvd_zero u) 0 ⟨by simp, fun i => by simp [(G i).zero_mem]⟩).symm
    have h2 : applyScale β⁻¹ 0 (dvd_zero u) = 0 := by simp [applyScale, hz]
    rw [← h1]
    simp_rw [h0']
    exact h2
  -- Helper: any injective ring-like map on ideal I satisfies σ(p) = p.comp R
  have hcomp_rep : ∀ σ : Polynomial ℚ → Polynomial ℚ,
      (∀ p, u ∣ p → u ∣ σ p) →
      (∀ p, u ∣ p → σ p = 0 → p = 0) →
      (∀ p q, u ∣ p → u ∣ q → σ (p + q) = σ p + σ q) →
      (∀ p q, u ∣ p → u ∣ q → σ (p * q) = σ p * σ q) →
      (∀ (c : ℚ) p, u ∣ p → σ (c • p) = c • σ p) →
      ∃ R : Polynomial ℚ, 1 ≤ R.natDegree ∧ ∀ p, u ∣ p → σ p = p.comp R := by
    intro σ hσ_id hσ_inj hσ_add hσ_mul hσ_smul
    have hA_ne : σ u ≠ 0 := fun h => hu_ne (hσ_inj u hu_mem h)
    have hv_mem : u ∣ v := dvd_mul_left u X
    have hpow_map : ∀ p, u ∣ p → ∀ m : ℕ, 1 ≤ m → σ (p ^ m) = (σ p) ^ m := by
      intro p hp m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [pow_succ, pow_succ, hσ_mul _ _ (dvd_pow hp (by omega)) hp, ih]
    have hpow_dvd : ∀ k : ℕ, 1 ≤ k → (σ u) ^ (k - 1) ∣ (σ v) ^ k := by
      intro k hk
      rcases k with _ | _ | k
      · omega
      · simp
      · have hid : (X ^ (k + 2) * u) * u ^ (k + 1) = v ^ (k + 2) := by
          dsimp [v]; rw [mul_pow]; ring
        have hmul_eq := hσ_mul (X ^ (k + 2) * u) (u ^ (k + 1))
          (dvd_mul_left u _) (dvd_pow hu_mem (by omega))
        rw [hid, hpow_map v hv_mem (k + 2) (by omega),
          hpow_map u hu_mem (k + 1) (by omega)] at hmul_eq
        refine ⟨σ (X ^ (k + 2) * u), ?_⟩
        simp only [Nat.add_sub_cancel]
        rw [show k + 1 + 1 = k + 2 by ring, hmul_eq, mul_comm]
    obtain ⟨R, hR⟩ := gcd_dvd_of_pow_dvd hA_ne hpow_dvd
    have hσ_xk : ∀ k : ℕ, σ (X ^ k * u) = R ^ k * σ u := by
      intro k
      rcases k with _ | _ | k
      · simp
      · simpa [pow_one, mul_comm] using hR
      · have hm := hσ_mul (X ^ (k + 2) * u) (u ^ (k + 1))
          (dvd_mul_left u _) (dvd_pow hu_mem (by omega))
        have hid : (X ^ (k + 2) * u) * u ^ (k + 1) = v ^ (k + 2) := by
          dsimp [v]; rw [mul_pow]; ring
        rw [hid, hpow_map v hv_mem (k + 2) (by omega), hpow_map u hu_mem (k + 1) (by omega),
          hR, mul_pow] at hm
        have h_cancel : σ (X ^ (k + 2) * u) * (σ u) ^ (k + 1) =
            (R ^ (k + 2) * σ u) * (σ u) ^ (k + 1) := by
          calc
            σ (X ^ (k + 2) * u) * (σ u) ^ (k + 1) = (σ u) ^ (k + 2) * R ^ (k + 2) := by
              rw [hm]
            _ = (R ^ (k + 2) * σ u) * (σ u) ^ (k + 1) := by ring
        exact mul_right_cancel₀ (pow_ne_zero _ hA_ne) h_cancel
    have hσ_qu : ∀ q : Polynomial ℚ, σ (q * u) = q.comp R * σ u := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [add_mul, hσ_add _ _ (dvd_mul_left u p) (dvd_mul_left u q), hp, hq, add_comp, add_mul]
      | monomial k c =>
        rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul,
          hσ_smul c (X ^ k * u) (dvd_mul_left u _), hσ_xk k]
        simp only [mul_comp, C_comp, pow_comp, X_comp, smul_eq_C_mul, mul_assoc]
    have hvu : v ^ 2 = u ^ 3 + u * v := by dsimp [u, v]; ring
    have hσ_v2 : σ (v ^ 2) = σ v ^ 2 := hpow_map v hv_mem 2 (by omega)
    have hσ_u3 : σ (u ^ 3) = σ u ^ 3 := hpow_map u hu_mem 3 (by omega)
    have hσ_uv : σ (u * v) = σ u * σ v := hσ_mul u v hu_mem hv_mem
    have hR_rel := congr_arg σ hvu
    rw [hσ_v2, hσ_add _ _ (dvd_pow hu_mem (by omega)) (dvd_mul_of_dvd_left hu_mem v),
      hσ_u3, hσ_uv, hR] at hR_rel
    have hR_eq : (R ^ 2 - R) * (σ u) ^ 2 = (σ u) * (σ u) ^ 2 := by
      calc
        (R ^ 2 - R) * (σ u) ^ 2 = (σ u * R) ^ 2 - σ u * (σ u * R) := by ring
        _ = (σ u) ^ 3 := by rw [hR_rel]; ring
        _ = (σ u) * (σ u) ^ 2 := by ring
    have hAu : σ u = R ^ 2 - R := (mul_right_cancel₀ (pow_ne_zero 2 hA_ne) hR_eq).symm
    have hR_deg : 1 ≤ R.natDegree := by
      by_contra hlt
      have h0 : R.natDegree = 0 := by omega
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
      rw [← hc] at hAu
      have hAu_dvd : u ∣ σ u := hσ_id u hu_mem
      have heval0 : (σ u).eval 0 = 0 :=
        dvd_iff_isRoot.mp (dvd_trans (show X - C 0 ∣ u from ⟨X - 1, by dsimp [u]; simp; ring⟩) hAu_dvd)
      rw [hAu] at heval0
      simp only [eval_sub, eval_pow, eval_C] at heval0
      have hAu_C : σ u = C (c ^ 2 - c) := by rw [hAu]; simp
      rw [heval0, C_0] at hAu_C
      exact hA_ne hAu_C
    refine ⟨R, hR_deg, ?_⟩
    intro p hp
    obtain ⟨q, rfl⟩ := hp
    rw [mul_comm u q, hσ_qu q, hAu, mul_comp]
    congr 1
    simp [u]
  have hcomp_for : ∀ β : ℚ, β ≠ 0 →
      ∃ R : Polynomial ℚ, 1 ≤ R.natDegree ∧ ∀ p, u ∣ p → scaleMap β p = p.comp R := by
    intro β hβ
    apply hcomp_rep (scaleMap β)
    · intro p hp
      dsimp only [scaleMap]; rw [dif_pos hp]; exact hscale_ideal β p hp
    · exact hscaleMap_inj β hβ
    · intro p q hp hq
      dsimp only [scaleMap]; rw [dif_pos (dvd_add hp hq), dif_pos hp, dif_pos hq]
      exact hscale_add β p q hp hq
    · intro p q hp hq
      dsimp only [scaleMap]; rw [dif_pos (dvd_mul_of_dvd_left hp q), dif_pos hp, dif_pos hq]
      exact hscale_mul β p q hp hq
    · intro c p hp
      have hcp : u ∣ c • p := by rw [smul_eq_C_mul]; exact dvd_mul_of_dvd_right hp (C c)
      dsimp only [scaleMap]; rw [dif_pos hcp, dif_pos hp]
      exact hscale_smul β c p hp
  obtain ⟨R, hR_deg, hR_comp⟩ := hcomp_for 2 (by norm_num)
  obtain ⟨S, hS_deg, hS_comp⟩ := hcomp_for (2⁻¹) (by norm_num)
  have hSR : u = u.comp (R.comp S) := by
    have h1 : scaleMap (2⁻¹) (scaleMap 2 u) = u := by
      dsimp only [scaleMap]
      rw [dif_pos hu_mem, dif_pos (hscale_ideal 2 u hu_mem)]
      exact hscale_inv 2 (2⁻¹) (by norm_num) u hu_mem
    have hu2_dvd : u ∣ scaleMap 2 u := by
      dsimp only [scaleMap]; rw [dif_pos hu_mem]; exact hscale_ideal 2 u hu_mem
    rw [hS_comp _ hu2_dvd, hR_comp u hu_mem, comp_assoc] at h1
    exact h1.symm
  have hu_deg : u.natDegree = 2 := by
    dsimp [u]
    compute_degree!
  have hdeg_eq := congr_arg Polynomial.natDegree hSR
  rw [natDegree_comp, natDegree_comp, hu_deg] at hdeg_eq
  have hR_deg_one : R.natDegree = 1 := by nlinarith
  have hR_lin : R = C (R.coeff 1) * X + C (R.coeff 0) :=
    eq_X_add_C_of_natDegree_le_one (by omega)
  have hR_c1_ne : R.coeff 1 ≠ 0 := by
    intro h0
    rw [h0, C_0, zero_mul, zero_add] at hR_lin
    have := congr_arg Polynomial.natDegree hR_lin
    simp [hR_deg_one] at this
  have hσu_dvd : u ∣ scaleMap 2 u := by
    dsimp only [scaleMap]; rw [dif_pos hu_mem]; exact hscale_ideal 2 u hu_mem
  rw [hR_comp u hu_mem] at hσu_dvd
  have hev0 : (u.comp R).eval 0 = 0 :=
    dvd_iff_isRoot.mp (dvd_trans (show X - C 0 ∣ u from ⟨X - 1, by dsimp [u]; simp; ring⟩) hσu_dvd)
  have hev1 : (u.comp R).eval 1 = 0 :=
    dvd_iff_isRoot.mp (dvd_trans (show X - C 1 ∣ u from ⟨X, by dsimp [u]; simp; ring⟩) hσu_dvd)
  simp only [eval_comp] at hev0 hev1
  have hr0 : R.eval 0 = 0 ∨ R.eval 0 = 1 := by
    dsimp [u] at hev0
    simp only [eval_sub, eval_pow, eval_X] at hev0
    rcases mul_eq_zero.mp (show R.eval 0 * (R.eval 0 - 1) = 0 by linarith) with h | h
    · left; exact h
    · right; linarith
  have hr1 : R.eval 1 = 0 ∨ R.eval 1 = 1 := by
    dsimp [u] at hev1
    simp only [eval_sub, eval_pow, eval_X] at hev1
    rcases mul_eq_zero.mp (show R.eval 1 * (R.eval 1 - 1) = 0 by linarith) with h | h
    · left; exact h
    · right; linarith
  have hR0 : R.eval 0 = R.coeff 0 := by
    conv_lhs => rw [hR_lin]
    simp
  have hR1 : R.eval 1 = R.coeff 1 + R.coeff 0 := by
    conv_lhs => rw [hR_lin]
    simp
  have hRu : u.comp R = u := by
    rcases hr0 with h0 | h0 <;> rcases hr1 with h1 | h1
    · exfalso; apply hR_c1_ne; linarith
    · have hc0 : R.coeff 0 = 0 := by linarith
      have hc1 : R.coeff 1 = 1 := by linarith
      rw [hR_lin, hc0, hc1, C_1, C_0, one_mul, add_zero]
      simp
    · have hc0 : R.coeff 0 = 1 := by linarith
      have hc1 : R.coeff 1 = -1 := by linarith
      rw [hR_lin, hc0, hc1]
      dsimp [u]
      simp only [sub_comp, pow_comp, X_comp, C_neg, C_1]
      ring
    · exfalso; apply hR_c1_ne; linarith
  have hσu_eq_u : applyScale 2 u hu_mem = u := by
    have := hR_comp u hu_mem
    dsimp only [scaleMap] at this
    rw [dif_pos hu_mem] at this
    rw [this, hRu]
  let h' : Polynomial (Polynomial ℚ) :=
    ∑ i ∈ (H u hu_mem).support, Polynomial.monomial i (((2 : ℚ) ^ i) • (H u hu_mem).coeff i)
  have hh'_eval : h'.eval 1 = u := by
    rw [← hσu_eq_u]
    dsimp [h', applyScale]
    rw [eval_finsetSum, eval_eq_sum]
    dsimp [Polynomial.sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_monomial, one_pow, mul_one, smul_eq_C_mul, C_pow, mul_comm]
  have hh'_coeff : ∀ i : ℕ, h'.coeff i ∈ G i := by
    intro i
    dsimp [h']
    rw [finsetSum_coeff]
    by_cases hi : i ∈ (H u hu_mem).support
    · rw [Finset.sum_eq_single i]
      · simp only [coeff_monomial]
        exact hG_smul i ((2 : ℚ) ^ i) _ ((hH_spec u hu_mem).2 i)
      · intro j _ hji
        simp [coeff_monomial, hji]
      · intro hi'; exact False.elim (hi' hi)
    · rw [Finset.sum_eq_zero]
      · exact (G i).zero_mem
      · intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [coeff_monomial, hji]
  have hH_fixed : H u hu_mem = h' := (hH_uniq u hu_mem h' ⟨hh'_eval, hh'_coeff⟩).symm
  have hHu_zero : H u hu_mem = 0 := by
    ext i n
    by_cases hi0 : i = 0
    · subst hi0
      have hc0 : (H u hu_mem).coeff 0 ∈ G 0 := (hH_spec u hu_mem).2 0
      rw [hG0] at hc0
      have h00 : (H u hu_mem).coeff 0 = 0 := AddSubgroup.mem_bot.mp hc0
      simp [h00]
    · have hc := congr_arg (fun f : Polynomial (Polynomial ℚ) => f.coeff i) hH_fixed
      have hcoeff_h' : h'.coeff i = ((2 : ℚ) ^ i) • (H u hu_mem).coeff i := by
        dsimp [h']
        rw [finsetSum_coeff]
        by_cases hi : i ∈ (H u hu_mem).support
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [coeff_monomial, hji]
          · intro hi'; exact False.elim (hi' hi)
        · rw [Finset.sum_eq_zero]
          · simp only [mem_support_iff, ne_eq, not_not] at hi
            simp [hi]
          · intro j hj
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            simp [coeff_monomial, hji]
      rw [hcoeff_h'] at hc
      have hdiff : ((2 : ℚ) ^ i - 1) • (H u hu_mem).coeff i = 0 := by
        rw [sub_smul, one_smul, ← hc, sub_self]
      have hpow_ne : (2 : ℚ) ^ i - 1 ≠ 0 := by
        have hgt : (1 : ℚ) < (2 : ℚ) ^ i := one_lt_pow₀ (by norm_num) hi0
        linarith
      have hci0 : (H u hu_mem).coeff i = 0 := (smul_eq_zero.mp hdiff).resolve_left hpow_ne
      simp [hci0]
  have hu0 : u = 0 := by
    rw [← (hH_spec u hu_mem).1, hHu_zero]
    simp
  exact hu_ne hu0

theorem main :
    ¬ (∀ (B : Type u) [Ring B] (R : NonUnitalSubring B),
      ∃ G : ℕ → AddSubgroup (Polynomial B),
        G 0 = ⊥ ∧
        (∀ (i : ℕ) (p : Polynomial B), p ∈ G i → p ∈ OMA.S_mo_97210.loopSet R) ∧
        (∀ p ∈ OMA.S_mo_97210.loopSet R, ∃! h : Polynomial (Polynomial B),
          h.eval 1 = p ∧ ∀ i : ℕ, h.coeff i ∈ G i) ∧
        (∀ (i j : ℕ) (p q : Polynomial B),
          p ∈ G i → q ∈ G j → p * q ∈ G (i + j))) := by
  intro hall
  obtain ⟨G, hG0, hG_ideal, hG_uniq, hG_mul⟩ :=
    hall (ULift.{u} ℚ) (⊤ : NonUnitalSubring (ULift.{u} ℚ))
  let e : Polynomial (ULift.{u} ℚ) ≃+* Polynomial ℚ :=
    Polynomial.mapEquiv ULift.ringEquiv
  have he_poly : e (X ^ 2 - X) = X ^ 2 - X := by
    simp [e, Polynomial.mapEquiv_apply]
  have he_symm_poly : e.symm (X ^ 2 - X) = X ^ 2 - X := by
    rw [RingEquiv.symm_apply_eq, he_poly]
  let G' : ℕ → AddSubgroup (Polynomial ℚ) := fun i => (G i).map e.toAddMonoidHom
  refine grading_contradiction G' ?_ ?_ ?_ ?_
  · simp [G', hG0]
  · intro i p hp
    rcases hp with ⟨p₀, hp₀, rfl⟩
    have hloop := hG_ideal i p₀ hp₀
    rw [loopSet_top_iff] at hloop
    obtain ⟨q₀, hq₀⟩ := hloop
    refine ⟨e q₀, ?_⟩
    have hmap := congr_arg e hq₀
    rw [map_mul, he_poly] at hmap
    exact hmap
  · intro p hp
    have hp₀ : e.symm p ∈ OMA.S_mo_97210.loopSet (⊤ : NonUnitalSubring (ULift.{u} ℚ)) := by
      rw [loopSet_top_iff]
      obtain ⟨q, hq⟩ := hp
      refine ⟨e.symm q, ?_⟩
      have hmap := congr_arg e.symm hq
      rw [map_mul, he_symm_poly] at hmap
      exact hmap
    obtain ⟨h₀, ⟨hh₀_eval, hh₀_coeff⟩, hh₀_uniq⟩ := hG_uniq (e.symm p) hp₀
    let mapH : Polynomial (Polynomial (ULift.{u} ℚ)) ≃+* Polynomial (Polynomial ℚ) :=
      Polynomial.mapEquiv e
    have hmapH_eval : ∀ f, (mapH f).eval 1 = e (f.eval 1) := by
      intro f
      simp [mapH, Polynomial.mapEquiv_apply, Polynomial.eval_map]
    have hmapH_symm_eval : ∀ f, (mapH.symm f).eval 1 = e.symm (f.eval 1) := by
      intro f
      have := hmapH_eval (mapH.symm f)
      rw [RingEquiv.apply_symm_apply] at this
      exact (RingEquiv.eq_symm_apply e).mpr this.symm
    refine ⟨mapH h₀, ⟨?_, ?_⟩, ?_⟩
    · rw [hmapH_eval, hh₀_eval, RingEquiv.apply_symm_apply]
    · intro i
      exact ⟨h₀.coeff i, hh₀_coeff i, by simp [mapH, Polynomial.mapEquiv_apply]⟩
    · intro h ⟨hh_eval, hh_coeff⟩
      have heq0 : mapH.symm h = h₀ := by
        apply hh₀_uniq
        refine ⟨?_, ?_⟩
        · rw [hmapH_symm_eval, hh_eval]
        · intro i
          rcases hh_coeff i with ⟨c, hc, hce⟩
          change e c = h.coeff i at hce
          have hc' : e.symm (h.coeff i) = c := by rw [← hce, e.symm_apply_apply]
          have hcoeff_symm : (mapH.symm h).coeff i = e.symm (h.coeff i) := by
            have heq_coeff := congr_arg (fun g : Polynomial (Polynomial ℚ) => g.coeff i)
              (mapH.apply_symm_apply h)
            change (mapH (mapH.symm h)).coeff i = h.coeff i at heq_coeff
            simp only [mapH, Polynomial.mapEquiv_apply, Polynomial.coeff_map] at heq_coeff
            exact (RingEquiv.eq_symm_apply e).mpr heq_coeff
          rw [hcoeff_symm, hc']
          exact hc
      rw [← heq0, RingEquiv.apply_symm_apply]
  · intro i j p q hp hq
    rcases hp with ⟨p₀, hp₀, rfl⟩
    rcases hq with ⟨q₀, hq₀, rfl⟩
    exact ⟨p₀ * q₀, hG_mul i j p₀ q₀ hp₀ hq₀, map_mul e p₀ q₀⟩

end OMA.P_mo_97210

theorem OMA.solution : type_of% @OMA.S_mo_97210.main := OMA.P_mo_97210.main
