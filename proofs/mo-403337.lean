import OMAStatements.S_mo_403337
import Mathlib.NumberTheory.Chebyshev

namespace OMA.P_mo_403337

open Filter Finset Real
open OMA.S_mo_403337

lemma floor_rpow_succ_le {c : ℝ} (hc1 : c < 1) {n : ℕ} (hn : 1 ≤ n) :
    Nat.floor (((n + 1 : ℕ) : ℝ) ^ c) ≤ Nat.floor ((n : ℝ) ^ c) + 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1_le_n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnc_le_n : (n : ℝ) ^ c ≤ n := by
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le h1_le_n hc1.le
  have h1_add : (1 : ℝ) ≤ 1 + 1 / n := by
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hpow_le : (1 + 1 / (n : ℝ)) ^ c ≤ 1 + 1 / (n : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (1 + 1 / (n : ℝ))]
    exact Real.rpow_le_rpow_of_exponent_le h1_add hc1.le
  have hstep : (((n + 1 : ℕ) : ℝ) ^ c) ≤ (n : ℝ) ^ c + 1 := by
    have hsplit : ((n + 1 : ℕ) : ℝ) = (n : ℝ) * (1 + 1 / n) := by
      push_cast
      field_simp
    rw [hsplit, Real.mul_rpow hn_pos.le (by linarith)]
    calc
      (n : ℝ) ^ c * (1 + 1 / (n : ℝ)) ^ c
          ≤ (n : ℝ) ^ c * (1 + 1 / (n : ℝ)) := by gcongr
      _ = (n : ℝ) ^ c + (n : ℝ) ^ c / (n : ℝ) := by ring
      _ ≤ (n : ℝ) ^ c + (n : ℝ) / (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ c + 1 := by rw [div_self hn_pos.ne']
  have hlt : (((n + 1 : ℕ) : ℝ) ^ c) < ((Nat.floor ((n : ℝ) ^ c) + 1 + 1 : ℕ) : ℝ) := by
    have hfl : (n : ℝ) ^ c < (Nat.floor ((n : ℝ) ^ c) : ℝ) + 1 := Nat.lt_floor_add_one _
    push_cast at hstep ⊢
    linarith
  have hlt2 := Nat.floor_lt (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ c) |>.mpr hlt
  omega

lemma exists_floor_rpow_eq {c : ℝ} (hc1 : c < 1) :
    ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 1 ≤ m → m ≤ Nat.floor ((n : ℝ) ^ c) →
      ∃ k ∈ Icc 1 n, Nat.floor ((k : ℝ) ^ c) = m := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
      intro m hm1 hmle
      rcases Nat.eq_or_lt_of_le hn with h_eq | h_lt
      · have hn0 : n = 0 := by omega
        subst hn0
        have hfl : Nat.floor (((0 + 1 : ℕ) : ℝ) ^ c) = 1 := by simp
        rw [hfl] at hmle
        have hm : m = 1 := by omega
        subst hm
        exact ⟨1, by simp, by simp⟩
      · have hn1 : 1 ≤ n := by omega
        rcases le_or_gt m (Nat.floor ((n : ℝ) ^ c)) with hm_le | hm_gt
        · obtain ⟨k, hk, hkeq⟩ := ih hn1 m hm1 hm_le
          exact ⟨k, mem_Icc.mpr ⟨(mem_Icc.mp hk).1, by have := (mem_Icc.mp hk).2; omega⟩, hkeq⟩
        · have hstep := floor_rpow_succ_le hc1 hn1
          have hm_eq : m = Nat.floor (((n + 1 : ℕ) : ℝ) ^ c) := by omega
          exact ⟨n + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩, hm_eq.symm⟩

lemma primeCountFloorPowers_le {c x : ℝ} (hc0 : 0 ≤ c) (hx : 0 ≤ x) :
    primeCountFloorPowers c x ≤ Nat.primeCounting (Nat.floor (x ^ c)) := by
  unfold primeCountFloorPowers
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  refine card_le_card fun p hp => ?_
  rw [mem_filter, mem_image] at hp
  rcases hp with ⟨⟨n, hn, rfl⟩, hp_prime⟩
  rw [mem_filter, mem_range]
  refine ⟨?_, hp_prime⟩
  rw [mem_Icc] at hn
  have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2) (Nat.floor_le hx)
  have hnc : (n : ℝ) ^ c ≤ x ^ c := Real.rpow_le_rpow (by positivity) hnx hc0
  have hfl : Nat.floor ((n : ℝ) ^ c) ≤ Nat.floor (x ^ c) := Nat.floor_mono hnc
  omega

lemma primeCounting_le_primeCountFloorPowers {c y : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hy : 2 ≤ y) :
    Nat.primeCounting (Nat.floor ((y / 2) ^ c)) ≤ primeCountFloorPowers c y := by
  have hfl1 : 1 ≤ Nat.floor y := by
    rw [Nat.one_le_floor_iff]
    linarith
  have hy2 : y / 2 ≤ (Nat.floor y : ℝ) := by
    have hlt := Nat.lt_floor_add_one y
    linarith
  have hpow_le : (y / 2) ^ c ≤ (Nat.floor y : ℝ) ^ c :=
    Real.rpow_le_rpow (by linarith) hy2 hc0.le
  have hfl_le : Nat.floor ((y / 2) ^ c) ≤ Nat.floor ((Nat.floor y : ℝ) ^ c) :=
    Nat.floor_mono hpow_le
  refine le_trans (Nat.monotone_primeCounting hfl_le) ?_
  unfold primeCountFloorPowers
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  refine card_le_card fun p hp => ?_
  rw [mem_filter, mem_range] at hp
  rcases hp with ⟨hp_lt, hp_prime⟩
  rw [mem_filter, mem_image]
  refine ⟨?_, hp_prime⟩
  have hp1 : 1 ≤ p := hp_prime.one_lt.le
  obtain ⟨k, hk, hkeq⟩ := exists_floor_rpow_eq hc1 (Nat.floor y) hfl1 p hp1 (by omega)
  exact ⟨k, hk, hkeq⟩

lemma chebyshev_lower_linear {u : ℝ} (hu1000 : 1000 ≤ u)
    (hu_log : 1000 / (Real.log 2) ^ 2 ≤ u) :
    (Real.log 2 / 2) * u ≤ (u - 1) * Real.log 2 - Real.log (u + 2) := by
  have h_log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : 1000 ≤ u * (Real.log 2) ^ 2 := by
    rwa [div_le_iff₀ (sq_pos_of_pos h_log2_pos)] at hu_log
  have hsq : Real.sqrt (u + 2) ≤ (Real.log 2 / 8) * u := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have h1 : (Real.log 2 / 8 * u) ^ 2 = (u * Real.log 2 ^ 2) * u / 64 := by ring
      rw [h1]
      have h2 : 1000 * u / 64 ≤ (u * Real.log 2 ^ 2) * u / 64 := by
        gcongr
      nlinarith
  have hlog_bound : Real.log (u + 2) ≤ (Real.log 2 / 4) * u := by
    have hu2_pos : 0 < u + 2 := by linarith
    have hs_pos : 0 < Real.sqrt (u + 2) := Real.sqrt_pos.mpr hu2_pos
    have hsq_eq : u + 2 = Real.sqrt (u + 2) ^ (2 : ℕ) := (Real.sq_sqrt hu2_pos.le).symm
    have hle : Real.log (Real.sqrt (u + 2)) ≤ Real.sqrt (u + 2) - 1 :=
      Real.log_le_sub_one_of_pos hs_pos
    calc
      Real.log (u + 2) = 2 * Real.log (Real.sqrt (u + 2)) := by
        rw [hsq_eq, Real.log_pow]
        norm_num
      _ ≤ 2 * (Real.sqrt (u + 2) - 1) := by linarith
      _ ≤ 2 * Real.sqrt (u + 2) := by linarith
      _ ≤ 2 * ((Real.log 2 / 8) * u) := by linarith
      _ = (Real.log 2 / 4) * u := by ring
  have hlog2_le : Real.log 2 ≤ (Real.log 2 / 4) * u := by
    nlinarith
  linarith

end OMA.P_mo_403337

open Filter Real
open OMA.S_mo_403337 OMA.P_mo_403337 in
theorem OMA.solution : type_of% @OMA.S_mo_403337.main := by
  intro c hc0 hc1
  set C1 : ℝ := (Real.log 4 + 1) / c
  set C2 : ℝ := (Real.log 2 / 2) * (2 * Real.exp 1) ^ (-c) / c
  have hC1_pos : 0 < C1 := by positivity
  have hC2_pos : 0 < C2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbase : 0 < (2 * Real.exp 1) ^ (-c) := by positivity
    positivity
  have hxc_atTop : Tendsto (fun x : ℝ => x ^ c) atTop atTop :=
    tendsto_rpow_atTop hc0
  have huc_atTop : Tendsto (fun x : ℝ => (x / (2 * Real.exp 1)) ^ c) atTop atTop :=
    hxc_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  have hup_ev : ∀ᶠ x in atTop,
      (primeCountFloorPowers c x : ℝ) ≤ C1 * (x ^ c / Real.log x) := by
    have hcheb := hxc_atTop.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one)
    filter_upwards [hcheb, eventually_gt_atTop 1] with x hx_cheb hx1
    have hle_pi : (primeCountFloorPowers c x : ℝ) ≤ Nat.primeCounting (Nat.floor (x ^ c)) := by
      exact_mod_cast primeCountFloorPowers_le hc0.le (by linarith)
    have hlog_xc : Real.log (x ^ c) = c * Real.log x := Real.log_rpow (by linarith) c
    calc
      (primeCountFloorPowers c x : ℝ)
          ≤ (Nat.primeCounting (Nat.floor (x ^ c)) : ℝ) := hle_pi
      _ ≤ (Real.log 4 + 1) * x ^ c / Real.log (x ^ c) := hx_cheb
      _ = C1 * (x ^ c / Real.log x) := by
        rw [hlog_xc]
        dsimp only [C1]
        ring
  have hlow_ev : ∀ᶠ x in atTop,
      C2 * (x ^ c / Real.log x) ≤ (primeCountFloorPowers c (x / Real.exp 1) : ℝ) := by
    have hu_1000 : ∀ᶠ x in atTop, 1000 ≤ (x / (2 * Real.exp 1)) ^ c :=
      huc_atTop.eventually_ge_atTop 1000
    have hu_log : ∀ᶠ x in atTop, 1000 / (Real.log 2) ^ 2 ≤ (x / (2 * Real.exp 1)) ^ c :=
      huc_atTop.eventually_ge_atTop (1000 / (Real.log 2) ^ 2)
    have hx_2e : ∀ᶠ x in atTop, 2 * Real.exp 1 ≤ x :=
      eventually_ge_atTop (2 * Real.exp 1)
    filter_upwards [hu_1000, hu_log, hx_2e, eventually_gt_atTop 1] with x hu1000 hu_l hx2e hx1
    set u : ℝ := (x / (2 * Real.exp 1)) ^ c
    have hu1 : 1 < u := by linarith
    have hlog_u_pos : 0 < Real.log u := Real.log_pos hu1
    have hlog_x_pos : 0 < Real.log x := Real.log_pos hx1
    have hpi_le : (Nat.primeCounting (Nat.floor u) : ℝ) ≤ primeCountFloorPowers c (x / Real.exp 1) := by
      have hy : 2 ≤ x / Real.exp 1 := by
        rw [le_div_iff₀ (Real.exp_pos 1)]
        linarith
      have hdiv : (x / Real.exp 1) / 2 = x / (2 * Real.exp 1) := by ring
      have hpc := primeCounting_le_primeCountFloorPowers hc0 hc1 hy
      rw [hdiv] at hpc
      exact_mod_cast hpc
    have hpi_ge : ((u - 1) * Real.log 2 - Real.log (u + 2)) / Real.log u ≤
        (Nat.primeCounting (Nat.floor u) : ℝ) := Chebyshev.pi_ge' hu1
    have hlin := chebyshev_lower_linear hu1000 hu_l
    have hlog_u_le : Real.log u ≤ c * Real.log x := by
      have hx2e_pos : 0 < x / (2 * Real.exp 1) := div_pos (by linarith) (by positivity)
      have hdiv_le : x / (2 * Real.exp 1) ≤ x := by
        have h2e1 : 1 ≤ 2 * Real.exp 1 := by
          have : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
          linarith
        exact div_le_self (by linarith) h2e1
      rw [show u = (x / (2 * Real.exp 1)) ^ c from rfl, Real.log_rpow hx2e_pos]
      gcongr
    have hu_eq : u = (2 * Real.exp 1) ^ (-c) * x ^ c := by
      rw [show u = (x / (2 * Real.exp 1)) ^ c from rfl,
        Real.div_rpow (by linarith) (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
      ring
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      C2 * (x ^ c / Real.log x)
          = (Real.log 2 / 2) * ((2 * Real.exp 1) ^ (-c) * x ^ c) / (c * Real.log x) := by
            dsimp only [C2]; ring
      _ = (Real.log 2 / 2) * u / (c * Real.log x) := by rw [← hu_eq]
      _ ≤ (Real.log 2 / 2) * u / Real.log u := by
            gcongr
      _ ≤ ((u - 1) * Real.log 2 - Real.log (u + 2)) / Real.log u := by
            gcongr
      _ ≤ (Nat.primeCounting (Nat.floor u) : ℝ) := hpi_ge
      _ ≤ (primeCountFloorPowers c (x / Real.exp 1) : ℝ) := hpi_le
  have h1mc_atTop : Tendsto (fun x : ℝ => x ^ (1 - c)) atTop atTop :=
    tendsto_rpow_atTop (sub_pos.mpr hc1)
  have hgap_ev : ∀ᶠ x in atTop, C1 ^ 2 < c * Real.exp 1 * C2 * x ^ (1 - c) := by
    have hthresh := h1mc_atTop.eventually_gt_atTop (C1 ^ 2 / (c * Real.exp 1 * C2))
    refine hthresh.mono fun x hx => ?_
    have hden_pos : 0 < c * Real.exp 1 * C2 := by positivity
    rwa [div_lt_iff₀ hden_pos, mul_comm] at hx
  have hall : ∀ᶠ x in atTop, 1 < x ∧
      (primeCountFloorPowers c x : ℝ) ≤ C1 * (x ^ c / Real.log x) ∧
      C2 * (x ^ c / Real.log x) ≤ (primeCountFloorPowers c (x / Real.exp 1) : ℝ) ∧
      C1 ^ 2 < c * Real.exp 1 * C2 * x ^ (1 - c) :=
    (eventually_gt_atTop 1).and (hup_ev.and (hlow_ev.and hgap_ev))
  rw [eventually_atTop] at hall
  obtain ⟨X0, hX0⟩ := hall
  refine ⟨max 2 X0, by linarith [le_max_left 2 X0], fun x hx => ?_⟩
  obtain ⟨hx1, hup, hlow, hgap⟩ := hX0 x (le_trans (le_max_right 2 X0) hx)
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hxc_pos : 0 < x ^ c := Real.rpow_pos_of_pos hx0 c
  have hscale_pos : 0 < x ^ (2 * c) / Real.log x ^ 2 := by positivity
  have hlhs : (primeCountFloorPowers c x : ℝ) ^ 2 ≤ C1 ^ 2 * (x ^ (2 * c) / Real.log x ^ 2) := by
    have hnonneg : 0 ≤ (primeCountFloorPowers c x : ℝ) := by positivity
    have hpow2 : (x ^ c) ^ (2 : ℕ) = x ^ (2 * c) := by
      rw [← Real.rpow_natCast (x ^ c) 2, ← Real.rpow_mul hx0.le, mul_comm c ((2 : ℕ) : ℝ)]
      norm_num
    calc
      (primeCountFloorPowers c x : ℝ) ^ 2
          ≤ (C1 * (x ^ c / Real.log x)) ^ 2 := by nlinarith
      _ = C1 ^ 2 * ((x ^ c) ^ (2 : ℕ) / Real.log x ^ 2) := by ring
      _ = C1 ^ 2 * (x ^ (2 * c) / Real.log x ^ 2) := by rw [hpow2]
  have hrhs : (c * Real.exp 1 * C2) * x ^ (1 - c) * (x ^ (2 * c) / Real.log x ^ 2) ≤
      c * (Real.exp 1 * x / Real.log x) * (primeCountFloorPowers c (x / Real.exp 1) : ℝ) := by
    have hpow : x ^ (1 - c) * x ^ (2 * c) = x * x ^ c := by
      rw [← Real.rpow_add hx0, show (1 - c) + 2 * c = 1 + c by ring, Real.rpow_add hx0,
        Real.rpow_one]
    have hpos_pre : 0 ≤ c * (Real.exp 1 * x / Real.log x) := by positivity
    calc
      (c * Real.exp 1 * C2) * x ^ (1 - c) * (x ^ (2 * c) / Real.log x ^ 2)
          = (c * Real.exp 1 * C2) * ((x ^ (1 - c) * x ^ (2 * c)) / Real.log x ^ 2) := by ring
      _ = c * (Real.exp 1 * x / Real.log x) * (C2 * (x ^ c / Real.log x)) := by
            rw [hpow]; ring
      _ ≤ c * (Real.exp 1 * x / Real.log x) * (primeCountFloorPowers c (x / Real.exp 1) : ℝ) := by
            exact mul_le_mul_of_nonneg_left hlow hpos_pre
  have hstrict : C1 ^ 2 * (x ^ (2 * c) / Real.log x ^ 2) <
      (c * Real.exp 1 * C2) * x ^ (1 - c) * (x ^ (2 * c) / Real.log x ^ 2) :=
    mul_lt_mul_of_pos_right hgap hscale_pos
  linarith
