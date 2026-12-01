import OMAStatements.S_mo_330448

namespace OMA.P_mo_330448

open Matrix SimpleGraph Finset

noncomputable section

private def eigValP (n k : ℕ) : ℝ :=
  4 * Real.sin ((k : ℝ) * Real.pi / (2 * (n : ℝ))) ^ 2

private def eigVecP (n : ℕ) (k : ℕ) (i : Fin n) : ℝ :=
  Real.cos ((k : ℝ) * Real.pi * ((i : ℝ) + 1 / 2) / (n : ℝ))

private lemma trig_step (α θ : ℝ) :
    2 * Real.cos α - Real.cos (α - θ) - Real.cos (α + θ) =
      4 * Real.sin (θ / 2) ^ 2 * Real.cos α := by
  rw [Real.cos_sub, Real.cos_add]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq (θ / 2)
    have h3 : 2 * (θ / 2) = θ := by ring
    rw [h3] at h1
    linarith
  rw [hcos]
  ring

private lemma pathGraph_neighborFinset_eq (n : ℕ) (i : Fin n) :
    letI := Classical.decRel (pathGraph n).Adj
    (pathGraph n).neighborFinset i =
      (if h : 0 < (i : ℕ) then {⟨(i : ℕ) - 1, Nat.lt_trans (Nat.pred_lt h.ne') i.isLt⟩} else ∅) ∪
      (if h : (i : ℕ) + 1 < n then {⟨(i : ℕ) + 1, h⟩} else ∅) := by
  classical
  ext j
  simp only [mem_neighborFinset, pathGraph_adj, mem_union]
  constructor
  · rintro (hj | hj)
    · right
      have hj' : (i : ℕ) + 1 < n := hj ▸ j.isLt
      simp only [hj', ↓reduceDIte, mem_singleton]
      exact Fin.ext hj.symm
    · left
      have hi0 : 0 < (i : ℕ) := by omega
      simp only [hi0, ↓reduceDIte, mem_singleton]
      exact Fin.ext (by simp only; omega)
  · rintro (hj | hj)
    · split_ifs at hj with hi0
      · simp only [mem_singleton] at hj
        right
        rw [hj]
        simp only
        omega
      · simp at hj
    · split_ifs at hj with hin
      · simp only [mem_singleton] at hj
        left
        rw [hj]
      · simp at hj

private lemma pathGraph_neighbor_disjoint (n : ℕ) (i : Fin n) :
    Disjoint
      (if h : 0 < (i : ℕ) then ({⟨(i : ℕ) - 1, Nat.lt_trans (Nat.pred_lt h.ne') i.isLt⟩} : Finset (Fin n)) else ∅)
      (if h : (i : ℕ) + 1 < n then {⟨(i : ℕ) + 1, h⟩} else ∅) := by
  split_ifs with h1 h2
  · simp only [disjoint_singleton, ne_eq, Fin.ext_iff]
    omega
  · simp
  · simp
  · simp

private lemma pathGraph_lapMatrix_mulVec_apply (n : ℕ) (u : Fin n → ℝ) (i : Fin n) :
    letI := Classical.decRel (pathGraph n).Adj
    ((pathGraph n).lapMatrix ℝ *ᵥ u) i =
      (if h : 0 < (i : ℕ) then u i - u ⟨(i : ℕ) - 1, Nat.lt_trans (Nat.pred_lt h.ne') i.isLt⟩ else 0) +
      (if h : (i : ℕ) + 1 < n then u i - u ⟨(i : ℕ) + 1, h⟩ else 0) := by
  classical
  rw [lapMatrix_mulVec_apply]
  have hset := pathGraph_neighborFinset_eq n i
  have hdisj := pathGraph_neighbor_disjoint n i
  have hcard : (((pathGraph n).neighborFinset i).card : ℝ) =
      (if 0 < (i : ℕ) then (1 : ℝ) else 0) + (if (i : ℕ) + 1 < n then 1 else 0) := by
    rw [hset, card_union_of_disjoint hdisj]
    push_cast
    split_ifs <;> norm_num
  have hsum : ∑ j ∈ (pathGraph n).neighborFinset i, u j =
      (if h : 0 < (i : ℕ) then u ⟨(i : ℕ) - 1, Nat.lt_trans (Nat.pred_lt h.ne') i.isLt⟩ else 0) +
      (if h : (i : ℕ) + 1 < n then u ⟨(i : ℕ) + 1, h⟩ else 0) := by
    rw [hset, sum_union hdisj]
    split_ifs <;> simp
  rw [SimpleGraph.degree, hcard, hsum]
  split_ifs <;> ring

private lemma pathGraph_eigVec_spec (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    letI := Classical.decRel (pathGraph n).Adj
    (pathGraph n).lapMatrix ℝ *ᵥ eigVecP n k = eigValP n k • eigVecP n k := by
  classical
  ext i
  rw [Pi.smul_apply, smul_eq_mul, pathGraph_lapMatrix_mulVec_apply]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ : ℝ := (k : ℝ) * Real.pi / (n : ℝ)
  let α : ℝ := θ * ((i : ℝ) + 1 / 2)
  have hα : eigVecP n k i = Real.cos α := by
    simp only [eigVecP, α, θ]
    ring_nf
  have hθ2 : eigValP n k = 4 * Real.sin (θ / 2) ^ 2 := by
    simp only [eigValP, θ]
    ring_nf
  have hleft : (if h : 0 < (i : ℕ) then eigVecP n k i - eigVecP n k ⟨(i : ℕ) - 1, Nat.lt_trans (Nat.pred_lt h.ne') i.isLt⟩ else 0) =
      Real.cos α - Real.cos (α - θ) := by
    split_ifs with h
    · have hcast : (((⟨(i : ℕ) - 1, Nat.lt_trans (Nat.pred_lt h.ne') i.isLt⟩ : Fin n) : ℕ) : ℝ) = (i : ℝ) - 1 := by
        simp only [Nat.cast_sub h]
        norm_num
      have hprev : eigVecP n k ⟨(i : ℕ) - 1, Nat.lt_trans (Nat.pred_lt h.ne') i.isLt⟩ = Real.cos (α - θ) := by
        simp only [eigVecP, hcast, α, θ]
        ring_nf
      rw [hα, hprev]
    · have hi0 : (i : ℕ) = 0 := by omega
      have hα0 : α - θ = -α := by
        simp only [α, θ, hi0]
        norm_num
        ring
      rw [hα0, Real.cos_neg, sub_self]
  have hright : (if h : (i : ℕ) + 1 < n then eigVecP n k i - eigVecP n k ⟨(i : ℕ) + 1, h⟩ else 0) =
      Real.cos α - Real.cos (α + θ) := by
    split_ifs with h
    · have hnext : eigVecP n k ⟨(i : ℕ) + 1, h⟩ = Real.cos (α + θ) := by
        simp only [eigVecP, Nat.cast_add, Nat.cast_one, α, θ]
        ring_nf
      rw [hα, hnext]
    · have hin : (i : ℕ) + 1 = n := by omega
      have hαn : α + θ = (k : ℝ) * (2 * Real.pi) - α := by
        have hcast : ((i : ℝ) + 1) = (n : ℝ) := by exact_mod_cast hin
        simp only [α, θ]
        calc
          (k : ℝ) * Real.pi / (n : ℝ) * ((i : ℝ) + 1 / 2) + (k : ℝ) * Real.pi / (n : ℝ)
              = (k : ℝ) * Real.pi / (n : ℝ) * (2 * ((i : ℝ) + 1) - ((i : ℝ) + 1 / 2)) := by ring
          _ = (k : ℝ) * Real.pi / (n : ℝ) * (2 * (n : ℝ) - ((i : ℝ) + 1 / 2)) := by rw [hcast]
          _ = (k : ℝ) * (2 * Real.pi) - (k : ℝ) * Real.pi / (n : ℝ) * ((i : ℝ) + 1 / 2) := by
              field_simp [hn0]
      rw [hαn, Real.cos_nat_mul_two_pi_sub, sub_self]
  rw [hleft, hright, hθ2, hα]
  have hmain := trig_step α θ
  linarith

private lemma eigVecP_zero (n : ℕ) : eigVecP n 0 = fun _ => 1 := by
  ext i
  simp [eigVecP]

private lemma eigVecP_ne_zero (n : ℕ) (hn : 1 ≤ n) {k : ℕ} (hk : k < n) : eigVecP n k ≠ 0 := by
  intro h0
  have hv := congr_fun h0 ⟨0, hn⟩
  simp only [eigVecP, Nat.cast_zero, zero_add, Pi.zero_apply] at hv
  have hpos : 0 < Real.cos ((k : ℝ) * Real.pi * (1 / 2) / (n : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have h1 : 0 ≤ (k : ℝ) * Real.pi * (1 / 2) / (n : ℝ) := by positivity
      linarith [Real.pi_pos]
    · have hkn : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [div_lt_iff₀ hn0]
      nlinarith [Real.pi_pos]
  linarith

private lemma eigValP_strictMono (n : ℕ) (hn : 1 ≤ n) :
    StrictMono (fun k : Fin n => eigValP n k.1) := by
  intro a b hab
  simp only [eigValP]
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha0 : 0 ≤ (a.1 : ℝ) * Real.pi / (2 * (n : ℝ)) := by positivity
  have hb2 : (b.1 : ℝ) * Real.pi / (2 * (n : ℝ)) ≤ Real.pi / 2 := by
    have hb_lt : (b.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr b.isLt
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hle : (a.1 : ℝ) * Real.pi / (2 * (n : ℝ)) ≤ (b.1 : ℝ) * Real.pi / (2 * (n : ℝ)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab.le) Real.pi_pos.le) (by positivity)
  have ha_mem : (a.1 : ℝ) * Real.pi / (2 * (n : ℝ)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], le_trans hle hb2⟩
  have hb_mem : (b.1 : ℝ) * Real.pi / (2 * (n : ℝ)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hb2⟩
  have hlt : (a.1 : ℝ) * Real.pi / (2 * (n : ℝ)) < (b.1 : ℝ) * Real.pi / (2 * (n : ℝ)) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) Real.pi_pos) (by positivity)
  have hsin_lt := Real.strictMonoOn_sin ha_mem hb_mem hlt
  have hsin_nonneg : 0 ≤ Real.sin ((a.1 : ℝ) * Real.pi / (2 * (n : ℝ))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha0 (le_trans (le_trans (le_of_lt hlt) hb2) (by linarith [Real.pi_pos]))
  have hsq : Real.sin ((a.1 : ℝ) * Real.pi / (2 * (n : ℝ))) ^ 2 < Real.sin ((b.1 : ℝ) * Real.pi / (2 * (n : ℝ))) ^ 2 := by
    nlinarith
  linarith

private lemma lapMatrix_dotProduct_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V → ℝ) :
    dotProduct (G.lapMatrix ℝ *ᵥ u) v = dotProduct u (G.lapMatrix ℝ *ᵥ v) := by
  have hsymm : (G.lapMatrix ℝ).transpose = G.lapMatrix ℝ := (isSymm_lapMatrix ℝ G).eq
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm]

private lemma eigVecP_orthog (n : ℕ) (hn : 1 ≤ n) {j k : Fin n} (hjk : j ≠ k) :
    dotProduct (eigVecP n j.1) (eigVecP n k.1) = 0 := by
  classical
  have h1 : dotProduct ((pathGraph n).lapMatrix ℝ *ᵥ eigVecP n j.1) (eigVecP n k.1) =
      dotProduct (eigVecP n j.1) ((pathGraph n).lapMatrix ℝ *ᵥ eigVecP n k.1) :=
    lapMatrix_dotProduct_comm (pathGraph n) _ _
  rw [pathGraph_eigVec_spec n hn j.1, pathGraph_eigVec_spec n hn k.1] at h1
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
  have hne : eigValP n j.1 ≠ eigValP n k.1 := (eigValP_strictMono n hn).injective.ne hjk
  by_contra hd
  apply hne
  exact mul_right_cancel₀ hd h1

private lemma dotProduct_self_pos {V : Type*} [Fintype V] {u : V → ℝ} (hu : u ≠ 0) :
    0 < dotProduct u u := by
  have hnonneg : 0 ≤ dotProduct u u := by
    simp only [dotProduct]
    exact sum_nonneg (fun i _ => mul_self_nonneg (u i))
  refine lt_of_le_of_ne hnonneg (fun h => hu ?_)
  ext i
  have hsum : ∑ j : V, u j * u j = 0 := h.symm
  have hterm : u i * u i = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u j))).mp hsum i (mem_univ i)
  exact mul_self_eq_zero.mp hterm

private lemma pathGraph_poincare (n : ℕ) (hn : 1 ≤ n) (u : Fin n → ℝ) (hu : ∑ i : Fin n, u i = 0) :
    letI := Classical.decRel (pathGraph n).Adj
    eigValP n 1 * dotProduct u u ≤ dotProduct u ((pathGraph n).lapMatrix ℝ *ᵥ u) := by
  classical
  have hli : LinearIndependent ℝ (fun k : Fin n => eigVecP n k.1) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have hdot : dotProduct (∑ k : Fin n, a k • eigVecP n k.1) (eigVecP n j.1) = 0 := by
      rw [ha, zero_dotProduct]
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul] at hdot
    rw [sum_eq_single j] at hdot
    · have hpos := dotProduct_self_pos (eigVecP_ne_zero n hn j.isLt)
      exact (mul_eq_zero.mp hdot).resolve_right hpos.ne'
    · intro k _ hkj
      rw [eigVecP_orthog n hn hkj, mul_zero]
    · intro hj
      exact absurd (mem_univ j) hj
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let c : Fin n → ℝ := b.repr u
  have hu_eq : u = ∑ k : Fin n, c k • eigVecP n k.1 := by
    simpa [c, b] using (b.sum_repr u).symm
  have hc0 : c (⟨0, hn⟩ : Fin n) = 0 := by
    have hdot0 : dotProduct u (eigVecP n 0) = 0 := by
      simp only [dotProduct, eigVecP_zero, mul_one]
      exact hu
    rw [hu_eq, sum_dotProduct] at hdot0
    simp only [smul_dotProduct, smul_eq_mul] at hdot0
    rw [sum_eq_single (⟨0, hn⟩ : Fin n)] at hdot0
    · have hpos := dotProduct_self_pos (eigVecP_ne_zero n hn hn)
      exact (mul_eq_zero.mp hdot0).resolve_right hpos.ne'
    · intro k _ hk0
      rw [eigVecP_orthog n hn hk0, mul_zero]
    · intro h0
      exact absurd (mem_univ (⟨0, hn⟩ : Fin n)) h0
  have hnorm : dotProduct u u = ∑ k : Fin n, c k ^ 2 * dotProduct (eigVecP n k.1) (eigVecP n k.1) := by
    conv_lhs => rw [hu_eq]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single j]
    · ring
    · intro k _ hkj
      rw [eigVecP_orthog n hn hkj]
      ring
    · intro hj
      exact absurd (mem_univ j) hj
  have hquad : dotProduct u ((pathGraph n).lapMatrix ℝ *ᵥ u) =
      ∑ k : Fin n, c k ^ 2 * eigValP n k.1 * dotProduct (eigVecP n k.1) (eigVecP n k.1) := by
    conv_lhs => rw [hu_eq]
    simp only [mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, pathGraph_eigVec_spec n hn]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single j]
    · ring
    · intro k _ hkj
      rw [eigVecP_orthog n hn hkj]
      ring
    · intro hj
      exact absurd (mem_univ j) hj
  rw [hnorm, hquad, mul_sum]
  refine sum_le_sum fun k _ => ?_
  by_cases hk0 : k = ⟨0, hn⟩
  · subst hk0
    rw [hc0]
    simp
  · have hk1 : 1 ≤ k.1 := by
      have : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
      omega
    have hnn : 0 ≤ c k ^ 2 * dotProduct (eigVecP n k.1) (eigVecP n k.1) :=
      mul_nonneg (sq_nonneg _) (dotProduct_self_pos (eigVecP_ne_zero n hn k.isLt)).le
    have hle : eigValP n 1 ≤ eigValP n k.1 := by
      rcases eq_or_lt_of_le hk1 with h1 | h1
      · rw [h1]
      · exact (eigValP_strictMono n hn (show (⟨1, by omega⟩ : Fin n) < k from h1)).le
    calc
      eigValP n 1 * (c k ^ 2 * dotProduct (eigVecP n k.1) (eigVecP n k.1))
          ≤ eigValP n k.1 * (c k ^ 2 * dotProduct (eigVecP n k.1) (eigVecP n k.1)) :=
            mul_le_mul_of_nonneg_right hle hnn
      _ = c k ^ 2 * eigValP n k.1 * dotProduct (eigVecP n k.1) (eigVecP n k.1) := by ring

private lemma pathGraph_quadForm (n : ℕ) (u : Fin n → ℝ) :
    letI := Classical.decRel (pathGraph n).Adj
    dotProduct u ((pathGraph n).lapMatrix ℝ *ᵥ u) =
      ∑ i : Fin n, if h : (i : ℕ) + 1 < n then (u ⟨(i : ℕ) + 1, h⟩ - u i) ^ 2 else 0 := by
  classical
  cases n with
  | zero => simp
  | succ m =>
    have h1 := lapMatrix_toLinearMap₂' ℝ (pathGraph (m + 1)) u
    rw [Matrix.toLinearMap₂'_apply'] at h1
    rw [h1]
    have hsplit : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if (pathGraph (m + 1)).Adj i j then (u i - u j) ^ 2 else 0) =
        (∑ i : Fin (m + 1), if h : 0 < (i : ℕ) then (u i - u ⟨(i : ℕ) - 1, Nat.lt_trans (Nat.pred_lt h.ne') i.isLt⟩) ^ 2 else 0) +
        (∑ i : Fin (m + 1), if h : (i : ℕ) + 1 < m + 1 then (u i - u ⟨(i : ℕ) + 1, h⟩) ^ 2 else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hfilt : (Finset.univ.filter fun j : Fin (m + 1) => (pathGraph (m + 1)).Adj i j) =
          (pathGraph (m + 1)).neighborFinset i := by
        ext j
        simp
      have hset := pathGraph_neighborFinset_eq (m + 1) i
      have hdisj := pathGraph_neighbor_disjoint (m + 1) i
      rw [← sum_filter, hfilt, hset, sum_union hdisj]
      split_ifs <;> simp
    have hshift : (∑ i : Fin (m + 1), if h : 0 < (i : ℕ) then (u i - u ⟨(i : ℕ) - 1, Nat.lt_trans (Nat.pred_lt h.ne') i.isLt⟩) ^ 2 else 0) =
        (∑ i : Fin (m + 1), if h : (i : ℕ) + 1 < m + 1 then (u ⟨(i : ℕ) + 1, h⟩ - u i) ^ 2 else 0) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
        Nat.zero_lt_succ, Fin.val_castSucc, Fin.val_last, add_zero]
      refine sum_congr rfl fun i _ => ?_
      have h1' : (⟨(i : ℕ) + 1 - 1, by omega⟩ : Fin (m + 1)) = i.castSucc := Fin.ext (by simp)
      have h2' : (⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 1)) = i.succ := Fin.ext (by simp)
      rw [dif_pos (Nat.add_lt_add_right i.isLt 1), h1', h2']
    have hsym : (∑ i : Fin (m + 1), if h : (i : ℕ) + 1 < m + 1 then (u i - u ⟨(i : ℕ) + 1, h⟩) ^ 2 else 0) =
        (∑ i : Fin (m + 1), if h : (i : ℕ) + 1 < m + 1 then (u ⟨(i : ℕ) + 1, h⟩ - u i) ^ 2 else 0) := by
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hsplit, hshift, hsym]
    ring

private lemma lapMatrix_mulVec_apply_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (p : V) :
    (G.lapMatrix ℝ *ᵥ f) p = ∑ q : V, if G.Adj p q then f p - f q else 0 := by
  rw [lapMatrix_mulVec_apply, SimpleGraph.degree, ← sum_filter]
  have hfilt : (Finset.univ.filter fun q : V => G.Adj p q) = G.neighborFinset p := by
    ext q
    simp
  rw [hfilt, sum_sub_distrib, sum_const, nsmul_eq_mul]

private lemma sum_stairV {n : ℕ} (f : Fin n × Fin n → ℝ) :
    (∑ p : {p : Fin n × Fin n // p.1 < p.2}, f p.1) =
      ∑ x : Fin n, ∑ y : Fin n, if x < y then f (x, y) else 0 := by
  have h1 : (∑ x : Fin n, ∑ y : Fin n, if x < y then f (x, y) else 0) =
      ∑ p : Fin n × Fin n, if p.1 < p.2 then f p else 0 :=
    (Fintype.sum_prod_type (fun p : Fin n × Fin n => if p.1 < p.2 then f p else 0)).symm
  rw [h1, ← sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
    (fun p => by simp) f).symm

private lemma stairV_val_congr {n : ℕ} (v : {p : Fin n × Fin n // p.1 < p.2} → ℝ)
    {a c b d : Fin n} (ha : a = c) (hb : b = d) (h1 : a < b) (h2 : c < d) :
    v ⟨(a, b), h1⟩ = v ⟨(c, d), h2⟩ := by
  subst ha; subst hb; rfl

private def lift (n : ℕ) (φ : Fin n → ℝ) (p : {p : Fin n × Fin n // p.1 < p.2}) : ℝ :=
  φ p.1.1 + φ p.1.2

private lemma staircase_intertwine (n : ℕ) (φ : Fin n → ℝ) :
    letI := Classical.decRel (OMA.S_mo_330448.staircase n).Adj
    letI := Classical.decRel (pathGraph n).Adj
    (OMA.S_mo_330448.staircase n).lapMatrix ℝ *ᵥ lift n φ =
      lift n ((pathGraph n).lapMatrix ℝ *ᵥ φ) := by
  classical
  ext p
  rw [lapMatrix_mulVec_apply_eq_sum]
  simp only [lift]
  rw [lapMatrix_mulVec_apply_eq_sum, lapMatrix_mulVec_apply_eq_sum]
  have hadj : ∀ q : {p : Fin n × Fin n // p.1 < p.2},
      (OMA.S_mo_330448.staircase n).Adj p q ↔
        ((pathGraph n).Adj p.1.1 q.1.1 ∧ p.1.2 = q.1.2) ∨
        ((pathGraph n).Adj p.1.2 q.1.2 ∧ p.1.1 = q.1.1) := by
    intro q
    simp only [OMA.S_mo_330448.staircase, SimpleGraph.induce_adj, SimpleGraph.boxProd_adj]
  have hsplit : (∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if (OMA.S_mo_330448.staircase n).Adj p q then (φ p.1.1 + φ p.1.2) - (φ q.1.1 + φ q.1.2) else 0) =
      (∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if (pathGraph n).Adj p.1.1 q.1.1 ∧ p.1.2 = q.1.2 then φ p.1.1 - φ q.1.1 else 0) +
      (∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if (pathGraph n).Adj p.1.2 q.1.2 ∧ p.1.1 = q.1.1 then φ p.1.2 - φ q.1.2 else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [hadj q]
    by_cases h1 : (pathGraph n).Adj p.1.1 q.1.1 ∧ p.1.2 = q.1.2
    · have h2 : ¬ ((pathGraph n).Adj p.1.2 q.1.2 ∧ p.1.1 = q.1.1) := by
        rintro ⟨_, hpe⟩
        exact (pathGraph n).ne_of_adj h1.1 hpe
      rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, h1.2]
      ring
    · by_cases h2 : (pathGraph n).Adj p.1.2 q.1.2 ∧ p.1.1 = q.1.1
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, h2.2]
        ring
      · simp [h1, h2]
  have hs1 : (∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if (pathGraph n).Adj p.1.1 q.1.1 ∧ p.1.2 = q.1.2 then φ p.1.1 - φ q.1.1 else 0) =
      ∑ x : Fin n, if (pathGraph n).Adj p.1.1 x ∧ x ≠ p.1.2 then φ p.1.1 - φ x else 0 := by
    rw [sum_stairV (fun r => if (pathGraph n).Adj p.1.1 r.1 ∧ p.1.2 = r.2 then φ p.1.1 - φ r.1 else 0)]
    refine sum_congr rfl fun x _ => ?_
    have hy : (∑ y : Fin n, if x < y then (if (pathGraph n).Adj p.1.1 x ∧ p.1.2 = y then φ p.1.1 - φ x else 0) else 0) =
        if x < p.1.2 ∧ (pathGraph n).Adj p.1.1 x then φ p.1.1 - φ x else 0 := by
      rw [sum_eq_single p.1.2]
      · by_cases hlt : x < p.1.2 <;> by_cases had : (pathGraph n).Adj p.1.1 x <;> simp [hlt, had]
      · intro y _ hy
        simp [hy.symm]
      · intro hp
        exact absurd (mem_univ p.1.2) hp
    rw [hy]
    by_cases had : (pathGraph n).Adj p.1.1 x
    · have hlt_iff : x < p.1.2 ↔ x ≠ p.1.2 := by
        have hpx : (p.1.1 : ℕ) < (p.1.2 : ℕ) := p.2
        rw [pathGraph_adj] at had
        constructor
        · intro h; exact h.ne
        · intro hne
          have hne' : (x : ℕ) ≠ (p.1.2 : ℕ) := fun h => hne (Fin.ext h)
          change (x : ℕ) < (p.1.2 : ℕ)
          omega
      simp [had, hlt_iff]
    · simp [had]
  have hs2 : (∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if (pathGraph n).Adj p.1.2 q.1.2 ∧ p.1.1 = q.1.1 then φ p.1.2 - φ q.1.2 else 0) =
      ∑ y : Fin n, if (pathGraph n).Adj p.1.2 y ∧ y ≠ p.1.1 then φ p.1.2 - φ y else 0 := by
    rw [sum_stairV (fun r => if (pathGraph n).Adj p.1.2 r.2 ∧ p.1.1 = r.1 then φ p.1.2 - φ r.2 else 0)]
    rw [sum_eq_single p.1.1]
    · refine sum_congr rfl fun y _ => ?_
      by_cases had : (pathGraph n).Adj p.1.2 y
      · have hlt_iff : p.1.1 < y ↔ y ≠ p.1.1 := by
          have hpx : (p.1.1 : ℕ) < (p.1.2 : ℕ) := p.2
          rw [pathGraph_adj] at had
          constructor
          · intro h; exact h.ne'
          · intro hne
            have hne' : (y : ℕ) ≠ (p.1.1 : ℕ) := fun h => hne (Fin.ext h)
            change (p.1.1 : ℕ) < (y : ℕ)
            omega
        simp [had, hlt_iff]
      · simp [had]
    · intro x _ hx
      simp [hx.symm]
    · intro hp
      exact absurd (mem_univ p.1.1) hp
  have hm1 : (∑ x : Fin n, if (pathGraph n).Adj p.1.1 x then φ p.1.1 - φ x else 0) =
      (∑ x : Fin n, if (pathGraph n).Adj p.1.1 x ∧ x ≠ p.1.2 then φ p.1.1 - φ x else 0) +
      (if (pathGraph n).Adj p.1.1 p.1.2 then φ p.1.1 - φ p.1.2 else 0) := by
    rw [← add_sum_erase Finset.univ _ (mem_univ p.1.2)]
    conv_rhs =>
      arg 1
      rw [← add_sum_erase Finset.univ _ (mem_univ p.1.2)]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    have hne : x ≠ p.1.2 := (mem_erase.mp hx).1
    simp [hne]
  have hm2 : (∑ y : Fin n, if (pathGraph n).Adj p.1.2 y then φ p.1.2 - φ y else 0) =
      (∑ y : Fin n, if (pathGraph n).Adj p.1.2 y ∧ y ≠ p.1.1 then φ p.1.2 - φ y else 0) +
      (if (pathGraph n).Adj p.1.2 p.1.1 then φ p.1.2 - φ p.1.1 else 0) := by
    rw [← add_sum_erase Finset.univ _ (mem_univ p.1.1)]
    conv_rhs =>
      arg 1
      rw [← add_sum_erase Finset.univ _ (mem_univ p.1.1)]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun y hy => ?_
    have hne : y ≠ p.1.1 := (mem_erase.mp hy).1
    simp [hne]
  rw [hsplit, hs1, hs2, hm1, hm2]
  have hsym : (pathGraph n).Adj p.1.2 p.1.1 ↔ (pathGraph n).Adj p.1.1 p.1.2 := (pathGraph n).adj_comm _ _
  by_cases had : (pathGraph n).Adj p.1.1 p.1.2
  · simp [had, hsym.mpr had]
    ring
  · simp [had, (mt hsym.mp had)]

private def EHoriz {n : ℕ} (v : {p : Fin n × Fin n // p.1 < p.2} → ℝ) : ℝ :=
  ∑ y : Fin n, ∑ x : Fin n,
    if h : (x : ℕ) + 1 < (y : ℕ) then
      (v ⟨(⟨(x : ℕ) + 1, by omega⟩, y), h⟩ - v ⟨(x, y), by change (x : ℕ) < (y : ℕ); omega⟩) ^ 2
    else 0

private def EVert {n : ℕ} (v : {p : Fin n × Fin n // p.1 < p.2} → ℝ) : ℝ :=
  ∑ x : Fin n, ∑ y : Fin n,
    if h : x < y ∧ (y : ℕ) + 1 < n then
      (v ⟨(x, ⟨(y : ℕ) + 1, h.2⟩), by
        have hxy : (x : ℕ) < (y : ℕ) := h.1
        change (x : ℕ) < (y : ℕ) + 1
        omega⟩ - v ⟨(x, y), h.1⟩) ^ 2
    else 0

private lemma staircase_quadForm (n : ℕ) (v : {p : Fin n × Fin n // p.1 < p.2} → ℝ) :
    letI := Classical.decRel (OMA.S_mo_330448.staircase n).Adj
    dotProduct v ((OMA.S_mo_330448.staircase n).lapMatrix ℝ *ᵥ v) = EHoriz v + EVert v := by
  classical
  have h1 := lapMatrix_toLinearMap₂' ℝ (OMA.S_mo_330448.staircase n) v
  rw [Matrix.toLinearMap₂'_apply'] at h1
  rw [h1]
  have hsplit : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, ∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if (OMA.S_mo_330448.staircase n).Adj p q then (v p - v q) ^ 2 else 0) =
      (∑ p : {p : Fin n × Fin n // p.1 < p.2}, ∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if p.1.2 = q.1.2 ∧ (p.1.1 : ℕ) + 1 = (q.1.1 : ℕ) then (v p - v q) ^ 2 else 0) +
      (∑ p : {p : Fin n × Fin n // p.1 < p.2}, ∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if p.1.2 = q.1.2 ∧ (q.1.1 : ℕ) + 1 = (p.1.1 : ℕ) then (v p - v q) ^ 2 else 0) +
      (∑ p : {p : Fin n × Fin n // p.1 < p.2}, ∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if p.1.1 = q.1.1 ∧ (p.1.2 : ℕ) + 1 = (q.1.2 : ℕ) then (v p - v q) ^ 2 else 0) +
      (∑ p : {p : Fin n × Fin n // p.1 < p.2}, ∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if p.1.1 = q.1.1 ∧ (q.1.2 : ℕ) + 1 = (p.1.2 : ℕ) then (v p - v q) ^ 2 else 0) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    simp only [OMA.S_mo_330448.staircase, SimpleGraph.induce_adj, SimpleGraph.boxProd_adj, pathGraph_adj]
    by_cases h1 : p.1.2 = q.1.2 ∧ (p.1.1 : ℕ) + 1 = (q.1.1 : ℕ)
    · have h2 : ¬ (p.1.2 = q.1.2 ∧ (q.1.1 : ℕ) + 1 = (p.1.1 : ℕ)) := by omega
      have h3 : ¬ (p.1.1 = q.1.1 ∧ (p.1.2 : ℕ) + 1 = (q.1.2 : ℕ)) := by
        rintro ⟨he, _⟩; exact absurd (congrArg Fin.val he) (by omega)
      have h4 : ¬ (p.1.1 = q.1.1 ∧ (q.1.2 : ℕ) + 1 = (p.1.2 : ℕ)) := by
        rintro ⟨he, _⟩; exact absurd (congrArg Fin.val he) (by omega)
      rw [if_pos (Or.inl ⟨Or.inl h1.2, h1.1⟩), if_pos h1, if_neg h2, if_neg h3, if_neg h4]
      ring
    · by_cases h2 : p.1.2 = q.1.2 ∧ (q.1.1 : ℕ) + 1 = (p.1.1 : ℕ)
      · have h3 : ¬ (p.1.1 = q.1.1 ∧ (p.1.2 : ℕ) + 1 = (q.1.2 : ℕ)) := by
          rintro ⟨he, _⟩; exact absurd (congrArg Fin.val he) (by omega)
        have h4 : ¬ (p.1.1 = q.1.1 ∧ (q.1.2 : ℕ) + 1 = (p.1.2 : ℕ)) := by
          rintro ⟨he, _⟩; exact absurd (congrArg Fin.val he) (by omega)
        rw [if_pos (Or.inl ⟨Or.inr h2.2, h2.1⟩), if_neg h1, if_pos h2, if_neg h3, if_neg h4]
        ring
      · by_cases h3 : p.1.1 = q.1.1 ∧ (p.1.2 : ℕ) + 1 = (q.1.2 : ℕ)
        · have h4 : ¬ (p.1.1 = q.1.1 ∧ (q.1.2 : ℕ) + 1 = (p.1.2 : ℕ)) := by omega
          rw [if_pos (Or.inr ⟨Or.inl h3.2, h3.1⟩), if_neg h1, if_neg h2, if_pos h3, if_neg h4]
          ring
        · by_cases h4 : p.1.1 = q.1.1 ∧ (q.1.2 : ℕ) + 1 = (p.1.2 : ℕ)
          · rw [if_pos (Or.inr ⟨Or.inr h4.2, h4.1⟩), if_neg h1, if_neg h2, if_neg h3, if_pos h4]
            ring
          · have hnot : ¬ (((p.1.1 : ℕ) + 1 = (q.1.1 : ℕ) ∨ (q.1.1 : ℕ) + 1 = (p.1.1 : ℕ)) ∧ p.1.2 = q.1.2 ∨
                ((p.1.2 : ℕ) + 1 = (q.1.2 : ℕ) ∨ (q.1.2 : ℕ) + 1 = (p.1.2 : ℕ)) ∧ p.1.1 = q.1.1) := by
              rintro (⟨h1a, h1b⟩ | ⟨h2a, h2b⟩)
              · rcases h1a with ha | ha
                · exact h1 ⟨h1b, ha⟩
                · exact h2 ⟨h1b, ha⟩
              · rcases h2a with ha | ha
                · exact h3 ⟨h2b, ha⟩
                · exact h4 ⟨h2b, ha⟩
            rw [if_neg hnot, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
            ring
  have heh : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, ∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if p.1.2 = q.1.2 ∧ (p.1.1 : ℕ) + 1 = (q.1.1 : ℕ) then (v p - v q) ^ 2 else 0) = EHoriz v := by
    let fH : Fin n × Fin n → ℝ := fun r =>
      if hr : r.1 < r.2 then ∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if r.2 = q.1.2 ∧ (r.1 : ℕ) + 1 = (q.1.1 : ℕ) then (v ⟨r, hr⟩ - v q) ^ 2 else 0 else 0
    have h_out : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, ∑ q : {p : Fin n × Fin n // p.1 < p.2},
          if p.1.2 = q.1.2 ∧ (p.1.1 : ℕ) + 1 = (q.1.1 : ℕ) then (v p - v q) ^ 2 else 0) =
        ∑ p : {p : Fin n × Fin n // p.1 < p.2}, fH p.1 := by
      refine sum_congr rfl fun p _ => ?_
      dsimp only [fH]
      rw [dif_pos p.2]
    rw [h_out, sum_stairV, sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    dsimp only [fH]
    by_cases hxy : x < y
    · rw [if_pos hxy, dif_pos hxy]
      by_cases hsucc : (x : ℕ) + 1 < (y : ℕ)
      · rw [dif_pos hsucc]
        let q0 : {p : Fin n × Fin n // p.1 < p.2} := ⟨(⟨(x : ℕ) + 1, by omega⟩, y), hsucc⟩
        rw [sum_eq_single q0]
        · rw [if_pos ⟨rfl, by simp [q0]⟩]
          ring
        · intro q _ hq
          rw [if_neg]
          rintro ⟨hyq, hxq⟩
          apply hq
          exact Subtype.ext (Prod.ext (Fin.ext (by dsimp [q0]; omega)) hyq.symm)
        · intro hmem
          exact absurd (mem_univ q0) hmem
      · rw [dif_neg hsucc, sum_eq_zero]
        intro q _
        rw [if_neg]
        rintro ⟨hyq, hxq⟩
        have hq : (q.1.1 : ℕ) < (q.1.2 : ℕ) := q.2
        have hyq' : (y : ℕ) = (q.1.2 : ℕ) := congrArg Fin.val hyq
        omega
    · rw [if_neg hxy]
      by_cases hsucc : (x : ℕ) + 1 < (y : ℕ)
      · exfalso
        have : (x : ℕ) < (y : ℕ) := by omega
        exact hxy this
      · rw [dif_neg hsucc]
  have heh2 : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, ∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if p.1.2 = q.1.2 ∧ (q.1.1 : ℕ) + 1 = (p.1.1 : ℕ) then (v p - v q) ^ 2 else 0) = EHoriz v := by
    rw [sum_comm, ← heh]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases h : p.1.2 = q.1.2 ∧ (p.1.1 : ℕ) + 1 = (q.1.1 : ℕ)
    · have h' : q.1.2 = p.1.2 ∧ (p.1.1 : ℕ) + 1 = (q.1.1 : ℕ) := ⟨h.1.symm, h.2⟩
      rw [if_pos h', if_pos h]
      ring
    · have h' : ¬ (q.1.2 = p.1.2 ∧ (p.1.1 : ℕ) + 1 = (q.1.1 : ℕ)) := fun ⟨a, b⟩ => h ⟨a.symm, b⟩
      rw [if_neg h', if_neg h]
  have hev : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, ∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if p.1.1 = q.1.1 ∧ (p.1.2 : ℕ) + 1 = (q.1.2 : ℕ) then (v p - v q) ^ 2 else 0) = EVert v := by
    let fV : Fin n × Fin n → ℝ := fun r =>
      if hr : r.1 < r.2 then ∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if r.1 = q.1.1 ∧ (r.2 : ℕ) + 1 = (q.1.2 : ℕ) then (v ⟨r, hr⟩ - v q) ^ 2 else 0 else 0
    have h_out : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, ∑ q : {p : Fin n × Fin n // p.1 < p.2},
          if p.1.1 = q.1.1 ∧ (p.1.2 : ℕ) + 1 = (q.1.2 : ℕ) then (v p - v q) ^ 2 else 0) =
        ∑ p : {p : Fin n × Fin n // p.1 < p.2}, fV p.1 := by
      refine sum_congr rfl fun p _ => ?_
      dsimp only [fV]
      rw [dif_pos p.2]
    rw [h_out, sum_stairV]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    dsimp only [fV]
    by_cases hxy : x < y
    · rw [if_pos hxy, dif_pos hxy]
      by_cases hyn : (y : ℕ) + 1 < n
      · rw [dif_pos ⟨hxy, hyn⟩]
        let q0 : {p : Fin n × Fin n // p.1 < p.2} := ⟨(x, ⟨(y : ℕ) + 1, hyn⟩), by
          have : (x : ℕ) < (y : ℕ) := hxy
          change (x : ℕ) < (y : ℕ) + 1
          omega⟩
        rw [sum_eq_single q0]
        · rw [if_pos ⟨rfl, by simp [q0]⟩]
          ring
        · intro q _ hq
          rw [if_neg]
          rintro ⟨hxq, hyq⟩
          apply hq
          exact Subtype.ext (Prod.ext hxq.symm (Fin.ext (by dsimp [q0]; omega)))
        · intro hmem
          exact absurd (mem_univ q0) hmem
      · rw [dif_neg (by rintro ⟨_, h⟩; exact hyn h), sum_eq_zero]
        intro q _
        rw [if_neg]
        rintro ⟨_, hyq⟩
        have hqn : (q.1.2 : ℕ) < n := q.1.2.isLt
        omega
    · rw [if_neg hxy, dif_neg (by rintro ⟨h, _⟩; exact hxy h)]
  have hev2 : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, ∑ q : {p : Fin n × Fin n // p.1 < p.2},
        if p.1.1 = q.1.1 ∧ (q.1.2 : ℕ) + 1 = (p.1.2 : ℕ) then (v p - v q) ^ 2 else 0) = EVert v := by
    rw [sum_comm, ← hev]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases h : p.1.1 = q.1.1 ∧ (p.1.2 : ℕ) + 1 = (q.1.2 : ℕ)
    · have h' : q.1.1 = p.1.1 ∧ (p.1.2 : ℕ) + 1 = (q.1.2 : ℕ) := ⟨h.1.symm, h.2⟩
      rw [if_pos h', if_pos h]
      ring
    · have h' : ¬ (q.1.1 = p.1.1 ∧ (p.1.2 : ℕ) + 1 = (q.1.2 : ℕ)) := fun ⟨a, b⟩ => h ⟨a.symm, b⟩
      rw [if_neg h', if_neg h]
  rw [hsplit, heh, heh2, hev, hev2]
  ring

private def rowSum {n : ℕ} (v : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (k : Fin n) : ℝ :=
  ∑ p : {p : Fin n × Fin n // p.1 < p.2}, if p.1.1 = k ∨ p.1.2 = k then v p else 0

private lemma dotProduct_lift (n : ℕ) (v : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (φ : Fin n → ℝ) :
    dotProduct v (lift n φ) = dotProduct (rowSum v) φ := by
  simp only [dotProduct, lift, mul_add, sum_add_distrib, rowSum]
  have h1 : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, v p * φ p.1.1) =
      ∑ k : Fin n, (∑ p : {p : Fin n × Fin n // p.1 < p.2}, if p.1.1 = k then v p else 0) * φ k := by
    have h_inner : ∀ p : {p : Fin n × Fin n // p.1 < p.2},
        v p * φ p.1.1 = ∑ k : Fin n, (if p.1.1 = k then v p else 0) * φ k := by
      intro p
      rw [sum_eq_single p.1.1]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hp; exact absurd (mem_univ p.1.1) hp
    simp_rw [h_inner]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
  have h2 : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, v p * φ p.1.2) =
      ∑ k : Fin n, (∑ p : {p : Fin n × Fin n // p.1 < p.2}, if p.1.2 = k then v p else 0) * φ k := by
    have h_inner : ∀ p : {p : Fin n × Fin n // p.1 < p.2},
        v p * φ p.1.2 = ∑ k : Fin n, (if p.1.2 = k then v p else 0) * φ k := by
      intro p
      rw [sum_eq_single p.1.2]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hp; exact absurd (mem_univ p.1.2) hp
    simp_rw [h_inner]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
  rw [h1, h2, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← add_mul]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h1 : p.1.1 = k
  · have h2 : p.1.2 ≠ k := by
      have hp : p.1.1 < p.1.2 := p.2
      rw [h1] at hp
      exact hp.ne'
    simp [h1, h2]
  · by_cases h2 : p.1.2 = k
    · simp [h1, h2]
    · simp [h1, h2]

private def diagExt {n : ℕ} (v : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (y : Fin n) : ℝ :=
  if h1 : 0 < (y : ℕ) then
    if h2 : (y : ℕ) + 1 < n then
      (v ⟨(⟨(y : ℕ) - 1, by omega⟩, y), by change (y : ℕ) - 1 < (y : ℕ); omega⟩ +
       v ⟨(y, ⟨(y : ℕ) + 1, h2⟩), by change (y : ℕ) < (y : ℕ) + 1; omega⟩) / 2
    else v ⟨(⟨(y : ℕ) - 1, by omega⟩, y), by change (y : ℕ) - 1 < (y : ℕ); omega⟩
  else if h2 : (y : ℕ) + 1 < n then
    v ⟨(y, ⟨(y : ℕ) + 1, h2⟩), by change (y : ℕ) < (y : ℕ) + 1; omega⟩
  else 0

private def symExt {n : ℕ} (v : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (x y : Fin n) : ℝ :=
  if h1 : x < y then v ⟨(x, y), h1⟩
  else if h2 : y < x then v ⟨(y, x), h2⟩
  else diagExt v y

private lemma symExt_col_sum {n : ℕ} (v : {p : Fin n × Fin n // p.1 < p.2} → ℝ)
    (hv : rowSum v = 0) (y : Fin n) :
    ∑ x : Fin n, symExt v x y = diagExt v y := by
  have hrow : rowSum v y = 0 := congr_fun hv y
  have hxy : (∑ x : Fin n, if x ≠ y then symExt v x y else 0) = rowSum v y := by
    let g_row : Fin n × Fin n → ℝ := fun r =>
      if r.1 = y ∨ r.2 = y then (if hr : r.1 < r.2 then v ⟨r, hr⟩ else 0) else 0
    have hrhs : rowSum v y = ∑ p : {p : Fin n × Fin n // p.1 < p.2}, g_row p.1 := by
      simp only [rowSum]
      refine sum_congr rfl fun p _ => ?_
      dsimp only [g_row]
      by_cases h : p.1.1 = y ∨ p.1.2 = y
      · rw [if_pos h, if_pos h, dif_pos p.2]
      · rw [if_neg h, if_neg h]
    rw [hrhs, sum_stairV]
    have hsplit : (∑ x : Fin n, if x ≠ y then symExt v x y else 0) =
        (∑ x : Fin n, if h : x < y then v ⟨(x, y), h⟩ else 0) +
        (∑ x : Fin n, if h : y < x then v ⟨(y, x), h⟩ else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · simp [hlt, hlt.ne, hlt.asymm, symExt]
      · simp
      · simp [hgt, hgt.ne', hgt.asymm, symExt]
    have hs1 : (∑ a : Fin n, ∑ b : Fin n, if a < b then g_row (a, b) else 0) =
        (∑ a : Fin n, if h : a < y then v ⟨(a, y), h⟩ else 0) +
        (∑ b : Fin n, if h : y < b then v ⟨(y, b), h⟩ else 0) := by
      have ha : ∀ a : Fin n, (∑ b : Fin n, if a < b then g_row (a, b) else 0) =
          (if h : a < y then v ⟨(a, y), h⟩ else 0) +
          (if a = y then ∑ b : Fin n, if h : y < b then v ⟨(y, b), h⟩ else 0 else 0) := by
        intro a
        dsimp only [g_row]
        by_cases hay : a = y
        · subst hay
          simp only [lt_self_iff_false, ↓reduceDIte, true_or, ↓reduceIte, zero_add]
          refine sum_congr rfl fun b _ => ?_
          by_cases h : a < b <;> simp [h]
        · simp only [hay, false_or, ↓reduceIte, add_zero]
          rw [sum_eq_single y]
          · by_cases h : a < y <;> simp [h]
          · intro b _ hb
            simp [hb]
          · intro hm
            exact absurd (mem_univ y) hm
      simp only [ha, sum_add_distrib]
      congr 1
      rw [sum_eq_single y]
      · simp
      · intro a _ ha'; simp [ha']
      · intro hm; exact absurd (mem_univ y) hm
    rw [hsplit, hs1]
  rw [← add_sum_erase Finset.univ _ (mem_univ y)]
  have hdiag : symExt v y y = diagExt v y := by simp [symExt]
  have hrest : ∑ x ∈ Finset.univ.erase y, symExt v x y =
      ∑ x : Fin n, if x ≠ y then symExt v x y else 0 := by
    conv_rhs => rw [← add_sum_erase Finset.univ _ (mem_univ y)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    refine sum_congr rfl fun x hx => ?_
    simp [(mem_erase.mp hx).1]
  rw [hdiag, hrest, hxy, hrow, add_zero]

private lemma diag_bound_horiz (n : ℕ) (hn : 3 ≤ n)
    (v : {p : Fin n × Fin n // p.1 < p.2} → ℝ) :
    (∑ y : Fin n, if h : 0 < (y : ℕ) ∧ (y : ℕ) + 1 < n then
      (v ⟨(y, ⟨(y : ℕ) + 1, h.2⟩), by change (y : ℕ) < (y : ℕ) + 1; omega⟩ -
       v ⟨(⟨(y : ℕ) - 1, by omega⟩, ⟨(y : ℕ) + 1, h.2⟩), by change (y : ℕ) - 1 < (y : ℕ) + 1; omega⟩) ^ 2 else 0) ≤ EHoriz v := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [EHoriz]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have h0 : 0 ≤ ∑ x : Fin (m + 1), if h : (x : ℕ) + 1 < ((0 : Fin (m + 1)) : ℕ) then
        (v ⟨(⟨(x : ℕ) + 1, by omega⟩, 0), h⟩ - v ⟨(x, 0), by
          have hz : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
          change (x : ℕ) < ((0 : Fin (m + 1)) : ℕ); omega⟩) ^ 2 else 0 :=
      sum_nonneg fun x _ => by split_ifs <;> positivity
    have hlast_neg : ¬ (0 < ((Fin.last m : Fin (m + 1)) : ℕ) ∧ ((Fin.last m : Fin (m + 1)) : ℕ) + 1 < m + 1) := by
      have hv := Fin.val_last m
      omega
    rw [dif_neg hlast_neg, add_zero]
    refine le_add_of_nonneg_of_le h0 (sum_le_sum fun i _ => ?_)
    by_cases hi0 : 0 < (i : ℕ)
    · have hin : ((i.castSucc : Fin (m + 1)) : ℕ) + 1 < m + 1 := Nat.add_lt_add_right i.isLt 1
      rw [dif_pos ⟨hi0, hin⟩]
      let xm : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
      have hlt : (xm : ℕ) + 1 < (i.succ : ℕ) := by
        change (i : ℕ) - 1 + 1 < (i : ℕ) + 1
        omega
      have hle := single_le_sum (f := fun x : Fin (m + 1) =>
          if h : (x : ℕ) + 1 < (i.succ : ℕ) then
            (v ⟨(⟨(x : ℕ) + 1, by omega⟩, i.succ), h⟩ - v ⟨(x, i.succ), by change (x : ℕ) < (i.succ : ℕ); omega⟩) ^ 2
          else 0) (fun x _ => by split_ifs <;> positivity) (mem_univ xm)
      rw [dif_pos hlt] at hle
      have hx1 : (⟨(xm : ℕ) + 1, by omega⟩ : Fin (m + 1)) = i.castSucc :=
        Fin.ext (by change (i : ℕ) - 1 + 1 = (i : ℕ); omega)
      have hy1 : (⟨((i.castSucc : Fin (m + 1)) : ℕ) + 1, hin⟩ : Fin (m + 1)) = i.succ := Fin.ext (by simp)
      have hxm_cast : (⟨((i.castSucc : Fin (m + 1)) : ℕ) - 1, by omega⟩ : Fin (m + 1)) = xm :=
        Fin.ext (by change (i : ℕ) - 1 = (i : ℕ) - 1; rfl)
      have heq1 := stairV_val_congr v (rfl : i.castSucc = i.castSucc) hy1
        (by change (i.castSucc : ℕ) < (⟨(i.castSucc : ℕ) + 1, hin⟩ : Fin (m + 1)).1; simp only [Fin.val_castSucc]; omega)
        (by change (i.castSucc : ℕ) < (i.succ : ℕ); simp)
      have heq2 := stairV_val_congr v hxm_cast hy1
        (by change (⟨((i.castSucc : Fin (m + 1)) : ℕ) - 1, by omega⟩ : Fin (m + 1)).1 <
          (⟨(i.castSucc : ℕ) + 1, hin⟩ : Fin (m + 1)).1; simp only [Fin.val_castSucc]; omega)
        (by change (xm : ℕ) < (i.succ : ℕ); change (i : ℕ) - 1 < (i : ℕ) + 1; omega)
      have heq3 := stairV_val_congr v hx1 (rfl : i.succ = i.succ)
        hlt (by change (i.castSucc : ℕ) < (i.succ : ℕ); simp)
      rw [heq1, heq2]
      rw [heq3] at hle
      exact hle
    · rw [dif_neg (by rintro ⟨h, _⟩; exact hi0 h)]
      exact sum_nonneg fun x _ => by split_ifs <;> positivity

private lemma diag_bound_vert (n : ℕ) (hn : 3 ≤ n)
    (v : {p : Fin n × Fin n // p.1 < p.2} → ℝ) :
    (∑ y : Fin n, if h : 0 < (y : ℕ) ∧ (y : ℕ) + 1 < n then
      (v ⟨(⟨(y : ℕ) - 1, by omega⟩, ⟨(y : ℕ) + 1, h.2⟩), by change (y : ℕ) - 1 < (y : ℕ) + 1; omega⟩ -
       v ⟨(⟨(y : ℕ) - 1, by omega⟩, y), by change (y : ℕ) - 1 < (y : ℕ); omega⟩) ^ 2 else 0) ≤ EVert v := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [EVert]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0_neg : ¬ (0 < ((0 : Fin (m + 1)) : ℕ) ∧ ((0 : Fin (m + 1)) : ℕ) + 1 < m + 1) := by
      simp
    have hlast : 0 ≤ ∑ y : Fin (m + 1),
        if h : Fin.last m < y ∧ (y : ℕ) + 1 < m + 1 then
          (v ⟨(Fin.last m, ⟨(y : ℕ) + 1, h.2⟩), by have := h.1; change (Fin.last m : ℕ) < (y : ℕ) + 1; omega⟩ -
           v ⟨(Fin.last m, y), h.1⟩) ^ 2 else 0 :=
      sum_nonneg fun y _ => by split_ifs <;> positivity
    rw [dif_neg h0_neg, zero_add]
    refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_) hlast
    by_cases hin : (i.succ : ℕ) + 1 < m + 1
    · rw [dif_pos ⟨Nat.zero_lt_succ _, hin⟩]
      have hlt : i.castSucc < i.succ := by change (i : ℕ) < (i : ℕ) + 1; omega
      have hle := single_le_sum (f := fun y : Fin (m + 1) =>
          if h : i.castSucc < y ∧ (y : ℕ) + 1 < m + 1 then
            (v ⟨(i.castSucc, ⟨(y : ℕ) + 1, h.2⟩), by have := h.1; change (i.castSucc : ℕ) < (y : ℕ) + 1; omega⟩ -
             v ⟨(i.castSucc, y), h.1⟩) ^ 2 else 0)
          (fun y _ => by split_ifs <;> positivity) (mem_univ i.succ)
      rw [dif_pos ⟨hlt, hin⟩] at hle
      have hxm_eq : (⟨(i.succ : ℕ) - 1, by omega⟩ : Fin (m + 1)) = i.castSucc := Fin.ext (by simp)
      have heq1 := stairV_val_congr v hxm_eq (rfl : ⟨(i.succ : ℕ) + 1, hin⟩ = ⟨(i.succ : ℕ) + 1, hin⟩)
        (by change (i.succ : ℕ) - 1 < (i.succ : ℕ) + 1; omega)
        (by change (i.castSucc : ℕ) < (i.succ : ℕ) + 1; simp)
      have heq2 := stairV_val_congr v hxm_eq (rfl : i.succ = i.succ)
        (by change (i.succ : ℕ) - 1 < (i.succ : ℕ); omega) hlt
      rw [heq1, heq2]
      exact hle
    · rw [dif_neg (by rintro ⟨_, h⟩; exact hin h)]
      exact sum_nonneg fun y _ => by split_ifs <;> positivity

private lemma symExt_diag_term_ub (n : ℕ) (hn : 3 ≤ n)
    (v : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (y : Fin n) :
    (∑ x : Fin n, if h : (x : ℕ) + 1 < n ∧ ((x : ℕ) + 1 = (y : ℕ) ∨ (x : ℕ) = (y : ℕ)) then
      (symExt v ⟨(x : ℕ) + 1, h.1⟩ y - symExt v x y) ^ 2 else 0) ≤
    if h : 0 < (y : ℕ) ∧ (y : ℕ) + 1 < n then
      (v ⟨(y, ⟨(y : ℕ) + 1, h.2⟩), by change (y : ℕ) < (y : ℕ) + 1; omega⟩ -
       v ⟨(⟨(y : ℕ) - 1, by omega⟩, ⟨(y : ℕ) + 1, h.2⟩), by change (y : ℕ) - 1 < (y : ℕ) + 1; omega⟩) ^ 2 +
      (v ⟨(⟨(y : ℕ) - 1, by omega⟩, ⟨(y : ℕ) + 1, h.2⟩), by change (y : ℕ) - 1 < (y : ℕ) + 1; omega⟩ -
       v ⟨(⟨(y : ℕ) - 1, by omega⟩, y), by change (y : ℕ) - 1 < (y : ℕ); omega⟩) ^ 2
    else 0 := by
  by_cases hy0 : 0 < (y : ℕ)
  · by_cases hyn : (y : ℕ) + 1 < n
    · rw [dif_pos ⟨hy0, hyn⟩]
      let xm : Fin n := ⟨(y : ℕ) - 1, by omega⟩
      have hxm_ne : xm ≠ y := Fin.ext_iff.not.mpr (by dsimp [xm]; omega)
      rw [← add_sum_erase Finset.univ _ (mem_univ y)]
      rw [← add_sum_erase (Finset.univ.erase y) _ (mem_erase.mpr ⟨hxm_ne, mem_univ xm⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase y).erase xm,
          (if h : (x : ℕ) + 1 < n ∧ ((x : ℕ) + 1 = (y : ℕ) ∨ (x : ℕ) = (y : ℕ)) then
            (symExt v ⟨(x : ℕ) + 1, h.1⟩ y - symExt v x y) ^ 2 else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have hx1 : x ≠ xm := (mem_erase.mp hx).1
        have hx2 : x ≠ y := (mem_erase.mp (mem_erase.mp hx).2).1
        rw [dif_neg]
        rintro ⟨_, heq | heq⟩
        · exact hx1 (Fin.ext (by dsimp [xm]; omega))
        · exact hx2 (Fin.ext heq)
      rw [hrest, add_zero]
      have hy_term : (if h : (y : ℕ) + 1 < n ∧ ((y : ℕ) + 1 = (y : ℕ) ∨ (y : ℕ) = (y : ℕ)) then
            (symExt v ⟨(y : ℕ) + 1, h.1⟩ y - symExt v y y) ^ 2 else 0) =
          (v ⟨(y, ⟨(y : ℕ) + 1, hyn⟩), by change (y : ℕ) < (y : ℕ) + 1; omega⟩ - diagExt v y) ^ 2 := by
        rw [dif_pos ⟨hyn, Or.inr rfl⟩]
        have hlt : y < (⟨(y : ℕ) + 1, hyn⟩ : Fin n) := by change (y : ℕ) < (y : ℕ) + 1; omega
        have hnlt : ¬ (⟨(y : ℕ) + 1, hyn⟩ : Fin n) < y := hlt.asymm
        simp [symExt, hlt, hnlt]
      have hxm_term : (if h : (xm : ℕ) + 1 < n ∧ ((xm : ℕ) + 1 = (y : ℕ) ∨ (xm : ℕ) = (y : ℕ)) then
            (symExt v ⟨(xm : ℕ) + 1, h.1⟩ y - symExt v xm y) ^ 2 else 0) =
          (diagExt v y - v ⟨(xm, y), by change (xm : ℕ) < (y : ℕ); dsimp [xm]; omega⟩) ^ 2 := by
        have hxmn : (xm : ℕ) + 1 < n := by dsimp [xm]; omega
        have hxm_eq : (xm : ℕ) + 1 = (y : ℕ) := by dsimp [xm]; omega
        rw [dif_pos ⟨hxmn, Or.inl hxm_eq⟩]
        have hxy_eq : (⟨(xm : ℕ) + 1, hxmn⟩ : Fin n) = y := Fin.ext hxm_eq
        have hlt : xm < y := by change (xm : ℕ) < (y : ℕ); dsimp [xm]; omega
        simp [symExt, hxy_eq, hlt]
      rw [hy_term, hxm_term]
      have hd_eq : diagExt v y =
          (v ⟨(xm, y), by change (xm : ℕ) < (y : ℕ); dsimp [xm]; omega⟩ +
           v ⟨(y, ⟨(y : ℕ) + 1, hyn⟩), by change (y : ℕ) < (y : ℕ) + 1; omega⟩) / 2 := by
        simp [diagExt, hy0, hyn, xm]
      rw [hd_eq]
      have hineq : ∀ a b m : ℝ, (b - (a + b) / 2) ^ 2 + ((a + b) / 2 - a) ^ 2 ≤ (b - m) ^ 2 + (m - a) ^ 2 := by
        intro a b m
        have : (b - m) ^ 2 + (m - a) ^ 2 - ((b - (a + b) / 2) ^ 2 + ((a + b) / 2 - a) ^ 2) =
            2 * (m - (a + b) / 2) ^ 2 := by ring
        nlinarith [sq_nonneg (m - (a + b) / 2)]
      exact hineq _ _ _
    · rw [dif_neg (by rintro ⟨_, h⟩; exact hyn h)]
      let xm : Fin n := ⟨(y : ℕ) - 1, by omega⟩
      rw [sum_eq_single xm]
      · have hxmn : (xm : ℕ) + 1 < n := by dsimp [xm]; omega
        have hxm_eq : (xm : ℕ) + 1 = (y : ℕ) := by dsimp [xm]; omega
        rw [dif_pos ⟨hxmn, Or.inl hxm_eq⟩]
        have hxy_eq : (⟨(xm : ℕ) + 1, hxmn⟩ : Fin n) = y := Fin.ext hxm_eq
        have hlt : xm < y := by change (xm : ℕ) < (y : ℕ); dsimp [xm]; omega
        have hd_eq : diagExt v y = v ⟨(xm, y), hlt⟩ := by simp [diagExt, hy0, hyn, xm]
        simp [symExt, hxy_eq, hlt, hd_eq]
      · intro x _ hxm
        rw [dif_neg]
        rintro ⟨_, heq | heq⟩
        · exact hxm (Fin.ext (by dsimp [xm]; omega))
        · omega
      · intro hm; exact absurd (mem_univ xm) hm
  · rw [dif_neg (by rintro ⟨h, _⟩; exact hy0 h)]
    have hyn : (y : ℕ) + 1 < n := by omega
    rw [sum_eq_single y]
    · rw [dif_pos ⟨hyn, Or.inr rfl⟩]
      have hlt : y < (⟨(y : ℕ) + 1, hyn⟩ : Fin n) := by change (y : ℕ) < (y : ℕ) + 1; omega
      have hnlt : ¬ (⟨(y : ℕ) + 1, hyn⟩ : Fin n) < y := hlt.asymm
      have hd_eq : diagExt v y = v ⟨(y, ⟨(y : ℕ) + 1, hyn⟩), hlt⟩ := by simp [diagExt, hy0, hyn]
      simp [symExt, hlt, hnlt, hd_eq]
    · intro x _ hxy
      rw [dif_neg]
      rintro ⟨_, heq | heq⟩
      · omega
      · exact hxy (Fin.ext heq)
    · intro hm; exact absurd (mem_univ y) hm

private lemma staircase_perp_poincare (n : ℕ) (hn : 3 ≤ n)
    (v : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (hv : rowSum v = 0) :
    letI := Classical.decRel (OMA.S_mo_330448.staircase n).Adj
    eigValP n 1 * dotProduct v v ≤
      dotProduct v ((OMA.S_mo_330448.staircase n).lapMatrix ℝ *ᵥ v) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hcol_lb : ∀ y : Fin n,
      eigValP n 1 * (∑ x : Fin n, if x ≠ y then symExt v x y ^ 2 else 0) ≤
        ∑ x : Fin n, if h : (x : ℕ) + 1 < n then (symExt v ⟨(x : ℕ) + 1, h⟩ y - symExt v x y) ^ 2 else 0 := by
    intro y
    let u : Fin n → ℝ := fun x => symExt v x y - diagExt v y / (n : ℝ)
    have hu_sum : ∑ x : Fin n, u x = 0 := by
      simp only [u, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [symExt_col_sum v hv y]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
      ring
    have hpoinc := pathGraph_poincare n hn1 u hu_sum
    have hquad_eq : dotProduct u ((pathGraph n).lapMatrix ℝ *ᵥ u) =
        ∑ x : Fin n, if h : (x : ℕ) + 1 < n then (symExt v ⟨(x : ℕ) + 1, h⟩ y - symExt v x y) ^ 2 else 0 := by
      rw [pathGraph_quadForm]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with h
      · simp only [u]
        ring
      · rfl
    have hnorm_ge : ∑ x : Fin n, (if x ≠ y then symExt v x y ^ 2 else 0) ≤ dotProduct u u := by
      have hsub : dotProduct u u = (∑ x : Fin n, symExt v x y ^ 2) - diagExt v y ^ 2 / (n : ℝ) := by
        simp only [dotProduct, u]
        have hexp : ∀ x : Fin n, (symExt v x y - diagExt v y / (n : ℝ)) * (symExt v x y - diagExt v y / (n : ℝ)) =
            symExt v x y ^ 2 - 2 * (diagExt v y / (n : ℝ)) * symExt v x y + (diagExt v y / (n : ℝ)) ^ 2 := by
          intro x; ring
        simp only [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [symExt_col_sum v hv y]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
        ring
      rw [hsub]
      conv_rhs => rw [← add_sum_erase Finset.univ _ (mem_univ y)]
      have hdiag : symExt v y y ^ 2 = diagExt v y ^ 2 := by simp [symExt]
      have hrest : ∑ x ∈ Finset.univ.erase y, symExt v x y ^ 2 =
          ∑ x : Fin n, if x ≠ y then symExt v x y ^ 2 else 0 := by
        conv_rhs => rw [← add_sum_erase Finset.univ _ (mem_univ y)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        refine sum_congr rfl fun x hx => ?_
        simp [(mem_erase.mp hx).1]
      rw [hdiag, hrest]
      have h1n : diagExt v y ^ 2 / (n : ℝ) ≤ diagExt v y ^ 2 := by
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        exact div_le_self (sq_nonneg _) hn_ge1
      linarith
    have heig_nn : 0 ≤ eigValP n 1 := by
      simp only [eigValP]
      positivity
    calc
      eigValP n 1 * (∑ x : Fin n, if x ≠ y then symExt v x y ^ 2 else 0)
          ≤ eigValP n 1 * dotProduct u u := mul_le_mul_of_nonneg_left hnorm_ge heig_nn
      _ ≤ dotProduct u ((pathGraph n).lapMatrix ℝ *ᵥ u) := hpoinc
      _ = ∑ x : Fin n, if h : (x : ℕ) + 1 < n then (symExt v ⟨(x : ℕ) + 1, h⟩ y - symExt v x y) ^ 2 else 0 := hquad_eq
  have hrhs_eq : (∑ y : Fin n, ∑ x : Fin n, if x ≠ y then symExt v x y ^ 2 else 0) = 2 * dotProduct v v := by
    have hsplit : (∑ y : Fin n, ∑ x : Fin n, if x ≠ y then symExt v x y ^ 2 else 0) =
        (∑ y : Fin n, ∑ x : Fin n, if h : x < y then v ⟨(x, y), h⟩ ^ 2 else 0) +
        (∑ y : Fin n, ∑ x : Fin n, if h : y < x then v ⟨(y, x), h⟩ ^ 2 else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · simp [hlt, hlt.ne, hlt.asymm, symExt]
      · simp
      · simp [hgt, hgt.ne', hgt.asymm, symExt]
    have h1 : (∑ y : Fin n, ∑ x : Fin n, if h : x < y then v ⟨(x, y), h⟩ ^ 2 else 0) = dotProduct v v := by
      rw [sum_comm]
      let fs : Fin n × Fin n → ℝ := fun r => if h : r.1 < r.2 then v ⟨r, h⟩ ^ 2 else 0
      have hst := sum_stairV fs
      have hst2 : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, fs p.1) = dotProduct v v := by
        simp only [dotProduct, fs]
        refine sum_congr rfl fun p _ => ?_
        rw [dif_pos p.2]
        ring
      rw [← hst2, hst]
      dsimp only [fs]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      split_ifs <;> rfl
    have h2 : (∑ y : Fin n, ∑ x : Fin n, if h : y < x then v ⟨(y, x), h⟩ ^ 2 else 0) = dotProduct v v := by
      let fs : Fin n × Fin n → ℝ := fun r => if h : r.1 < r.2 then v ⟨r, h⟩ ^ 2 else 0
      have hst := sum_stairV fs
      have hst2 : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, fs p.1) = dotProduct v v := by
        simp only [dotProduct, fs]
        refine sum_congr rfl fun p _ => ?_
        rw [dif_pos p.2]
        ring
      rw [← hst2, hst]
      dsimp only [fs]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      split_ifs <;> rfl
    rw [hsplit, h1, h2]
    ring
  have hlhs_ub : (∑ y : Fin n, ∑ x : Fin n, if h : (x : ℕ) + 1 < n then (symExt v ⟨(x : ℕ) + 1, h⟩ y - symExt v x y) ^ 2 else 0) ≤
      2 * (EHoriz v + EVert v) := by
    have hsplit : (∑ y : Fin n, ∑ x : Fin n, if h : (x : ℕ) + 1 < n then (symExt v ⟨(x : ℕ) + 1, h⟩ y - symExt v x y) ^ 2 else 0) =
        (∑ y : Fin n, ∑ x : Fin n, if h : (x : ℕ) + 1 < (y : ℕ) then
          (v ⟨(⟨(x : ℕ) + 1, by omega⟩, y), h⟩ - v ⟨(x, y), by change (x : ℕ) < (y : ℕ); omega⟩) ^ 2 else 0) +
        (∑ y : Fin n, ∑ x : Fin n, if h : (y : ℕ) < (x : ℕ) ∧ (x : ℕ) + 1 < n then
          (v ⟨(y, ⟨(x : ℕ) + 1, h.2⟩), by change (y : ℕ) < (x : ℕ) + 1; omega⟩ - v ⟨(y, x), h.1⟩) ^ 2 else 0) +
        (∑ y : Fin n, ∑ x : Fin n, if h : (x : ℕ) + 1 < n ∧ ((x : ℕ) + 1 = (y : ℕ) ∨ (x : ℕ) = (y : ℕ)) then
          (symExt v ⟨(x : ℕ) + 1, h.1⟩ y - symExt v x y) ^ 2 else 0) := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      by_cases hxn : (x : ℕ) + 1 < n
      · rw [dif_pos hxn]
        by_cases h1 : (x : ℕ) + 1 < (y : ℕ)
        · have h2 : ¬ ((y : ℕ) < (x : ℕ) ∧ (x : ℕ) + 1 < n) := by omega
          have h3 : ¬ ((x : ℕ) + 1 < n ∧ ((x : ℕ) + 1 = (y : ℕ) ∨ (x : ℕ) = (y : ℕ))) := by omega
          rw [dif_pos h1, dif_neg h2, dif_neg h3, add_zero, add_zero]
          have hlt1 : (⟨(x : ℕ) + 1, hxn⟩ : Fin n) < y := h1
          have hlt2 : x < y := by change (x : ℕ) < (y : ℕ); omega
          simp [symExt, hlt1, hlt2]
        · by_cases h2 : (y : ℕ) < (x : ℕ)
          · have h2' : (y : ℕ) < (x : ℕ) ∧ (x : ℕ) + 1 < n := ⟨h2, hxn⟩
            have h3 : ¬ ((x : ℕ) + 1 < n ∧ ((x : ℕ) + 1 = (y : ℕ) ∨ (x : ℕ) = (y : ℕ))) := by omega
            rw [dif_neg h1, dif_pos h2', dif_neg h3, zero_add, add_zero]
            have hlt1 : y < (⟨(x : ℕ) + 1, hxn⟩ : Fin n) := by change (y : ℕ) < (x : ℕ) + 1; omega
            have hlt2 : y < x := h2
            have hn1 : ¬ (⟨(x : ℕ) + 1, hxn⟩ : Fin n) < y := hlt1.asymm
            have hn2 : ¬ x < y := hlt2.asymm
            simp [symExt, hlt1, hlt2, hn1, hn2]
          · have h3 : (x : ℕ) + 1 < n ∧ ((x : ℕ) + 1 = (y : ℕ) ∨ (x : ℕ) = (y : ℕ)) := ⟨hxn, by omega⟩
            rw [dif_neg h1, dif_neg (by rintro ⟨ha, _⟩; exact h2 ha), dif_pos h3]
            ring
      · rw [dif_neg hxn, dif_neg (by omega), dif_neg (by rintro ⟨_, ha⟩; exact hxn ha),
            dif_neg (by rintro ⟨ha, _⟩; exact hxn ha)]
        ring
    have hE1 : (∑ y : Fin n, ∑ x : Fin n, if h : (x : ℕ) + 1 < (y : ℕ) then
          (v ⟨(⟨(x : ℕ) + 1, by omega⟩, y), h⟩ - v ⟨(x, y), by change (x : ℕ) < (y : ℕ); omega⟩) ^ 2 else 0) = EHoriz v := rfl
    have hE2 : (∑ y : Fin n, ∑ x : Fin n, if h : (y : ℕ) < (x : ℕ) ∧ (x : ℕ) + 1 < n then
          (v ⟨(y, ⟨(x : ℕ) + 1, h.2⟩), by change (y : ℕ) < (x : ℕ) + 1; omega⟩ - v ⟨(y, x), h.1⟩) ^ 2 else 0) = EVert v := rfl
    have hdiag_sum : (∑ y : Fin n, ∑ x : Fin n, if h : (x : ℕ) + 1 < n ∧ ((x : ℕ) + 1 = (y : ℕ) ∨ (x : ℕ) = (y : ℕ)) then
          (symExt v ⟨(x : ℕ) + 1, h.1⟩ y - symExt v x y) ^ 2 else 0) ≤ EHoriz v + EVert v := by
      have hsum_terms := sum_le_sum fun y (_ : y ∈ Finset.univ) => symExt_diag_term_ub n hn v y
      have hsplit2 : (∑ y : Fin n, if h : 0 < (y : ℕ) ∧ (y : ℕ) + 1 < n then
            (v ⟨(y, ⟨(y : ℕ) + 1, h.2⟩), by change (y : ℕ) < (y : ℕ) + 1; omega⟩ -
             v ⟨(⟨(y : ℕ) - 1, by omega⟩, ⟨(y : ℕ) + 1, h.2⟩), by change (y : ℕ) - 1 < (y : ℕ) + 1; omega⟩) ^ 2 +
            (v ⟨(⟨(y : ℕ) - 1, by omega⟩, ⟨(y : ℕ) + 1, h.2⟩), by change (y : ℕ) - 1 < (y : ℕ) + 1; omega⟩ -
             v ⟨(⟨(y : ℕ) - 1, by omega⟩, y), by change (y : ℕ) - 1 < (y : ℕ); omega⟩) ^ 2
          else 0) =
          (∑ y : Fin n, if h : 0 < (y : ℕ) ∧ (y : ℕ) + 1 < n then
            (v ⟨(y, ⟨(y : ℕ) + 1, h.2⟩), by change (y : ℕ) < (y : ℕ) + 1; omega⟩ -
             v ⟨(⟨(y : ℕ) - 1, by omega⟩, ⟨(y : ℕ) + 1, h.2⟩), by change (y : ℕ) - 1 < (y : ℕ) + 1; omega⟩) ^ 2 else 0) +
          (∑ y : Fin n, if h : 0 < (y : ℕ) ∧ (y : ℕ) + 1 < n then
            (v ⟨(⟨(y : ℕ) - 1, by omega⟩, ⟨(y : ℕ) + 1, h.2⟩), by change (y : ℕ) - 1 < (y : ℕ) + 1; omega⟩ -
             v ⟨(⟨(y : ℕ) - 1, by omega⟩, y), by change (y : ℕ) - 1 < (y : ℕ); omega⟩) ^ 2 else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      exact le_trans hsum_terms (by rw [hsplit2]; exact add_le_add (diag_bound_horiz n hn v) (diag_bound_vert n hn v))
    rw [hsplit, hE1, hE2]
    linarith
  have hsum_ineq := sum_le_sum fun y (_ : y ∈ Finset.univ) => hcol_lb y
  rw [← mul_sum, hrhs_eq] at hsum_ineq
  have hcomb := le_trans hsum_ineq hlhs_ub
  rw [staircase_quadForm]
  linarith

end

end OMA.P_mo_330448

open Matrix SimpleGraph Finset

theorem OMA.solution : type_of% @OMA.S_mo_330448.main := by
  classical
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgoal : (4 * Real.sin (Real.pi / (2 * (n : ℝ))) ^ 2) = OMA.P_mo_330448.eigValP n 1 := by
    simp [OMA.P_mo_330448.eigValP]
  rw [hgoal]
  constructor
  · refine ⟨?_, OMA.P_mo_330448.lift n (OMA.P_mo_330448.eigVecP n 1), ?_, ?_⟩
    · simp only [OMA.P_mo_330448.eigValP, Nat.cast_one, one_mul]
      have hpos : 0 < Real.sin (Real.pi / (2 * (n : ℝ))) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · positivity
        · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [Real.pi_pos]
      positivity
    · intro h0
      let p0 : {p : Fin n × Fin n // p.1 < p.2} := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; omega⟩
      have hp0 := congr_fun h0 p0
      simp only [OMA.P_mo_330448.lift, p0, Pi.zero_apply] at hp0
      have h1 : 0 < Real.cos (Real.pi * (1 / 2 : ℝ) / (n : ℝ)) := by
        apply Real.cos_pos_of_mem_Ioo
        constructor
        · have : 0 ≤ Real.pi * (1 / 2 : ℝ) / (n : ℝ) := by positivity
          linarith [Real.pi_pos]
        · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          rw [div_lt_iff₀ hn0]
          nlinarith [Real.pi_pos]
      have h2 : 0 ≤ Real.cos (Real.pi * ((1 : ℝ) + 1 / 2) / (n : ℝ)) := by
        apply Real.cos_nonneg_of_mem_Icc
        constructor
        · have : 0 ≤ Real.pi * ((1 : ℝ) + 1 / 2) / (n : ℝ) := by positivity
          linarith [Real.pi_pos]
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos]
      simp only [OMA.P_mo_330448.eigVecP, Nat.cast_one, one_mul, Nat.cast_zero, zero_add] at hp0
      linarith
    · rw [OMA.P_mo_330448.staircase_intertwine, OMA.P_mo_330448.pathGraph_eigVec_spec n hn1 1]
      ext p
      simp [OMA.P_mo_330448.lift]
      ring
  · rintro t ⟨ht0, v, hv0, hv_eig⟩
    by_cases hw : OMA.P_mo_330448.rowSum v = 0
    · have hpoinc := OMA.P_mo_330448.staircase_perp_poincare n hn v hw
      rw [hv_eig, dotProduct_smul, smul_eq_mul] at hpoinc
      have hpos := OMA.P_mo_330448.dotProduct_self_pos hv0
      exact le_of_mul_le_mul_right hpoinc hpos
    · have hw_eig : (pathGraph n).lapMatrix ℝ *ᵥ OMA.P_mo_330448.rowSum v = t • OMA.P_mo_330448.rowSum v := by
        ext k
        let e : Fin n → ℝ := fun i => if i = k then 1 else 0
        have hL : dotProduct ((pathGraph n).lapMatrix ℝ *ᵥ OMA.P_mo_330448.rowSum v) e =
            dotProduct (t • OMA.P_mo_330448.rowSum v) e := by
          calc
            dotProduct ((pathGraph n).lapMatrix ℝ *ᵥ OMA.P_mo_330448.rowSum v) e
                = dotProduct (OMA.P_mo_330448.rowSum v) ((pathGraph n).lapMatrix ℝ *ᵥ e) :=
                  OMA.P_mo_330448.lapMatrix_dotProduct_comm (pathGraph n) _ _
            _ = dotProduct v (OMA.P_mo_330448.lift n ((pathGraph n).lapMatrix ℝ *ᵥ e)) :=
                  (OMA.P_mo_330448.dotProduct_lift n v _).symm
            _ = dotProduct v ((OMA.S_mo_330448.staircase n).lapMatrix ℝ *ᵥ OMA.P_mo_330448.lift n e) := by
                  rw [OMA.P_mo_330448.staircase_intertwine]
            _ = dotProduct ((OMA.S_mo_330448.staircase n).lapMatrix ℝ *ᵥ v) (OMA.P_mo_330448.lift n e) :=
                  (OMA.P_mo_330448.lapMatrix_dotProduct_comm (OMA.S_mo_330448.staircase n) _ _).symm
            _ = dotProduct (t • v) (OMA.P_mo_330448.lift n e) := by rw [hv_eig]
            _ = t * dotProduct v (OMA.P_mo_330448.lift n e) := by rw [smul_dotProduct, smul_eq_mul]
            _ = t * dotProduct (OMA.P_mo_330448.rowSum v) e := by rw [OMA.P_mo_330448.dotProduct_lift]
            _ = dotProduct (t • OMA.P_mo_330448.rowSum v) e := by rw [smul_dotProduct, smul_eq_mul]
        simpa [dotProduct, e] using hL
      have hw_sum : ∑ k : Fin n, OMA.P_mo_330448.rowSum v k = 0 := by
        have h1 : (∑ k : Fin n, OMA.P_mo_330448.rowSum v k) = dotProduct (OMA.P_mo_330448.rowSum v) (fun _ => 1) := by
          simp [dotProduct]
        rw [h1, ← OMA.P_mo_330448.dotProduct_lift]
        have hlift1 : OMA.P_mo_330448.lift n (fun _ => (1 : ℝ)) = (2 : ℕ) • (fun _ => (1 : ℝ)) := by
          ext p
          simp [OMA.P_mo_330448.lift]
          norm_num
        rw [hlift1, dotProduct_smul, nsmul_eq_mul]
        have h0 : t * dotProduct v (fun _ => 1) = 0 := by
          calc
            t * dotProduct v (fun _ => 1) = dotProduct (t • v) (fun _ => 1) := by rw [smul_dotProduct, smul_eq_mul]
            _ = dotProduct ((OMA.S_mo_330448.staircase n).lapMatrix ℝ *ᵥ v) (fun _ => 1) := by rw [hv_eig]
            _ = dotProduct v ((OMA.S_mo_330448.staircase n).lapMatrix ℝ *ᵥ fun _ => 1) :=
                  OMA.P_mo_330448.lapMatrix_dotProduct_comm (OMA.S_mo_330448.staircase n) _ _
            _ = 0 := by rw [lapMatrix_mulVec_const_eq_zero, dotProduct_zero]
        have hdv : dotProduct v (fun _ => 1) = 0 := (mul_eq_zero.mp h0).resolve_left ht0
        rw [hdv, mul_zero]
      have hpoinc := OMA.P_mo_330448.pathGraph_poincare n hn1 (OMA.P_mo_330448.rowSum v) hw_sum
      rw [hw_eig, dotProduct_smul, smul_eq_mul] at hpoinc
      have hpos := OMA.P_mo_330448.dotProduct_self_pos hw
      exact le_of_mul_le_mul_right hpoinc hpos
