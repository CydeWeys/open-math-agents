import OMAStatements.S_mo_282720

open scoped Matrix Matrix.Norms.L2Operator

namespace OMA.P_mo_282720

private noncomputable def w (r : ℝ) (k l : ℕ) : ℝ :=
  (1 + |(k : ℝ) - (l : ℝ)|) ^ (-r)

private lemma w_pos (r : ℝ) (k l : ℕ) : 0 < w r k l := by
  unfold w
  positivity

private lemma w_nonneg (r : ℝ) (k l : ℕ) : 0 ≤ w r k l :=
  (w_pos r k l).le

private lemma w_symm (r : ℝ) (k l : ℕ) : w r k l = w r l k := by
  simp [w, abs_sub_comm]

private lemma w_self (r : ℝ) (k : ℕ) : w r k k = 1 := by
  simp [w]

private lemma w_split {r : ℝ} (hr : 0 ≤ r) (k j l : ℕ) :
    w r k j ≤ 2 ^ r * w r k l ∨ w r j l ≤ 2 ^ r * w r k l := by
  have htri : |(k : ℝ) - (l : ℝ)| ≤ |(k : ℝ) - (j : ℝ)| + |(j : ℝ) - (l : ℝ)| := by
    simpa [sub_eq_add_neg, add_assoc] using abs_add_le ((k : ℝ) - j) ((j : ℝ) - l)
  have htwo : |(k : ℝ) - (l : ℝ)| / 2 ≤ |(k : ℝ) - (j : ℝ)| ∨
      |(k : ℝ) - (l : ℝ)| / 2 ≤ |(j : ℝ) - (l : ℝ)| := by
    by_contra! h
    linarith
  have hhalf : ∀ a b : ℝ, 0 ≤ a → a / 2 ≤ b →
      (1 + b) ^ (-r) ≤ 2 ^ r * (1 + a) ^ (-r) := by
    intro a b ha hab
    have h1 : (1 + a) / 2 ≤ 1 + b := by linarith
    have hpos1 : 0 < (1 + a) / 2 := by positivity
    have hle := Real.rpow_le_rpow_of_nonpos hpos1 h1 (neg_nonpos.mpr hr)
    rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), neg_neg] at hle
    simpa [mul_comm] using hle
  rcases htwo with h | h
  · left; exact hhalf _ _ (abs_nonneg _) h
  · right; exact hhalf _ _ (abs_nonneg _) h

private lemma rpow_step_bound {r : ℝ} (hr : 1 < r) {d : ℕ} (hd : 1 ≤ d) :
    (1 + (d : ℝ)) ^ (-r) ≤
      (r - 1)⁻¹ * ((d : ℝ) ^ (-(r - 1)) - ((d + 1 : ℕ) : ℝ) ^ (-(r - 1))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (d : ℝ) < ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn (fun x : ℝ => x ^ (-(r - 1))) (Set.Icc d ((d + 1 : ℕ) : ℝ)) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x (-(r - 1)) (Or.inl (lt_of_lt_of_le hd_pos hx.1).ne')).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo (d : ℝ) ((d + 1 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ => x ^ (-(r - 1))) (-(r - 1) * x ^ (-r)) x := by
    intro x hx
    have hx_ne : x ≠ 0 := (lt_trans hd_pos hx.1).ne'
    simpa [show -(r - 1) - 1 = -r by ring] using
      Real.hasDerivAt_rpow_const (p := -(r - 1)) (Or.inl hx_ne)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (-(r - 1)))
    (fun x => -(r - 1) * x ^ (-r)) hd1 hcont hderiv
  have hden : ((d + 1 : ℕ) : ℝ) - d = 1 := by push_cast; ring
  rw [hden, div_one] at hslope
  have hc_pos : 0 < c := lt_trans hd_pos hc.1
  have hc_le : c ≤ 1 + (d : ℝ) := by push_cast at hc; linarith [hc.2]
  have hrpow : (1 + (d : ℝ)) ^ (-r) ≤ c ^ (-r) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc_le (by linarith)
  have hr1 : 0 < r - 1 := by linarith
  have heq : (d : ℝ) ^ (-(r - 1)) - ((d + 1 : ℕ) : ℝ) ^ (-(r - 1)) = (r - 1) * c ^ (-r) := by
    linarith
  rw [heq, inv_mul_cancel_left₀ hr1.ne']
  exact hrpow

private lemma sum_Ico_w_le {r : ℝ} (hr : 1 < r) {L : ℕ} (hL : 1 ≤ L) (M : ℕ) :
    ∑ d ∈ Finset.Ico L M, (1 + (d : ℝ)) ^ (-r) ≤ (r - 1)⁻¹ * (L : ℝ) ^ (-(r - 1)) := by
  have hr1 : 0 < r - 1 := by linarith
  have haux : ∀ k : ℕ, ∑ d ∈ Finset.Ico L (L + k), (1 + (d : ℝ)) ^ (-r) ≤
      (r - 1)⁻¹ * ((L : ℝ) ^ (-(r - 1)) - ((L + k : ℕ) : ℝ) ^ (-(r - 1))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show L + (k + 1) = L + k + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      have hstep := rpow_step_bound hr (d := L + k) (by omega)
      push_cast at hstep ih ⊢
      linarith
  by_cases hLM : M ≤ L
  · rw [Finset.Ico_eq_empty_of_le hLM, Finset.sum_empty]
    positivity
  · have hspec := haux (M - L)
    rw [show L + (M - L) = M by omega] at hspec
    have hnonneg : 0 ≤ (M : ℝ) ^ (-(r - 1)) := by positivity
    calc
      ∑ d ∈ Finset.Ico L M, (1 + (d : ℝ)) ^ (-r)
          ≤ (r - 1)⁻¹ * ((L : ℝ) ^ (-(r - 1)) - (M : ℝ) ^ (-(r - 1))) := hspec
      _ ≤ (r - 1)⁻¹ * (L : ℝ) ^ (-(r - 1)) := by
        gcongr; linarith

private lemma sum_fin_w_tail_le {r : ℝ} (hr : 1 < r) {n L : ℕ} (hL : 1 ≤ L) (k : Fin n) :
    ∑ j : Fin n, (if L ≤ Int.natAbs ((k : ℤ) - j) then w r k.1 j.1 else 0) ≤
      (2 / (r - 1)) * (L : ℝ) ^ (-(r - 1)) := by
  have hsplit : ∀ j : Fin n,
      (if L ≤ Int.natAbs ((k : ℤ) - j) then w r k.1 j.1 else 0) ≤
        (if j.1 + L ≤ k.1 then w r k.1 j.1 else 0) +
          (if k.1 + L ≤ j.1 then w r k.1 j.1 else 0) := by
    intro j
    by_cases h : L ≤ Int.natAbs ((k : ℤ) - j)
    · have hjk : j.1 + L ≤ k.1 ∨ k.1 + L ≤ j.1 := by omega
      rcases hjk with h1 | h2
      · simp [h, h1, ite_nonneg (w_nonneg r k.1 j.1) le_rfl]
      · simp [h, h2, ite_nonneg (w_nonneg r k.1 j.1) le_rfl]
    · simp [h, add_nonneg (ite_nonneg (w_nonneg r k.1 j.1) le_rfl)
        (ite_nonneg (w_nonneg r k.1 j.1) le_rfl)]
  have h1 : (∑ j : Fin n, if j.1 + L ≤ k.1 then w r k.1 j.1 else 0) ≤
      (r - 1)⁻¹ * (L : ℝ) ^ (-(r - 1)) := by
    rw [← Finset.sum_filter]
    let s1 := Finset.univ.filter fun j : Fin n => j.1 + L ≤ k.1
    have hinj : Set.InjOn (fun j : Fin n => k.1 - j.1) s1 := by
      intro j₁ hj₁ j₂ hj₂ h
      dsimp only at h
      simp only [s1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      exact Fin.ext (by omega)
    have hrewrite : ∑ j ∈ s1, w r k.1 j.1 = ∑ j ∈ s1, (1 + ((k.1 - j.1 : ℕ) : ℝ)) ^ (-r) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hcast : |(k.1 : ℝ) - (j.1 : ℝ)| = ((k.1 - j.1 : ℕ) : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))), Nat.cast_sub (by omega)]
      simp [w, hcast]
    rw [hrewrite, ← Finset.sum_image (f := fun d : ℕ => (1 + (d : ℝ)) ^ (-r)) hinj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_)
      (fun d _ _ => by positivity)).trans (sum_Ico_w_le hr hL (n + 1))
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_Ico]
    omega
  have h2 : (∑ j : Fin n, if k.1 + L ≤ j.1 then w r k.1 j.1 else 0) ≤
      (r - 1)⁻¹ * (L : ℝ) ^ (-(r - 1)) := by
    rw [← Finset.sum_filter]
    let s2 := Finset.univ.filter fun j : Fin n => k.1 + L ≤ j.1
    have hinj : Set.InjOn (fun j : Fin n => j.1 - k.1) s2 := by
      intro j₁ hj₁ j₂ hj₂ h
      dsimp only at h
      simp only [s2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      exact Fin.ext (by omega)
    have hrewrite : ∑ j ∈ s2, w r k.1 j.1 = ∑ j ∈ s2, (1 + ((j.1 - k.1 : ℕ) : ℝ)) ^ (-r) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hcast : |(k.1 : ℝ) - (j.1 : ℝ)| = ((j.1 - k.1 : ℕ) : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))),
          Nat.cast_sub (by omega)]
      simp [w, hcast]
    rw [hrewrite, ← Finset.sum_image (f := fun d : ℕ => (1 + (d : ℝ)) ^ (-r)) hinj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_)
      (fun d _ _ => by positivity)).trans (sum_Ico_w_le hr hL (n + 1))
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_Ico]
    omega
  calc
    ∑ j : Fin n, (if L ≤ Int.natAbs ((k : ℤ) - j) then w r k.1 j.1 else 0)
        ≤ ∑ j : Fin n, ((if j.1 + L ≤ k.1 then w r k.1 j.1 else 0) +
            (if k.1 + L ≤ j.1 then w r k.1 j.1 else 0)) := Finset.sum_le_sum fun j _ => hsplit j
    _ = (∑ j : Fin n, if j.1 + L ≤ k.1 then w r k.1 j.1 else 0) +
          (∑ j : Fin n, if k.1 + L ≤ j.1 then w r k.1 j.1 else 0) := Finset.sum_add_distrib
    _ ≤ (r - 1)⁻¹ * (L : ℝ) ^ (-(r - 1)) + (r - 1)⁻¹ * (L : ℝ) ^ (-(r - 1)) := add_le_add h1 h2
    _ = (2 / (r - 1)) * (L : ℝ) ^ (-(r - 1)) := by ring

private lemma sum_fin_w_le {r : ℝ} (hr : 1 < r) {n : ℕ} (k : Fin n) :
    ∑ j : Fin n, w r k.1 j.1 ≤ 1 + 2 / (r - 1) := by
  have hsplit : ∑ j : Fin n, w r k.1 j.1 =
      w r k.1 k.1 + ∑ j ∈ Finset.univ.erase k, w r k.1 j.1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => w r k.1 j.1) (Finset.mem_univ k)]
  rw [hsplit, w_self]
  have htail : ∑ j ∈ Finset.univ.erase k, w r k.1 j.1 ≤
      ∑ j : Fin n, (if 1 ≤ Int.natAbs ((k : ℤ) - j) then w r k.1 j.1 else 0) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => w_nonneg r k.1 j.1)
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hbound := sum_fin_w_tail_le hr (n := n) (L := 1) le_rfl k
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hbound
  linarith

private lemma row_sq_sum_le {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    ∑ j : Fin n, ‖X k j‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  have hcol : ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (l : Fin n),
      ∑ i : Fin n, ‖Y i l‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
    intro Y l
    let e : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Pi.single l (1 : ℂ))
    have he : ‖e‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp [e, Pi.single_apply, apply_ite norm]
    have hmv := Matrix.l2_opNorm_mulVec Y e
    rw [he, mul_one] at hmv
    have hsq := sq_le_sq' (by linarith [norm_nonneg ((EuclideanSpace.equiv (Fin n) ℂ).symm (Y *ᵥ e)), norm_nonneg Y]) hmv
    have hnorm : ‖(EuclideanSpace.equiv (Fin n) ℂ).symm (Y *ᵥ e)‖ ^ 2 = ∑ i : Fin n, ‖Y i l‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [e]
    linarith
  have hrow : ∑ j : Fin n, ‖X k j‖ ^ 2 = ∑ j : Fin n, ‖Xᴴ j k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.conjTranspose_apply]
  rw [hrow]
  simpa [Matrix.l2_opNorm_conjTranspose] using hcol Xᴴ k

private lemma col_sq_sum_le {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (l : Fin n) :
    ∑ i : Fin n, ‖X i l‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  have h := row_sq_sum_le Xᴴ l
  rw [Matrix.l2_opNorm_conjTranspose] at h
  simpa [Matrix.conjTranspose_apply] using h

private lemma entry_norm_le_opNorm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (k l : Fin n) :
    ‖X k l‖ ≤ ‖X‖ := by
  have h1 : ‖X k l‖ ^ 2 ≤ ∑ j : Fin n, ‖X k j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖X k j‖) (Finset.mem_univ l)
  have h2 := h1.trans (row_sq_sum_le X k)
  have hsqrt := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

private def HasDecay {n : ℕ} (r : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) (M : ℝ) : Prop :=
  ∀ k l : Fin n, ‖X k l‖ ≤ M * w r k.1 l.1

private def SchurBound {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (S : ℝ) : Prop :=
  (∀ k : Fin n, ∑ j : Fin n, ‖X k j‖ ≤ S) ∧ (∀ l : Fin n, ∑ i : Fin n, ‖X i l‖ ≤ S)

private lemma hasDecay_mul {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {X Y : Matrix (Fin n) (Fin n) ℂ} {M₁ S₁ M₂ S₂ : ℝ}
    (hMX : HasDecay r X M₁) (hSX : SchurBound X S₁)
    (hMY : HasDecay r Y M₂) (hSY : SchurBound Y S₂)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    HasDecay r (X * Y) (2 ^ r * (M₁ * S₂ + M₂ * S₁)) := by
  intro k l
  calc
    ‖(X * Y) k l‖ = ‖∑ j : Fin n, X k j * Y j l‖ := by simp [Matrix.mul_apply]
    _ ≤ ∑ j : Fin n, ‖X k j‖ * ‖Y j l‖ := by
      refine (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun j _ => (norm_mul _ _).le
    _ ≤ ∑ j : Fin n, (2 ^ r * M₁ * w r k.1 l.1 * ‖Y j l‖ +
          ‖X k j‖ * (2 ^ r * M₂ * w r k.1 l.1)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases w_split hr k.1 j.1 l.1 with hkj | hjl
      · have hterm : ‖X k j‖ * ‖Y j l‖ ≤ 2 ^ r * M₁ * w r k.1 l.1 * ‖Y j l‖ := by
          gcongr
          calc
            ‖X k j‖ ≤ M₁ * w r k.1 j.1 := hMX k j
            _ ≤ M₁ * (2 ^ r * w r k.1 l.1) := by gcongr
            _ = 2 ^ r * M₁ * w r k.1 l.1 := by ring
        have hnonneg : 0 ≤ ‖X k j‖ * (2 ^ r * M₂ * w r k.1 l.1) := by
          have := w_nonneg r k.1 l.1
          positivity
        linarith
      · have hterm : ‖X k j‖ * ‖Y j l‖ ≤ ‖X k j‖ * (2 ^ r * M₂ * w r k.1 l.1) := by
          gcongr
          calc
            ‖Y j l‖ ≤ M₂ * w r j.1 l.1 := hMY j l
            _ ≤ M₂ * (2 ^ r * w r k.1 l.1) := by gcongr
            _ = 2 ^ r * M₂ * w r k.1 l.1 := by ring
        have hnonneg : 0 ≤ 2 ^ r * M₁ * w r k.1 l.1 * ‖Y j l‖ := by
          have := w_nonneg r k.1 l.1
          positivity
        linarith
    _ = 2 ^ r * M₁ * w r k.1 l.1 * (∑ j : Fin n, ‖Y j l‖) +
          (∑ j : Fin n, ‖X k j‖) * (2 ^ r * M₂ * w r k.1 l.1) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 2 ^ r * M₁ * w r k.1 l.1 * S₂ + S₁ * (2 ^ r * M₂ * w r k.1 l.1) := by
      have hw := w_nonneg r k.1 l.1
      have h2r : 0 ≤ (2 : ℝ) ^ r := by positivity
      gcongr
      · exact hSY.2 l
      · exact hSX.1 k
    _ = 2 ^ r * (M₁ * S₂ + M₂ * S₁) * w r k.1 l.1 := by ring

private lemma schurBound_mul {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ} {S₁ S₂ : ℝ}
    (hSX : SchurBound X S₁) (hSY : SchurBound Y S₂) (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂) :
    SchurBound (X * Y) (S₁ * S₂) := by
  refine ⟨fun k => ?_, fun l => ?_⟩
  · calc
      ∑ j : Fin n, ‖(X * Y) k j‖
          ≤ ∑ j : Fin n, ∑ u : Fin n, ‖X k u‖ * ‖Y u j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => (norm_mul _ _).le)
      _ = ∑ u : Fin n, ‖X k u‖ * ∑ j : Fin n, ‖Y u j‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
      _ ≤ ∑ u : Fin n, ‖X k u‖ * S₂ := by
        refine Finset.sum_le_sum fun u _ => by gcongr; exact hSY.1 u
      _ = (∑ u : Fin n, ‖X k u‖) * S₂ := by rw [Finset.sum_mul]
      _ ≤ S₁ * S₂ := by gcongr; exact hSX.1 k
  · calc
      ∑ i : Fin n, ‖(X * Y) i l‖
          ≤ ∑ i : Fin n, ∑ u : Fin n, ‖X i u‖ * ‖Y u l‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => (norm_mul _ _).le)
      _ = ∑ u : Fin n, (∑ i : Fin n, ‖X i u‖) * ‖Y u l‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_mul]
      _ ≤ ∑ u : Fin n, S₁ * ‖Y u l‖ := by
        refine Finset.sum_le_sum fun u _ => by gcongr; exact hSX.2 u
      _ = S₁ * ∑ u : Fin n, ‖Y u l‖ := by rw [← Finset.mul_sum]
      _ ≤ S₁ * S₂ := by gcongr; exact hSY.2 l

private lemma schurBound_of_hasDecay {n : ℕ} {r : ℝ} (hr : 1 < r)
    {X : Matrix (Fin n) (Fin n) ℂ} {M : ℝ} (hMX : HasDecay r X M) (hM : 0 ≤ M) :
    SchurBound X (M * (1 + 2 / (r - 1))) := by
  refine ⟨fun k => ?_, fun l => ?_⟩
  · calc
      ∑ j : Fin n, ‖X k j‖ ≤ ∑ j : Fin n, M * w r k.1 j.1 :=
        Finset.sum_le_sum fun j _ => hMX k j
      _ = M * ∑ j : Fin n, w r k.1 j.1 := by rw [← Finset.mul_sum]
      _ ≤ M * (1 + 2 / (r - 1)) := by gcongr; exact sum_fin_w_le hr k
  · calc
      ∑ i : Fin n, ‖X i l‖ ≤ ∑ i : Fin n, M * w r i.1 l.1 :=
        Finset.sum_le_sum fun i _ => hMX i l
      _ = M * ∑ i : Fin n, w r l.1 i.1 := by
        rw [← Finset.mul_sum]
        refine congrArg (M * ·) (Finset.sum_congr rfl fun i _ => w_symm r i.1 l.1)
      _ ≤ M * (1 + 2 / (r - 1)) := by gcongr; exact sum_fin_w_le hr l

private lemma schurBound_of_hasDecay_and_opNorm {n : ℕ} {r : ℝ} (hr : 1 < r)
    {X : Matrix (Fin n) (Fin n) ℂ} {M δ : ℝ}
    (hMX : HasDecay r X M) (hOp : ‖X‖ ≤ δ) (hM : 1 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    SchurBound X ((2 + 2 / (r - 1)) * M ^ (1 / (2 * r - 1)) * δ ^ (1 - 1 / (2 * r - 1))) := by
  set θ : ℝ := 1 / (2 * r - 1)
  have h2r1 : 0 < 2 * r - 1 := by linarith
  have hrmh : 0 < r - 1 / 2 := by linarith
  have hθ_pos : 0 < θ := div_pos zero_lt_one h2r1
  have hθ_lt : θ < 1 := by rw [div_lt_one h2r1]; linarith
  have hR1 : 1 ≤ M / δ := (one_le_div hδ0).mpr (hδ1.trans hM)
  let x : ℝ := (M / δ) ^ (1 / (r - 1 / 2))
  have hx1 : 1 ≤ x := Real.one_le_rpow hR1 (by positivity)
  let L : ℕ := Nat.ceil x
  have hL1 : 1 ≤ L := Nat.one_le_cast.mp (hx1.trans (Nat.le_ceil x))
  have hLx_ge : x ≤ (L : ℝ) := Nat.le_ceil x
  have hLx_le : (L : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hx1)
    linarith
  have hx_sq : x ^ (1 / 2 : ℝ) = (M / δ) ^ θ := by
    dsimp [x, θ]
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    field_simp
  have hx_tail : x ^ (-(r - 1)) = (M / δ) ^ (-(1 - θ)) := by
    dsimp [x, θ]
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    have h1 : 1 - 1 / (2 * r - 1) = (2 * r - 2) / (2 * r - 1) := by
      field_simp [h2r1.ne']; ring
    have h2 : 1 / (r - 1 / 2) = 2 / (2 * r - 1) := by
      field_simp [h2r1.ne', hrmh.ne']
    rw [h1, h2]
    ring
  have htail_eq : M * (M / δ) ^ (-(1 - θ)) = M ^ θ * δ ^ (1 - θ) := by
    have hMpos : 0 < M := by positivity
    calc
      M * (M / δ) ^ (-(1 - θ)) = M * (M ^ (-(1 - θ)) / δ ^ (-(1 - θ))) := by
        rw [Real.div_rpow (by positivity) hδ0.le]
      _ = (M * M ^ (-(1 - θ))) * δ ^ (1 - θ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hδ0.le, neg_neg]; ring
      _ = (M ^ (1 : ℝ) * M ^ (-(1 - θ))) * δ ^ (1 - θ) := by
        nth_rw 1 [← Real.rpow_one M]
      _ = M ^ (1 + -(1 - θ)) * δ ^ (1 - θ) := by rw [← Real.rpow_add hMpos]
      _ = M ^ θ * δ ^ (1 - θ) := by ring_nf
  have hmain_eq : (M / δ) ^ θ * δ = M ^ θ * δ ^ (1 - θ) := by
    rw [Real.div_rpow (by positivity) hδ0.le]
    have hδ_pow : δ ^ (1 : ℝ) * δ ^ (-θ) = δ ^ (1 + -θ) := (Real.rpow_add hδ0 _ _).symm
    rw [Real.rpow_one] at hδ_pow
    calc
      M ^ θ / δ ^ θ * δ = M ^ θ * (δ * δ ^ (-θ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hδ0.le]; ring
      _ = M ^ θ * δ ^ (1 + -θ) := by rw [hδ_pow]
      _ = M ^ θ * δ ^ (1 - θ) := by ring_nf
  have hbound : ∀ (Y : Matrix (Fin n) (Fin n) ℂ),
      HasDecay r Y M → ‖Y‖ ≤ δ →
      ∀ k : Fin n, ∑ j : Fin n, ‖Y k j‖ ≤
        (2 + 2 / (r - 1)) * M ^ θ * δ ^ (1 - θ) := by
    intro Y hMY hOpY k
    let s : Finset (Fin n) := Finset.univ.filter fun j => Int.natAbs ((k : ℤ) - j) < L
    have hcard : s.card ≤ 2 * L := by
      have hinj : ∀ j ∈ s, j.1 ∈ Finset.Ico (k.1 + 1 - L) (k.1 + L) := by
        intro j hj
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_Ico]
        omega
      have hcard_le : s.card ≤ (Finset.Ico (k.1 + 1 - L) (k.1 + L)).card := by
        calc
          s.card = (s.image Fin.val).card := (Finset.card_image_of_injective s Fin.val_injective).symm
          _ ≤ (Finset.Ico (k.1 + 1 - L) (k.1 + L)).card := Finset.card_le_card (Finset.image_subset_iff.mpr hinj)
      rw [Nat.card_Ico] at hcard_le
      omega
    have hhead : ∑ j ∈ s, ‖Y k j‖ ≤ 2 * M ^ θ * δ ^ (1 - θ) := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun j => ‖Y k j‖)
      have hsq_sum : ∑ j ∈ s, ‖Y k j‖ ^ 2 ≤ δ ^ 2 := by
        calc
          ∑ j ∈ s, ‖Y k j‖ ^ 2 ≤ ∑ j : Fin n, ‖Y k j‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
          _ ≤ ‖Y‖ ^ 2 := row_sq_sum_le Y k
          _ ≤ δ ^ 2 := by gcongr
      have hsq_bound : (∑ j ∈ s, ‖Y k j‖) ^ 2 ≤ (2 * (L : ℝ)) * δ ^ 2 := by
        calc
          (∑ j ∈ s, ‖Y k j‖) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, ‖Y k j‖ ^ 2 := hcs
          _ ≤ ((2 * L : ℕ) : ℝ) * δ ^ 2 := by gcongr
          _ = (2 * (L : ℝ)) * δ ^ 2 := by push_cast; ring
      have hsqrt := Real.sqrt_le_sqrt hsq_bound
      rw [Real.sqrt_sq (Finset.sum_nonneg fun j _ => norm_nonneg _),
        Real.sqrt_mul (by positivity), Real.sqrt_sq hδ0.le] at hsqrt
      have hLsqrt : Real.sqrt (2 * (L : ℝ)) ≤ 2 * (M / δ) ^ θ := by
        calc
          Real.sqrt (2 * (L : ℝ)) ≤ Real.sqrt (4 * x) :=
            Real.sqrt_le_sqrt (by linarith)
          _ = 2 * Real.sqrt x := by
            rw [Real.sqrt_mul (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
          _ = 2 * x ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
          _ = 2 * (M / δ) ^ θ := by rw [hx_sq]
      calc
        ∑ j ∈ s, ‖Y k j‖ ≤ Real.sqrt (2 * (L : ℝ)) * δ := hsqrt
        _ ≤ (2 * (M / δ) ^ θ) * δ := by gcongr
        _ = 2 * M ^ θ * δ ^ (1 - θ) := by rw [mul_assoc, hmain_eq]; ring
    have htail : ∑ j ∈ Finset.univ \ s, ‖Y k j‖ ≤ (2 / (r - 1)) * M ^ θ * δ ^ (1 - θ) := by
      have hsum_le : ∑ j ∈ Finset.univ \ s, ‖Y k j‖ ≤
          M * ∑ j : Fin n, (if L ≤ Int.natAbs ((k : ℤ) - j) then w r k.1 j.1 else 0) := by
        rw [Finset.mul_sum]
        simp_rw [mul_ite, mul_zero]
        have : ∑ j ∈ Finset.univ \ s, ‖Y k j‖ ≤
            ∑ j ∈ Finset.univ \ s, (if L ≤ Int.natAbs ((k : ℤ) - j) then M * w r k.1 j.1 else 0) := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, s, Finset.mem_filter,
            not_lt] at hj
          simp only [hj, ↓reduceIte]
          exact hMY k j
        refine this.trans (Finset.sum_le_univ_sum_of_nonneg fun j => ?_)
        split_ifs
        · exact mul_nonneg (by positivity) (w_nonneg r k.1 j.1)
        · exact le_rfl
      have hft := sum_fin_w_tail_le hr (n := n) hL1 k
      have hLr : (L : ℝ) ^ (-(r - 1)) ≤ x ^ (-(r - 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hLx_ge (by linarith)
      calc
        ∑ j ∈ Finset.univ \ s, ‖Y k j‖
            ≤ M * ((2 / (r - 1)) * (L : ℝ) ^ (-(r - 1))) := by
          exact hsum_le.trans (mul_le_mul_of_nonneg_left hft (by positivity))
        _ ≤ M * ((2 / (r - 1)) * x ^ (-(r - 1))) := by gcongr
        _ = (2 / (r - 1)) * (M * (M / δ) ^ (-(1 - θ))) := by rw [hx_tail]; ring
        _ = (2 / (r - 1)) * M ^ θ * δ ^ (1 - θ) := by rw [htail_eq]; ring
    have hsplit_sum : ∑ j : Fin n, ‖Y k j‖ = ∑ j ∈ s, ‖Y k j‖ + ∑ j ∈ Finset.univ \ s, ‖Y k j‖ := by
      rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ s), add_sub_cancel]
    linarith
  refine ⟨hbound X hMX hOp, fun l => ?_⟩
  have hXH : HasDecay r (Xᴴ) M := fun i j => by
    simpa [Matrix.conjTranspose_apply, w_symm] using hMX j i
  have hOpH : ‖Xᴴ‖ ≤ δ := by simpa [Matrix.l2_opNorm_conjTranspose] using hOp
  have hcol := hbound (Xᴴ) hXH hOpH l
  simpa [Matrix.conjTranspose_apply] using hcol

private noncomputable def Mhat (r C b₁ : ℝ) : ℕ → ℝ
  | 0 => 1 + C
  | k + 1 =>
    let θ := 1 / (2 * r - 1)
    let Ar := 2 + 2 / (r - 1)
    let Sk := Ar * (Mhat r C b₁ k) ^ θ * (b₁ ^ (1 - θ)) ^ (2 ^ k)
    max 1 (2 ^ (r + 1) * Mhat r C b₁ k * Sk)

private lemma Mhat_ge_one {r C b₁ : ℝ} (hC : 0 < C) (k : ℕ) : 1 ≤ Mhat r C b₁ k := by
  cases k with
  | zero => simp [Mhat]; linarith
  | succ k => simp [Mhat]

private lemma Mhat_eventual_eq_one {r C b₁ : ℝ} (hr : 1 < r) (hC : 0 < C)
    (hb0 : 0 < b₁) (hb1 : b₁ < 1) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → Mhat r C b₁ k = 1 := by
  let θ : ℝ := 1 / (2 * r - 1)
  have h2r1 : 0 < 2 * r - 1 := by linarith
  have hθ_pos : 0 < θ := div_pos zero_lt_one h2r1
  have hθ_lt : θ < 1 := by rw [div_lt_one h2r1]; linarith
  let Ar : ℝ := 2 + 2 / (r - 1)
  have hAr : 1 ≤ Ar := by
    have : 0 < 2 / (r - 1) := div_pos zero_lt_two (by linarith)
    linarith
  let Br : ℝ := 2 ^ (r + 1) * Ar
  have hBr : 1 ≤ Br := by
    have : 1 ≤ (2 : ℝ) ^ (r + 1) := Real.one_le_rpow one_le_two (by linarith)
    exact one_le_mul_of_one_le_of_one_le this hAr
  let β : ℝ := b₁ ^ (1 - θ)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hb0 _
  have hβ_lt : β < 1 := Real.rpow_lt_one hb0.le hb1 (by linarith)
  let c : ℝ := Real.log Br
  have hc : 0 ≤ c := Real.log_nonneg hBr
  let η : ℝ := -Real.log β
  have hη : 0 < η := neg_pos.mpr (Real.log_neg hβ_pos hβ_lt)
  let α : ℝ := 1 + θ
  have hα1 : 1 < α := by linarith
  have hα2 : α < 2 := by linarith
  let z : ℕ → ℝ := fun k => Real.log (Mhat r C b₁ k)
  have hz_nonneg : ∀ k, 0 ≤ z k := fun k => Real.log_nonneg (Mhat_ge_one hC k)
  have hz_step : ∀ k, z (k + 1) ≤ max 0 (c + α * z k - (2 : ℝ) ^ k * η) := by
    intro k
    have hMk : 0 < Mhat r C b₁ k := lt_of_lt_of_le zero_lt_one (Mhat_ge_one hC k)
    have hprod_pos : 0 < Br * (Mhat r C b₁ k) ^ α * β ^ (2 ^ k) := by positivity
    have hEq : 2 ^ (r + 1) * Mhat r C b₁ k *
        (Ar * (Mhat r C b₁ k) ^ θ * (b₁ ^ (1 - θ)) ^ (2 ^ k)) =
        Br * (Mhat r C b₁ k) ^ α * β ^ (2 ^ k) := by
      have hpowM : Mhat r C b₁ k * (Mhat r C b₁ k) ^ θ = (Mhat r C b₁ k) ^ α := by
        dsimp [α]
        rw [Real.rpow_add hMk, Real.rpow_one]
      rw [← hpowM]
      dsimp [Br, β]
      ring
    have hlog_prod : Real.log (Br * (Mhat r C b₁ k) ^ α * β ^ (2 ^ k)) =
        c + α * z k - (2 : ℝ) ^ k * η := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hMk, Real.log_pow]
      dsimp [c, z, η]
      push_cast
      ring
    dsimp [z, Mhat]
    rw [hEq]
    by_cases hle : 1 ≤ Br * (Mhat r C b₁ k) ^ α * β ^ (2 ^ k)
    · rw [max_eq_right hle, hlog_prod]
      exact le_max_right _ _
    · rw [max_eq_left (le_of_not_ge hle), Real.log_one]
      exact le_max_left _ _
  have hz_bound : ∀ k, z k ≤ (z 0 + c / θ) * α ^ k - c / θ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, mul_one, add_sub_cancel_right, le_refl]
    | succ k ih =>
      have h1 : c + α * z k - (2 : ℝ) ^ k * η ≤ c + α * z k := by
        have : 0 ≤ (2 : ℝ) ^ k * η := by positivity
        linarith
      have h2 : c + α * z k ≤ (z 0 + c / θ) * α ^ (k + 1) - c / θ := by
        have h3 : α * z k ≤ α * ((z 0 + c / θ) * α ^ k - c / θ) := by gcongr
        calc
          c + α * z k ≤ c + α * ((z 0 + c / θ) * α ^ k - c / θ) := by gcongr
          _ = (z 0 + c / θ) * α ^ (k + 1) - c / θ := by
            rw [pow_succ']
            have hαθ : α = 1 + θ := rfl
            rw [hαθ]
            field_simp [hθ_pos.ne']
            ring
      have h3 : 0 ≤ (z 0 + c / θ) * α ^ (k + 1) - c / θ := by
        have hpow1 : 1 ≤ α ^ (k + 1) := one_le_pow₀ hα1.le
        have hcz : 0 ≤ z 0 := hz_nonneg 0
        have hcθ : 0 ≤ c / θ := div_nonneg hc hθ_pos.le
        nlinarith
      exact (hz_step k).trans (max_le h3 (h1.trans h2))
  let C0 : ℝ := z 0 + c / θ
  have hC0 : 0 ≤ C0 := add_nonneg (hz_nonneg 0) (div_nonneg hc hθ_pos.le)
  have htend : Filter.Tendsto (fun k : ℕ => (α / 2) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by rw [div_lt_one zero_lt_two]; exact hα2)
  have htend2 : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have h1 := (htend.const_mul (C0 * α)).add (htend2.const_mul c)
  simp only [mul_zero, add_zero] at h1
  obtain ⟨k1, hk1⟩ := Filter.eventually_atTop.mp (h1.eventually (Iio_mem_nhds hη))
  refine ⟨k1 + 1, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : k1 ≤ m := by omega
  have hlt := hk1 m hm
  have h2m : 0 < (2 : ℝ) ^ m := by positivity
  have hineq : c + α * z m - (2 : ℝ) ^ m * η ≤ 0 := by
    have hzm : α * z m ≤ C0 * α * α ^ m := by
      have hzm0 : z m ≤ C0 * α ^ m := (hz_bound m).trans (sub_le_self _ (div_nonneg hc hθ_pos.le))
      have := mul_le_mul_of_nonneg_left hzm0 (by positivity : 0 ≤ α)
      linarith [show α * (C0 * α ^ m) = C0 * α * α ^ m by ring]
    have hdiv : c * (1 / 2 : ℝ) ^ m + C0 * α * (α / 2) ^ m < η := by linarith
    have hmul : (c * (1 / 2 : ℝ) ^ m + C0 * α * (α / 2) ^ m) * (2 : ℝ) ^ m ≤ η * (2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hdiv.le h2m.le
    have hsimp : (c * (1 / 2 : ℝ) ^ m + C0 * α * (α / 2) ^ m) * (2 : ℝ) ^ m =
        c + C0 * α * α ^ m := by
      have h12 : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      have ha2 : (α / 2) ^ m * (2 : ℝ) ^ m = α ^ m := by rw [← mul_pow, div_mul_cancel₀ _ two_ne_zero]
      calc
        (c * (1 / 2 : ℝ) ^ m + C0 * α * (α / 2) ^ m) * (2 : ℝ) ^ m
            = c * ((1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m) + C0 * α * ((α / 2) ^ m * (2 : ℝ) ^ m) := by ring
        _ = c + C0 * α * α ^ m := by rw [h12, ha2, mul_one]
    linarith
  have hz0 : z (m + 1) ≤ 0 := (hz_step m).trans (max_le le_rfl hineq)
  have hzeq : z (m + 1) = 0 := le_antisymm hz0 (hz_nonneg (m + 1))
  exact (Real.log_eq_zero.mp hzeq).elim
    (fun h => absurd h (lt_of_lt_of_le zero_lt_one (Mhat_ge_one (r := r) (b₁ := b₁) hC (m + 1))).ne')
    (fun h => h.elim id fun h =>
      False.elim (by linarith [Mhat_ge_one (r := r) (b₁ := b₁) hC (m + 1)]))

private lemma exists_good_dyadic {r C b₁ : ℝ} (hr : 1 < r) (hC : 0 < C)
    (hb0 : 0 < b₁) (hb1 : b₁ < 1) :
    ∃ k₀ : ℕ, (2 + 2 / (r - 1)) * (Mhat r C b₁ k₀) ^ (1 / (2 * r - 1)) *
        (b₁ ^ (1 - 1 / (2 * r - 1))) ^ (2 ^ k₀) ≤ 2 ^ (-(r + 2)) := by
  obtain ⟨k1, hk1⟩ := Mhat_eventual_eq_one hr hC hb0 hb1
  let θ : ℝ := 1 / (2 * r - 1)
  have h2r1 : 0 < 2 * r - 1 := by linarith
  have hθ_lt : θ < 1 := by rw [div_lt_one h2r1]; linarith
  let β : ℝ := b₁ ^ (1 - θ)
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β < 1 := Real.rpow_lt_one hb0.le hb1 (by linarith)
  let Ar : ℝ := 2 + 2 / (r - 1)
  have hAr_pos : 0 < Ar := by
    have : 0 < 2 / (r - 1) := div_pos zero_lt_two (by linarith)
    linarith
  have htend : Filter.Tendsto (fun m : ℕ => Ar * β ^ m) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul Ar
  have htgt : (0 : ℝ) < 2 ^ (-(r + 2)) := by positivity
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds htgt))
  let k₀ := max k1 m₀
  refine ⟨k₀, ?_⟩
  have hM1 : Mhat r C b₁ k₀ = 1 := hk1 k₀ (le_max_left _ _)
  rw [hM1, Real.one_rpow, mul_one]
  have h2k : m₀ ≤ 2 ^ k₀ := (le_max_right k1 m₀).trans (Nat.lt_two_pow_self.le)
  exact (hm₀ (2 ^ k₀) h2k).le

private lemma isUnit_det_of_norm_one_sub_lt_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {b : ℝ} (hb : b < 1) (hA : ‖(1 : Matrix (Fin n) (Fin n) ℂ) - A‖ ≤ b) :
    IsUnit A.det := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
    have hv' : A *ᵥ v = 0 := by simpa [Matrix.mulVecLin_apply] using hv
    let B₀ : Matrix (Fin n) (Fin n) ℂ := 1 - A
    have hx : B₀ *ᵥ v = v := by
      simp [B₀, Matrix.sub_mulVec, Matrix.one_mulVec, hv']
    have hnorm := Matrix.l2_opNorm_mulVec B₀ x
    have hlhs : ‖(EuclideanSpace.equiv (Fin n) ℂ).symm (B₀ *ᵥ x)‖ = ‖x‖ := by
      change ‖(EuclideanSpace.equiv (Fin n) ℂ).symm (B₀ *ᵥ v)‖ = ‖x‖
      rw [hx]
      rfl
    rw [hlhs] at hnorm
    have hle : ‖x‖ ≤ b * ‖x‖ := hnorm.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
    have hx0 : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
    have hx_eq : x = 0 := norm_eq_zero.mp hx0
    exact congrArg WithLp.ofLp hx_eq
  have hbij : Function.Bijective A.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofBijective A.mulVecLin hbij
  let R : Matrix (Fin n) (Fin n) ℂ := Matrix.toLin'.symm e.symm.toLinearMap
  have hAR : A * R = 1 := Matrix.toLin'.injective <| LinearMap.ext fun v => funext fun i => by
    have hev : (A.mulVecLin (e.symm v)) i = v i := congrFun (e.apply_symm_apply v) i
    simpa [R, Matrix.toLin'_mul, Matrix.mulVecLin_apply] using hev
  exact Matrix.isUnit_det_of_right_inverse hAR

private lemma inv_eq_geom_sum_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hdet : IsUnit A.det) (N : ℕ) :
    A⁻¹ = (∑ m ∈ Finset.range N, (1 - A) ^ m) + A⁻¹ * (1 - A) ^ N := by
  set B := (1 : Matrix (Fin n) (Fin n) ℂ) - A
  have hmul : A * (∑ m ∈ Finset.range N, B ^ m) = 1 - B ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hA : A = 1 - B := by simp [B]
      rw [hA, sub_mul, one_mul, ← pow_succ']
      abel
  have hleft := congrArg (A⁻¹ * ·) hmul
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdet, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one] at hleft
  calc
    A⁻¹ = (A⁻¹ - A⁻¹ * B ^ N) + A⁻¹ * B ^ N := by abel
    _ = (∑ m ∈ Finset.range N, B ^ m) + A⁻¹ * B ^ N := by rw [← hleft]

end OMA.P_mo_282720

open OMA.P_mo_282720 in
theorem OMA.solution : type_of% @OMA.S_mo_282720.main := by
  intro r C b hr hC hb
  let b₁ : ℝ := max b (1 / 2)
  have hb0 : 0 < b₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hb1 : b₁ < 1 := max_lt hb (by norm_num)
  obtain ⟨k₀, hk₀⟩ := exists_good_dyadic hr hC hb0 hb1
  let K : ℕ := 2 ^ k₀
  have hK_pos : 0 < K := pow_pos (by norm_num) k₀
  let C₁ : ℝ := 1 + C
  have hC₁ : 1 ≤ C₁ := by linarith
  let Sr : ℝ := 1 + 2 / (r - 1)
  have hSr : 1 ≤ Sr := by
    have : 0 ≤ 2 / (r - 1) := div_nonneg zero_le_two (by linarith)
    linarith
  let R : ℝ := max 1 (2 ^ (r + 1) * C₁ * Sr)
  have hR1 : 1 ≤ R := le_max_left _ _
  let MK : ℝ := Mhat r C b₁ k₀
  have hMK1 : 1 ≤ MK := Mhat_ge_one hC k₀
  let D : ℝ := 2 ^ r * MK
  have hD_pos : 0 < D := by positivity
  let SK : ℝ := C₁ ^ K * Sr ^ K
  have hSK1 : 1 ≤ SK := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC₁) (one_le_pow₀ hSr)
  let Mrem : ℝ := R ^ K * C₁
  have hMrem1 : 1 ≤ Mrem := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR1) hC₁
  let Cblock : ℝ := 2 ^ r * (1 * SK + Mrem * 1)
  -- Block decay for q ≥ 1 and 0 ≤ rem < K:
  -- For q = 0, rem = 0: 1; rem ≥ 1: Mrem
  -- Actually let's sum cleanly:
  -- For T = B^K: HasDecay T^q ((4 * MK + 4 * q * D) * (1/4)^q) and SchurBound T^q (1/4)^q for q ≥ 1
  -- So ∑_{q=1}^∞ HasDecay(T^q) ≤ ∑_{q=1}^∞ (4 * MK + 4 * q * D) * (1/4)^q = (4/3)*MK + (16/9)*D
  -- Let's pick an explicit clean C' dominating everything!
  let SumT : ℝ := 4 * MK * (4 / 3) + 4 * D * (16 / 9)
  let SumS : ℝ := 4 / 3
  let C' : ℝ := 1 + (K : ℝ) * Mrem + (K : ℝ) * 2 ^ r * (SumT * SK + Mrem * SumS)
  have hC'_pos : 0 < C' := by
    have : 0 ≤ (K : ℝ) * Mrem := by positivity
    have : 0 ≤ (K : ℝ) * 2 ^ r * (SumT * SK + Mrem * SumS) := by positivity
    linarith
  refine ⟨C', hC'_pos, fun n A hA hOp k l => ?_⟩
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := 1 - A
    have hB_op : ‖B‖ ≤ b₁ := hOp.trans (le_max_left _ _)
    have hB_decay : HasDecay r B C₁ := by
      intro i j
      by_cases hij : i = j
      · subst hij
        calc
          ‖B i i‖ = ‖(1 : ℂ) - A i i‖ := by simp [B]
          _ ≤ ‖(1 : ℂ)‖ + ‖A i i‖ := norm_sub_le _ _
          _ ≤ 1 + C * w r i.1 i.1 := add_le_add (by simp) (hA i i)
          _ = C₁ * w r i.1 i.1 := by simp [C₁, w_self]
      · calc
          ‖B i j‖ = ‖-A i j‖ := by simp [B, Matrix.one_apply_ne hij]
          _ = ‖A i j‖ := norm_neg _
          _ ≤ C * w r i.1 j.1 := hA i j
          _ ≤ C₁ * w r i.1 j.1 := by gcongr; exact w_nonneg r i.1 j.1; linarith
    have hB_schur : SchurBound B (C₁ * Sr) := schurBound_of_hasDecay hr hB_decay (by linarith)
    have h1_decay : HasDecay r (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 1 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [w_self]
      · simp [Matrix.one_apply_ne hij, w_nonneg]
    have h1_schur : SchurBound (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 1 := by
      refine ⟨fun i => ?_, fun j => ?_⟩
      · simp [Matrix.one_apply, apply_ite norm]
      · simp [Matrix.one_apply, apply_ite norm]
    have hpow_op : ∀ m : ℕ, ‖B ^ m‖ ≤ b₁ ^ m := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero]
        have : ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ = 1 := by
          simp
        linarith
      | succ m ih =>
        rw [pow_succ]
        calc
          ‖B ^ m * B‖ ≤ ‖B ^ m‖ * ‖B‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ b₁ ^ m * b₁ := mul_le_mul ih hB_op (norm_nonneg _) (pow_nonneg hb0.le m)
          _ = b₁ ^ (m + 1) := (pow_succ b₁ m).symm
    have hdyadic : ∀ j : ℕ, HasDecay r (B ^ (2 ^ j)) (Mhat r C b₁ j) ∧
        SchurBound (B ^ (2 ^ j)) ((2 + 2 / (r - 1)) * (Mhat r C b₁ j) ^ (1 / (2 * r - 1)) *
          (b₁ ^ (1 - 1 / (2 * r - 1))) ^ (2 ^ j)) := by
      intro j
      induction j with
      | zero =>
        simp only [pow_zero, pow_one]
        have hd : HasDecay r B (Mhat r C b₁ 0) := by simpa [Mhat, C₁] using hB_decay
        refine ⟨hd, schurBound_of_hasDecay_and_opNorm hr hd hB_op (Mhat_ge_one (r := r) (b₁ := b₁) hC 0) hb0 hb1.le⟩
      | succ j ih =>
        obtain ⟨hMd, hSd⟩ := ih
        have hpow : B ^ (2 ^ (j + 1)) = B ^ (2 ^ j) * B ^ (2 ^ j) := by
          rw [pow_succ, pow_mul, sq]
        have hM_nonneg : 0 ≤ Mhat r C b₁ j := by linarith [Mhat_ge_one (r := r) (b₁ := b₁) hC j]
        have hS_nonneg : 0 ≤ (2 + 2 / (r - 1)) * (Mhat r C b₁ j) ^ (1 / (2 * r - 1)) *
            (b₁ ^ (1 - 1 / (2 * r - 1))) ^ (2 ^ j) := by
          have : 0 < 2 / (r - 1) := div_pos zero_lt_two (by linarith)
          positivity
        have hmul := hasDecay_mul (by linarith) hMd hSd hMd hSd hM_nonneg hM_nonneg
        rw [← hpow] at hmul
        have hmul2 : HasDecay r (B ^ (2 ^ (j + 1))) (Mhat r C b₁ (j + 1)) := by
          intro p q
          refine (hmul p q).trans (mul_le_mul_of_nonneg_right ?_ (w_nonneg r p.1 q.1))
          let Sj := (2 + 2 / (r - 1)) * (Mhat r C b₁ j) ^ (1 / (2 * r - 1)) *
            (b₁ ^ (1 - 1 / (2 * r - 1))) ^ (2 ^ j)
          have hEq : 2 ^ r * (Mhat r C b₁ j * Sj + Mhat r C b₁ j * Sj) =
              2 ^ (r + 1) * Mhat r C b₁ j * Sj := by
            rw [Real.rpow_add zero_lt_two, Real.rpow_one]
            ring
          change 2 ^ r * (Mhat r C b₁ j * Sj + Mhat r C b₁ j * Sj) ≤ _
          rw [hEq]
          dsimp [Mhat]
          exact le_max_right _ _
        have hOpj : ‖B ^ (2 ^ (j + 1))‖ ≤ b₁ ^ (2 ^ (j + 1)) := hpow_op _
        have hbp : 0 < b₁ ^ (2 ^ (j + 1)) := pow_pos hb0 _
        have hb1p : b₁ ^ (2 ^ (j + 1)) ≤ 1 := pow_le_one₀ hb0.le hb1.le
        have hSchur := schurBound_of_hasDecay_and_opNorm hr hmul2 hOpj
          (Mhat_ge_one (r := r) (b₁ := b₁) hC (j + 1)) hbp hb1p
        have hpow_simp : (b₁ ^ (2 ^ (j + 1))) ^ (1 - 1 / (2 * r - 1)) =
            (b₁ ^ (1 - 1 / (2 * r - 1))) ^ (2 ^ (j + 1)) := by
          rw [← Real.rpow_natCast b₁, ← Real.rpow_natCast (b₁ ^ (1 - 1 / (2 * r - 1))),
            ← Real.rpow_mul hb0.le, ← Real.rpow_mul hb0.le, mul_comm]
        rw [hpow_simp] at hSchur
        exact ⟨hmul2, hSchur⟩
    -- Now specialize to T = B ^ K
    let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := B ^ K
    have hT_decay : HasDecay r T MK := (hdyadic k₀).1
    have hT_schur_raw := (hdyadic k₀).2
    have hT_schur : SchurBound T (2 ^ (-(r + 2))) := by
      refine ⟨fun i => (hT_schur_raw.1 i).trans hk₀, fun j => (hT_schur_raw.2 j).trans hk₀⟩
    have hT_schur_pow : ∀ q : ℕ, SchurBound (T ^ q) ((1 / 4 : ℝ) ^ q) := by
      intro q
      induction q with
      | zero => simpa using h1_schur
      | succ q ih =>
        rw [pow_succ]
        have h2r2 : (2 : ℝ) ^ (-(r + 2)) ≤ 1 / 4 := by
          rw [Real.rpow_neg zero_le_two, Real.rpow_add zero_lt_two, Real.rpow_two]
          have : (1 : ℝ) ≤ 2 ^ r := Real.one_le_rpow one_le_two (by linarith)
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          linarith
        have hT_14 : SchurBound T (1 / 4 : ℝ) :=
          ⟨fun i => (hT_schur.1 i).trans h2r2, fun j => (hT_schur.2 j).trans h2r2⟩
        simpa [pow_succ] using schurBound_mul ih hT_14 (by positivity) (by positivity)
    have hT_decay_pow : ∀ q : ℕ, 1 ≤ q →
        HasDecay r (T ^ q) ((4 * MK + 4 * (q : ℝ) * D) * (1 / 4 : ℝ) ^ q) := by
      intro q hq
      have hu : ∀ t : ℕ, HasDecay r (T ^ (t + 1)) ((4 * MK + 4 * (t : ℝ) * D) * (1 / 4 : ℝ) ^ (t + 1)) := by
        intro t
        induction t with
        | zero =>
          simp only [zero_add, pow_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
          have heq : 4 * MK * (1 / 4 : ℝ) = MK := by ring
          rw [heq]
          exact hT_decay
        | succ t ih =>
          rw [pow_succ]
          have hmul := hasDecay_mul (by linarith) ih (hT_schur_pow (t + 1)) hT_decay hT_schur
            (by positivity) (by positivity)
          intro p q'
          refine (hmul p q').trans (mul_le_mul_of_nonneg_right ?_ (w_nonneg r p.1 q'.1))
          have h2r_prod : (2 : ℝ) ^ r * 2 ^ (-(r + 2)) = 1 / 4 := by
            rw [← Real.rpow_add zero_lt_two]
            norm_num
          have hD_eq : 2 ^ r * (MK * (1 / 4 : ℝ) ^ (t + 1)) =
              4 * D * (1 / 4 : ℝ) ^ (t + 2) := by
            dsimp [D]
            rw [pow_succ]
            ring
          have hrhs : 2 ^ r * (((4 * MK + 4 * (t : ℝ) * D) * (1 / 4 : ℝ) ^ (t + 1)) * 2 ^ (-(r + 2)) +
              MK * (1 / 4 : ℝ) ^ (t + 1)) =
              (4 * MK + 4 * ((t + 1 : ℕ) : ℝ) * D) * (1 / 4 : ℝ) ^ (t + 2) := by
            calc
              2 ^ r * (((4 * MK + 4 * (t : ℝ) * D) * (1 / 4 : ℝ) ^ (t + 1)) * 2 ^ (-(r + 2)) +
                  MK * (1 / 4 : ℝ) ^ (t + 1))
                  = (4 * MK + 4 * (t : ℝ) * D) * (1 / 4 : ℝ) ^ (t + 1) * ((2 : ℝ) ^ r * 2 ^ (-(r + 2))) +
                      2 ^ r * (MK * (1 / 4 : ℝ) ^ (t + 1)) := by ring
              _ = (4 * MK + 4 * (t : ℝ) * D) * (1 / 4 : ℝ) ^ (t + 1) * (1 / 4) +
                    4 * D * (1 / 4 : ℝ) ^ (t + 2) := by rw [h2r_prod, hD_eq]
              _ = (4 * MK + 4 * ((t + 1 : ℕ) : ℝ) * D) * (1 / 4 : ℝ) ^ (t + 2) := by
                    push_cast; rw [pow_succ (1 / 4 : ℝ) (t + 1)]; ring
          linarith
      have hspec := hu (q - 1)
      rw [show q - 1 + 1 = q by omega] at hspec
      intro p q'
      refine (hspec p q').trans (mul_le_mul_of_nonneg_right ?_ (w_nonneg r p.1 q'.1))
      have : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
      gcongr
    -- Bound on B ^ rem for rem ≤ K
    have hCSr_nonneg : 0 ≤ C₁ * Sr := mul_nonneg (by linarith) (by linarith)
    have hB_rem_schur : ∀ rem : ℕ, rem ≤ K → SchurBound (B ^ rem) SK := by
      intro rem hrem
      have hsub : ∀ t : ℕ, SchurBound (B ^ t) ((C₁ * Sr) ^ t) := by
        intro t
        induction t with
        | zero => simpa using h1_schur
        | succ t ih => rw [pow_succ]; exact schurBound_mul ih hB_schur (pow_nonneg hCSr_nonneg t) hCSr_nonneg
      have hle : (C₁ * Sr) ^ rem ≤ SK := by
        dsimp [SK]
        rw [← mul_pow]
        exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hC₁ hSr) hrem
      exact ⟨fun i => ((hsub rem).1 i).trans hle, fun j => ((hsub rem).2 j).trans hle⟩
    have hB_rem_decay : ∀ rem : ℕ, rem ≤ K → HasDecay r (B ^ rem) Mrem := by
      intro rem hrem
      have hsub : ∀ t : ℕ, HasDecay r (B ^ t) (R ^ t * C₁) := by
        intro t
        induction t with
        | zero =>
          intro p q
          have := h1_decay p q
          simp only [pow_zero, one_mul] at this ⊢
          nlinarith [this, hC₁, w_nonneg r p.1 q.1]
        | succ t ih =>
          rw [pow_succ]
          have hS_t : SchurBound (B ^ t) ((C₁ * Sr) ^ t) := by
            clear ih
            induction t with
            | zero => simpa using h1_schur
            | succ t ih2 => rw [pow_succ]; exact schurBound_mul ih2 hB_schur (pow_nonneg hCSr_nonneg t) hCSr_nonneg
          have hmul := hasDecay_mul (by linarith) ih hS_t hB_decay hB_schur
            (mul_nonneg (pow_nonneg (by linarith) t) (by linarith)) (by linarith)
          intro p q
          refine (hmul p q).trans (mul_le_mul_of_nonneg_right ?_ (w_nonneg r p.1 q.1))
          have hR_le : 2 ^ r * (C₁ * Sr) ≤ R := by
            have : 2 ^ r * (C₁ * Sr) ≤ 2 ^ (r + 1) * C₁ * Sr := by
              rw [Real.rpow_add zero_lt_two, Real.rpow_one]
              have : 0 ≤ 2 ^ r * C₁ * Sr := by positivity
              linarith
            exact this.trans (le_max_right _ _)
          have hpow1 : R ^ t * C₁ * (C₁ * Sr) ≤ R ^ (t + 1) * C₁ := by
            have : C₁ * Sr ≤ R := by
              have : 1 ≤ (2 : ℝ) ^ r := Real.one_le_rpow one_le_two (by linarith)
              calc
                C₁ * Sr ≤ 2 ^ r * (C₁ * Sr) := le_mul_of_one_le_left (by positivity) this
                _ ≤ R := hR_le
            calc
              R ^ t * C₁ * (C₁ * Sr) ≤ R ^ t * C₁ * R := by gcongr
              _ = R ^ (t + 1) * C₁ := by rw [pow_succ]; ring
          have hCSr1 : 1 ≤ C₁ * Sr := one_le_mul_of_one_le_of_one_le hC₁ hSr
          have h2r1 : 1 ≤ (2 : ℝ) ^ r := Real.one_le_rpow one_le_two (by linarith)
          have hCSr_R : C₁ * Sr ≤ R := by
            calc
              C₁ * Sr ≤ 2 ^ (r + 1) * C₁ * Sr := by
                rw [Real.rpow_add zero_lt_two, Real.rpow_one]
                have : 0 ≤ C₁ * Sr := by positivity
                nlinarith
              _ ≤ R := le_max_right _ _
          have hsum_R : 2 ^ r * (C₁ * Sr) + 2 ^ r ≤ R := by
            have : 2 ^ r * (C₁ * Sr) + 2 ^ r ≤ 2 ^ r * (C₁ * Sr) + 2 ^ r * (C₁ * Sr) := by
              gcongr
              exact le_mul_of_one_le_right (by positivity) hCSr1
            have h2r_eq : 2 ^ r * (C₁ * Sr) + 2 ^ r * (C₁ * Sr) = 2 ^ (r + 1) * C₁ * Sr := by
              rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
            exact (this.trans_eq h2r_eq).trans (le_max_right _ _)
          have hpow_le : (C₁ * Sr) ^ t ≤ R ^ t := pow_le_pow_left₀ (by positivity) hCSr_R t
          calc
            2 ^ r * (R ^ t * C₁ * (C₁ * Sr) + C₁ * (C₁ * Sr) ^ t)
                ≤ 2 ^ r * (R ^ t * C₁ * (C₁ * Sr) + C₁ * R ^ t) := by gcongr
            _ = R ^ t * C₁ * (2 ^ r * (C₁ * Sr) + 2 ^ r) := by ring
            _ ≤ R ^ t * C₁ * R := by gcongr
            _ = R ^ (t + 1) * C₁ := by rw [pow_succ]; ring
      intro p q
      refine (hsub rem p q).trans (mul_le_mul_of_nonneg_right ?_ (w_nonneg r p.1 q.1))
      have : R ^ rem ≤ R ^ K := pow_le_pow_right₀ hR1 hrem
      exact mul_le_mul_of_nonneg_right this (by linarith)
    -- Now combine to get HasDecay for B ^ (q * K + rem)
    have hpow_block : ∀ q rem : ℕ, 1 ≤ q → rem ≤ K →
        HasDecay r (B ^ (q * K + rem))
          (2 ^ r * ((4 * MK + 4 * (q : ℝ) * D) * (1 / 4 : ℝ) ^ q * SK + Mrem * (1 / 4 : ℝ) ^ q)) := by
      intro q rem hq hrem
      have hsplit : B ^ (q * K + rem) = T ^ q * B ^ rem := by
        dsimp [T]
        rw [pow_add, mul_comm q K, pow_mul]
      rw [hsplit]
      exact hasDecay_mul (by linarith) (hT_decay_pow q hq) (hT_schur_pow q)
        (hB_rem_decay rem hrem) (hB_rem_schur rem hrem) (by positivity) (by positivity)
    -- Bound partial sums of geometric series and n * (1/4)^n
    have hgeom_range : ∀ m : ℕ, ∑ q ∈ Finset.range m, (1 / 4 : ℝ) ^ q ≤ 4 / 3 := by
      intro m
      have heq : ∑ q ∈ Finset.range m, (1 / 4 : ℝ) ^ q = (1 - (1 / 4 : ℝ) ^ m) / (3 / 4) := by
        induction m with
        | zero => norm_num
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          ring
      rw [heq]
      have : 0 ≤ (1 / 4 : ℝ) ^ m := by positivity
      linarith
    have hgeom_sum : ∀ Q : ℕ, ∑ q ∈ Finset.Ico 1 (Q + 1), (1 / 4 : ℝ) ^ q ≤ 4 / 3 := by
      intro Q
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun q _ _ => by positivity)).trans
        (hgeom_range (Q + 1))
      simp only [Finset.mem_Ico] at hq
      simp only [Finset.mem_range]
      omega
    have hq_geom_sum : ∀ Q : ℕ, ∑ q ∈ Finset.Ico 1 (Q + 1), (q : ℝ) * (1 / 4 : ℝ) ^ q ≤ 16 / 9 := by
      intro Q
      have haux : ∀ m : ℕ, ∑ q ∈ Finset.range m, (q : ℝ) * (1 / 4 : ℝ) ^ q ≤ 16 / 9 := by
        intro m
        have hstep : (3 / 4 : ℝ) * (∑ q ∈ Finset.range m, (q : ℝ) * (1 / 4 : ℝ) ^ q) =
            (∑ q ∈ Finset.range m, (1 / 4 : ℝ) ^ (q + 1)) -
              (m : ℝ) * (1 / 4 : ℝ) ^ m := by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
            push_cast
            rw [pow_succ (1 / 4 : ℝ) m]
            ring
        have hsum1 : ∑ q ∈ Finset.range m, (1 / 4 : ℝ) ^ (q + 1) ≤ 4 / 3 := by
          calc
            ∑ q ∈ Finset.range m, (1 / 4 : ℝ) ^ (q + 1)
                = (1 / 4 : ℝ) * ∑ q ∈ Finset.range m, (1 / 4 : ℝ) ^ q := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by rw [pow_succ]; ring
            _ ≤ ∑ q ∈ Finset.range m, (1 / 4 : ℝ) ^ q := by
              have : 0 ≤ ∑ q ∈ Finset.range m, (1 / 4 : ℝ) ^ q := Finset.sum_nonneg fun _ _ => by positivity
              linarith
            _ ≤ 4 / 3 := hgeom_range m
        have hm_nonneg : 0 ≤ (m : ℝ) * (1 / 4 : ℝ) ^ m := by positivity
        linarith
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_)
        (fun q _ _ => by positivity)).trans (haux (Q + 1))
      simp only [Finset.mem_Ico] at hq
      simp only [Finset.mem_range]
      omega
    -- Now bound ∑_{m < N} ‖(B ^ m) k l‖ ≤ C' * w r k.1 l.1 for every N
    have hpartial : ∀ N : ℕ, ∑ m ∈ Finset.range N, ‖(B ^ m) k l‖ ≤ C' * w r k.1 l.1 := by
      intro N
      let Q := N / K + 1
      have hN_le : N ≤ Q * K := by
        have := Nat.lt_mul_div_succ N hK_pos
        dsimp [Q]
        nlinarith [Nat.div_add_mod N K]
      have hle_big : ∑ m ∈ Finset.range N, ‖(B ^ m) k l‖ ≤
          ∑ m ∈ Finset.range (Q * K), ‖(B ^ m) k l‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le) (fun _ _ _ => norm_nonneg _)
      -- Split range (Q * K) into q in 0..Q-1 and rem in 0..K-1
      have hsplit_sum : ∑ m ∈ Finset.range (Q * K), ‖(B ^ m) k l‖ =
          ∑ q ∈ Finset.range Q, ∑ rem ∈ Finset.range K, ‖(B ^ (q * K + rem)) k l‖ := by
        clear hle_big
        induction Q with
        | zero => simp
        | succ Q ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
      have hq0 : ∑ rem ∈ Finset.range K, ‖(B ^ (0 * K + rem)) k l‖ ≤
          (1 + (K : ℝ) * Mrem) * w r k.1 l.1 := by
        have hterm : ∀ rem ∈ Finset.range K, ‖(B ^ (0 * K + rem)) k l‖ ≤ Mrem * w r k.1 l.1 := by
          intro rem hrem
          simp only [zero_mul, zero_add]
          exact hB_rem_decay rem (Finset.mem_range.mp hrem).le k l
        calc
          ∑ rem ∈ Finset.range K, ‖(B ^ (0 * K + rem)) k l‖
              ≤ ∑ _rem ∈ Finset.range K, Mrem * w r k.1 l.1 := Finset.sum_le_sum hterm
          _ = (K : ℝ) * Mrem * w r k.1 l.1 := by simp [mul_assoc]
          _ ≤ (1 + (K : ℝ) * Mrem) * w r k.1 l.1 := by
            have := w_nonneg r k.1 l.1
            linarith
      have hq_ge : ∑ q ∈ Finset.Ico 1 Q, ∑ rem ∈ Finset.range K, ‖(B ^ (q * K + rem)) k l‖ ≤
          (K : ℝ) * 2 ^ r * (SumT * SK + Mrem * SumS) * w r k.1 l.1 := by
        have hterm : ∀ q ∈ Finset.Ico 1 Q,
            ∑ rem ∈ Finset.range K, ‖(B ^ (q * K + rem)) k l‖ ≤
              (K : ℝ) * 2 ^ r * (((4 * MK + 4 * (q : ℝ) * D) * (1 / 4 : ℝ) ^ q) * SK +
                Mrem * (1 / 4 : ℝ) ^ q) * w r k.1 l.1 := by
          intro q hq
          have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
          calc
            ∑ rem ∈ Finset.range K, ‖(B ^ (q * K + rem)) k l‖
                ≤ ∑ _rem ∈ Finset.range K,
                    (2 ^ r * ((4 * MK + 4 * (q : ℝ) * D) * (1 / 4 : ℝ) ^ q * SK +
                      Mrem * (1 / 4 : ℝ) ^ q)) * w r k.1 l.1 := by
                  refine Finset.sum_le_sum fun rem hrem => ?_
                  exact hpow_block q rem hq1 (Finset.mem_range.mp hrem).le k l
            _ = _ := by simp [mul_assoc]
        refine (Finset.sum_le_sum hterm).trans ?_
        have hfact : ∑ q ∈ Finset.Ico 1 Q,
            (K : ℝ) * 2 ^ r * (((4 * MK + 4 * (q : ℝ) * D) * (1 / 4 : ℝ) ^ q) * SK +
              Mrem * (1 / 4 : ℝ) ^ q) * w r k.1 l.1 =
            (K : ℝ) * 2 ^ r * (
              (4 * MK * (∑ q ∈ Finset.Ico 1 Q, (1 / 4 : ℝ) ^ q) +
                4 * D * (∑ q ∈ Finset.Ico 1 Q, (q : ℝ) * (1 / 4 : ℝ) ^ q)) * SK +
              Mrem * (∑ q ∈ Finset.Ico 1 Q, (1 / 4 : ℝ) ^ q)) * w r k.1 l.1 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          congr 2
          calc
            ∑ q ∈ Finset.Ico 1 Q,
                (((4 * MK + 4 * (q : ℝ) * D) * (1 / 4 : ℝ) ^ q) * SK + Mrem * (1 / 4 : ℝ) ^ q)
                = ∑ q ∈ Finset.Ico 1 Q,
                    ((4 * MK * SK + Mrem) * (1 / 4 : ℝ) ^ q +
                      4 * D * SK * ((q : ℝ) * (1 / 4 : ℝ) ^ q)) := by
                  refine Finset.sum_congr rfl fun q _ => by ring
            _ = (4 * MK * SK + Mrem) * (∑ q ∈ Finset.Ico 1 Q, (1 / 4 : ℝ) ^ q) +
                  4 * D * SK * (∑ q ∈ Finset.Ico 1 Q, (q : ℝ) * (1 / 4 : ℝ) ^ q) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ = _ := by ring
        rw [hfact]
        have hQ1 : ∑ q ∈ Finset.Ico 1 Q, (1 / 4 : ℝ) ^ q ≤ SumS := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega : Q ≤ Q + 1))
            (fun _ _ _ => by positivity)).trans (hgeom_sum Q)
        have hQ2 : ∑ q ∈ Finset.Ico 1 Q, (q : ℝ) * (1 / 4 : ℝ) ^ q ≤ 16 / 9 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega : Q ≤ Q + 1))
            (fun _ _ _ => by positivity)).trans (hq_geom_sum Q)
        have hw0 : 0 ≤ w r k.1 l.1 := w_nonneg r k.1 l.1
        have h2r0 : 0 ≤ (2 : ℝ) ^ r := by positivity
        dsimp [SumT, SumS] at *
        gcongr
      have hrange_split : ∑ q ∈ Finset.range Q, ∑ rem ∈ Finset.range K, ‖(B ^ (q * K + rem)) k l‖ =
          (∑ rem ∈ Finset.range K, ‖(B ^ (0 * K + rem)) k l‖) +
            ∑ q ∈ Finset.Ico 1 Q, ∑ rem ∈ Finset.range K, ‖(B ^ (q * K + rem)) k l‖ := by
        have hQpos : 1 ≤ Q := Nat.succ_pos (N / K)
        have hset : Finset.range Q = insert 0 (Finset.Ico 1 Q) := by
          ext x
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hset, Finset.sum_insert (by simp)]
      refine hle_big.trans ?_
      rw [hsplit_sum, hrange_split]
      have : C' * w r k.1 l.1 =
          (1 + (K : ℝ) * Mrem) * w r k.1 l.1 +
            (K : ℝ) * 2 ^ r * (SumT * SK + Mrem * SumS) * w r k.1 l.1 := by
        dsimp [C']; ring
      linarith
    have hdet : IsUnit A.det := isUnit_det_of_norm_one_sub_lt_one A hb hOp
    have hboundN : ∀ N : ℕ, ‖A⁻¹ k l‖ ≤ C' * w r k.1 l.1 + ‖A⁻¹‖ * b₁ ^ N := by
      intro N
      have heq := inv_eq_geom_sum_add A hdet N
      calc
        ‖A⁻¹ k l‖ = ‖((∑ m ∈ Finset.range N, B ^ m) + A⁻¹ * B ^ N) k l‖ := by rw [← heq]
        _ = ‖(∑ m ∈ Finset.range N, B ^ m) k l + (A⁻¹ * B ^ N) k l‖ := by simp
        _ ≤ ‖(∑ m ∈ Finset.range N, B ^ m) k l‖ + ‖(A⁻¹ * B ^ N) k l‖ := norm_add_le _ _
        _ ≤ (∑ m ∈ Finset.range N, ‖(B ^ m) k l‖) + ‖A⁻¹ * B ^ N‖ := by
          refine add_le_add ?_ (entry_norm_le_opNorm _ k l)
          simp only [Matrix.sum_apply]
          exact norm_sum_le _ _
        _ ≤ C' * w r k.1 l.1 + ‖A⁻¹‖ * b₁ ^ N := by
          refine add_le_add (hpartial N) ?_
          calc
            ‖A⁻¹ * B ^ N‖ ≤ ‖A⁻¹‖ * ‖B ^ N‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ ‖A⁻¹‖ * b₁ ^ N := mul_le_mul_of_nonneg_left (hpow_op N) (norm_nonneg _)
    have htend : Filter.Tendsto (fun N : ℕ => C' * w r k.1 l.1 + ‖A⁻¹‖ * b₁ ^ N)
        Filter.atTop (nhds (C' * w r k.1 l.1)) := by
      have hb_tend : Filter.Tendsto (fun N : ℕ => ‖A⁻¹‖ * b₁ ^ N) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb0.le hb1).const_mul ‖A⁻¹‖
      simpa using tendsto_const_nhds.add hb_tend
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hboundN)

