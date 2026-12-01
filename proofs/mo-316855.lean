import OMAStatements.S_mo_316855
import Mathlib

open OMA.S_mo_316855

theorem OMA.solution : type_of% @OMA.S_mo_316855.main := by
  intro d p N hd hp hN h hh J w hw _hwsum hcond z v hvbd hvnz heig
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hbar_pos : ∀ (b : Fin p) (i : Fin N), 0 < barrier p N (coord b i) := by
    intro b i
    unfold barrier coord
    have h1 : 0 < (b.val * N + i.val + 1 : ℕ) := by omega
    have h2 : b.val * N + i.val + 1 < p * N + 1 := by
      have : (b.val + 1) * N ≤ p * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt b.isLt)
      nlinarith [i.isLt]
    have h1R : (0 : ℝ) < ((b.val * N + i.val + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : ((b.val * N + i.val + 1 : ℕ) : ℝ) < ((p * N + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h1R h2R ⊢
    nlinarith
  let ratio : Fin d × Fin p × Fin N → ℝ := fun x =>
    ‖v x.1 (coord x.2.1 x.2.2)‖ / barrier p N (coord x.2.1 x.2.2)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty ratio
  obtain ⟨⟨a₀, b₀, i₀⟩, -, hM_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ratio
  have hM_ge : ∀ (a : Fin d) (b : Fin p) (i : Fin N),
      ‖v a (coord b i)‖ ≤ M * barrier p N (coord b i) := by
    intro a b i
    have hle : ratio (a, b, i) ≤ M := Finset.le_sup' ratio (Finset.mem_univ (a, b, i))
    exact (div_le_iff₀ (hbar_pos b i)).mp hle
  have hM_pos : 0 < M := by
    rcases hvnz with ⟨a, b, i, hne⟩
    have hpos : 0 < ratio (a, b, i) := div_pos (norm_pos_iff.mpr hne) (hbar_pos b i)
    exact lt_of_lt_of_le hpos (Finset.le_sup' ratio (Finset.mem_univ (a, b, i)))
  have hM_left : ∀ (a : Fin d) (b : Fin p), ‖v a (b.val * N)‖ ≤ M * barrier p N (b.val * N) := by
    intro a b
    by_cases hb0 : b.val = 0
    · rw [hb0, zero_mul, (hvbd a).1, norm_zero]
      simp [barrier]
    · have hb1 : 1 ≤ b.val := Nat.pos_of_ne_zero hb0
      let b' : Fin p := ⟨b.val - 1, by omega⟩
      let i' : Fin N := ⟨N - 1, by omega⟩
      have hcoord : coord b' i' = b.val * N := by
        simp only [coord, b', i']
        have : (b.val - 1) * N + N = b.val * N := by
          rw [← Nat.succ_mul]
          congr 1
          omega
        omega
      rw [← hcoord]
      exact hM_ge a b' i'
  have hM_right : ∀ (a : Fin d) (b : Fin p),
      ‖v a (b.val * N + N + 1)‖ ≤ M * barrier p N (b.val * N + N + 1) := by
    intro a b
    by_cases hbp : b.val + 1 = p
    · have hidx : b.val * N + N + 1 = p * N + 1 := by
        calc b.val * N + N + 1 = (b.val + 1) * N + 1 := by ring
          _ = p * N + 1 := by rw [hbp]
      rw [hidx, (hvbd a).2, norm_zero]
      simp [barrier]
    · have hlt : b.val + 1 < p := by omega
      let b' : Fin p := ⟨b.val + 1, hlt⟩
      let i' : Fin N := ⟨0, hN⟩
      have hcoord : coord b' i' = b.val * N + N + 1 := by
        simp only [coord, b', i', Nat.succ_mul]
      rw [← hcoord]
      exact hM_ge a b' i'
  have hbar_interp :
      (((N : ℝ) - i₀.val) / ((N : ℝ) + 1)) * barrier p N (b₀.val * N) +
        (((i₀.val : ℝ) + 1) / ((N : ℝ) + 1)) * barrier p N (b₀.val * N + N + 1) =
      barrier p N (coord b₀ i₀) - ((i₀.val : ℝ) + 1) * ((N : ℝ) - i₀.val) := by
    unfold barrier coord
    have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  have h_eq := heig a₀ b₀ i₀
  have h_norm := congrArg norm h_eq
  rw [norm_mul] at h_norm
  have h_action_le : ‖action J h w v a₀ b₀ i₀‖ ≤
      (((N : ℝ) - i₀.val) / ((N : ℝ) + 1)) * (M * barrier p N (b₀.val * N)) +
      (((i₀.val : ℝ) + 1) / ((N : ℝ) + 1)) * (M * barrier p N (b₀.val * N + N + 1)) +
      ∑ k : Fin d, |J a₀ k| * ∑ j : Fin N, |green h i₀ j| * w j * (M * barrier p N (coord b₀ j)) := by
    unfold action
    have hc1 : 0 ≤ (((N : ℝ) - i₀.val) / ((N : ℝ) + 1)) := by
      have hi : (i₀.val : ℝ) < N := by exact_mod_cast i₀.isLt
      positivity
    have hc2 : 0 ≤ (((i₀.val : ℝ) + 1) / ((N : ℝ) + 1)) := by positivity
    have ht1 : ‖((((N : ℝ) - i₀.val) / ((N : ℝ) + 1) : ℝ) : ℂ) * v a₀ (b₀.val * N)‖ ≤
        (((N : ℝ) - i₀.val) / ((N : ℝ) + 1)) * (M * barrier p N (b₀.val * N)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc1]
      exact mul_le_mul_of_nonneg_left (hM_left a₀ b₀) hc1
    have ht2 : ‖((((i₀.val : ℝ) + 1) / ((N : ℝ) + 1) : ℝ) : ℂ) * v a₀ (b₀.val * N + N + 1)‖ ≤
        (((i₀.val : ℝ) + 1) / ((N : ℝ) + 1)) * (M * barrier p N (b₀.val * N + N + 1)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc2]
      exact mul_le_mul_of_nonneg_left (hM_right a₀ b₀) hc2
    have ht3 : ‖∑ k : Fin d, (J a₀ k : ℂ) *
          ∑ j : Fin N, ((green h i₀ j * w j : ℝ) : ℂ) * v k (coord b₀ j)‖ ≤
        ∑ k : Fin d, |J a₀ k| *
          ∑ j : Fin N, |green h i₀ j| * w j * (M * barrier p N (coord b₀ j)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw j)]
      exact mul_le_mul_of_nonneg_left (hM_ge k b₀ j) (mul_nonneg (abs_nonneg _) (hw j))
    calc ‖((((N : ℝ) - i₀.val) / ((N : ℝ) + 1) : ℝ) : ℂ) * v a₀ (b₀.val * N) +
          ((((i₀.val : ℝ) + 1) / ((N : ℝ) + 1) : ℝ) : ℂ) * v a₀ (b₀.val * N + N + 1) +
          ∑ k : Fin d, (J a₀ k : ℂ) *
            ∑ j : Fin N, ((green h i₀ j * w j : ℝ) : ℂ) * v k (coord b₀ j)‖
        ≤ ‖((((N : ℝ) - i₀.val) / ((N : ℝ) + 1) : ℝ) : ℂ) * v a₀ (b₀.val * N) +
            ((((i₀.val : ℝ) + 1) / ((N : ℝ) + 1) : ℝ) : ℂ) * v a₀ (b₀.val * N + N + 1)‖ +
          ‖∑ k : Fin d, (J a₀ k : ℂ) *
            ∑ j : Fin N, ((green h i₀ j * w j : ℝ) : ℂ) * v k (coord b₀ j)‖ := norm_add_le _ _
      _ ≤ ‖((((N : ℝ) - i₀.val) / ((N : ℝ) + 1) : ℝ) : ℂ) * v a₀ (b₀.val * N)‖ +
          ‖((((i₀.val : ℝ) + 1) / ((N : ℝ) + 1) : ℝ) : ℂ) * v a₀ (b₀.val * N + N + 1)‖ +
          ‖∑ k : Fin d, (J a₀ k : ℂ) *
            ∑ j : Fin N, ((green h i₀ j * w j : ℝ) : ℂ) * v k (coord b₀ j)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ _ := by linarith
  have h_sum_fact :
      ∑ k : Fin d, |J a₀ k| * ∑ j : Fin N, |green h i₀ j| * w j * (M * barrier p N (coord b₀ j)) =
      M * ((∑ k : Fin d, |J a₀ k|) * ∑ j : Fin N, |green h i₀ j| * w j * barrier p N (coord b₀ j)) := by
    have h1 : ∀ k : Fin d,
        |J a₀ k| * ∑ j : Fin N, |green h i₀ j| * w j * (M * barrier p N (coord b₀ j)) =
        M * (|J a₀ k| * ∑ j : Fin N, |green h i₀ j| * w j * barrier p N (coord b₀ j)) := by
      intro k
      have h2 : ∑ j : Fin N, |green h i₀ j| * w j * (M * barrier p N (coord b₀ j)) =
          M * ∑ j : Fin N, |green h i₀ j| * w j * barrier p N (coord b₀ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h2]; ring
    rw [Finset.sum_congr rfl fun k _ => h1 k, ← Finset.mul_sum, ← Finset.sum_mul]
  have hv0_norm : ‖v a₀ (coord b₀ i₀)‖ = M * barrier p N (coord b₀ i₀) := by
    change M = ‖v a₀ (coord b₀ i₀)‖ / barrier p N (coord b₀ i₀) at hM_eq
    exact (div_eq_iff (hbar_pos b₀ i₀).ne').mp hM_eq.symm
  have hcond0 := hcond a₀ b₀ i₀
  have hstrict : ‖z‖ * (M * barrier p N (coord b₀ i₀)) < M * barrier p N (coord b₀ i₀) := by
    calc ‖z‖ * (M * barrier p N (coord b₀ i₀))
        = ‖z‖ * ‖v a₀ (coord b₀ i₀)‖ := by rw [hv0_norm]
      _ = ‖action J h w v a₀ b₀ i₀‖ := h_norm
      _ ≤ _ := h_action_le
      _ = M * ((((N : ℝ) - i₀.val) / ((N : ℝ) + 1)) * barrier p N (b₀.val * N) +
            (((i₀.val : ℝ) + 1) / ((N : ℝ) + 1)) * barrier p N (b₀.val * N + N + 1) +
            (∑ k : Fin d, |J a₀ k|) *
              ∑ j : Fin N, |green h i₀ j| * w j * barrier p N (coord b₀ j)) := by
          rw [h_sum_fact]; ring
      _ = M * (barrier p N (coord b₀ i₀) - ((i₀.val : ℝ) + 1) * ((N : ℝ) - i₀.val) +
            (∑ k : Fin d, |J a₀ k|) *
              ∑ j : Fin N, |green h i₀ j| * w j * barrier p N (coord b₀ j)) := by
          rw [hbar_interp]
      _ < M * barrier p N (coord b₀ i₀) := by
          have hmb : 0 < M := hM_pos
          nlinarith
  have hmb_pos : 0 < M * barrier p N (coord b₀ i₀) := mul_pos hM_pos (hbar_pos b₀ i₀)
  exact (mul_lt_iff_lt_one_left hmb_pos).mp hstrict
