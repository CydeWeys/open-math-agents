import OMAStatements.S_mo_317291

namespace OMA.D_mo_317291

open Set Filter OMA.S_mo_317291
open scoped Topology Cardinal Classical

noncomputable def pt (n : ℕ) : ℝ := (1 : ℝ) / ((n : ℝ) + 1)

def D : Set ℝ := (Set.range pt)ᶜ

lemma pt_notMem_D (n : ℕ) : pt n ∉ D := by
  simp [D]

lemma zero_mem_D : (0 : ℝ) ∈ D := by
  simp only [D, Set.mem_compl_iff, Set.mem_range, not_exists]
  intro n h
  have hpos : (0 : ℝ) < pt n := by dsimp [pt]; positivity
  linarith

lemma dense_D : Dense D := by
  rw [Metric.dense_iff]
  intro x r hr
  have hunc : ¬ (Set.Ioo (x - r) (x + r)).Countable := by
    intro hc
    have hlt : #(Set.Ioo (x - r) (x + r)) ≤ ℵ₀ := hc.le_aleph0
    have heq : #(Set.Ioo (x - r) (x + r)) = 𝔠 := Cardinal.mk_Ioo_real (by linarith)
    rw [heq] at hlt
    exact (Cardinal.aleph0_lt_continuum).not_ge hlt
  have hdiff : ¬ (Set.Ioo (x - r) (x + r) \ Set.range pt).Countable := by
    intro hc
    have hsub : Set.Ioo (x - r) (x + r) ⊆ (Set.Ioo (x - r) (x + r) \ Set.range pt) ∪ Set.range pt :=
      fun y hy => by by_cases h : y ∈ Set.range pt <;> [exact Or.inr h; exact Or.inl ⟨hy, h⟩]
    exact hunc ((hc.union (Set.countable_range pt)).mono hsub)
  have hne : (Set.Ioo (x - r) (x + r) \ Set.range pt).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hdiff (h ▸ Set.countable_empty)
  rcases hne with ⟨y, hyI, hyD⟩
  refine ⟨y, ?_, hyD⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hyI.1], by linarith [hyI.2]⟩

lemma not_isOpen_D : ¬ IsOpen D := by
  intro ho
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho 0 zero_mem_D
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  have hn_mem : pt n ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by dsimp [pt]; positivity)]
    refine lt_of_le_of_lt ?_ hn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact pt_notMem_D n (hsub hn_mem)

abbrev A (x : ℝ) : Type := Fin (if x ∈ D then 1 else 2) → ℂ

noncomputable instance instNonUnitalCStarA (x : ℝ) : NonUnitalCStarAlgebra (A x) :=
  inferInstanceAs (NonUnitalCStarAlgebra (Fin (if x ∈ D then 1 else 2) → ℂ))

lemma rank_A_mem {x : ℝ} (hx : x ∈ D) : Module.rank ℂ (A x) = 1 := by
  simp only [A, hx, ↓reduceIte, rank_fun']
  norm_num

lemma rank_A_notMem {x : ℝ} (hx : x ∉ D) : 1 < Module.rank ℂ (A x) := by
  simp only [A, hx, ↓reduceIte, rank_fun']
  norm_num

def c0 (x : ℝ) (v : A x) : ℂ := v ⟨0, by split_ifs <;> omega⟩

def c1 (n : ℕ) (v : A (pt n)) : ℂ := v ⟨1, by rw [if_neg (pt_notMem_D n)]; omega⟩

lemma c0_le_norm (x : ℝ) (v : A x) : ‖c0 x v‖ ≤ ‖v‖ :=
  norm_le_pi_norm v ⟨0, by split_ifs <;> omega⟩

lemma c1_le_norm (n : ℕ) (v : A (pt n)) : ‖c1 n v‖ ≤ ‖v‖ :=
  norm_le_pi_norm v ⟨1, by rw [if_neg (pt_notMem_D n)]; omega⟩

noncomputable def Γ : NonUnitalStarSubalgebra ℂ (∀ x, A x) where
  carrier := {s | Continuous (fun x => c0 x (s x)) ∧
    Tendsto (fun n => c1 n (s (pt n))) atTop (𝓝 0)}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · have h0 : (fun x => c0 x ((a * b) x)) = fun x => c0 x (a x) * c0 x (b x) := rfl
      rw [h0]
      exact ha.1.mul hb.1
    · have h1 : (fun n => c1 n ((a * b) (pt n))) =
          fun n => c1 n (a (pt n)) * c1 n (b (pt n)) := rfl
      rw [h1]
      simpa using ha.2.mul hb.2
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · have h0 : (fun x => c0 x ((a + b) x)) = fun x => c0 x (a x) + c0 x (b x) := rfl
      rw [h0]
      exact ha.1.add hb.1
    · have h1 : (fun n => c1 n ((a + b) (pt n))) =
          fun n => c1 n (a (pt n)) + c1 n (b (pt n)) := rfl
      rw [h1]
      simpa using ha.2.add hb.2
  zero_mem' := ⟨continuous_const, tendsto_const_nhds⟩
  smul_mem' r a ha := by
    refine ⟨?_, ?_⟩
    · have h0 : (fun x => c0 x ((r • a) x)) = fun x => r * c0 x (a x) := rfl
      rw [h0]
      exact continuous_const.mul ha.1
    · have h1 : (fun n => c1 n ((r • a) (pt n))) = fun n => r * c1 n (a (pt n)) := rfl
      rw [h1]
      simpa using tendsto_const_nhds.mul ha.2
  star_mem' {a} ha := by
    refine ⟨?_, ?_⟩
    · have h0 : (fun x => c0 x ((star a) x)) = fun x => star (c0 x (a x)) := rfl
      rw [h0]
      exact ha.1.star
    · have h1 : (fun n => c1 n ((star a) (pt n))) = fun n => star (c1 n (a (pt n))) := rfl
      rw [h1]
      simpa using ha.2.star

lemma pt_inj : Function.Injective pt := by
  intro m n h
  dsimp [pt] at h
  have h1 : (m : ℝ) + 1 = (n : ℝ) + 1 := by
    have := congr_arg Inv.inv h
    simpa [one_div] using this
  exact_mod_cast (add_right_cancel h1)

lemma tendsto_pt_zero : Tendsto pt atTop (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by dsimp [pt]; positivity)]
  dsimp [pt]
  refine lt_of_le_of_lt ?_ hN
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)

lemma norm_A_mem {x : ℝ} (hx : x ∈ D) (v : A x) : ‖v‖ = ‖c0 x v‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (c0 x v))]
    intro i
    have hlt : i.val < 1 := by simpa [hx] using i.isLt
    have hi0 : i.val = 0 := by omega
    have hi : i = ⟨0, by rw [if_pos hx]; omega⟩ := Fin.ext hi0
    rw [hi]
    rfl
  · exact c0_le_norm x v

lemma norm_A_lt_of_notMem {n : ℕ} (v : A (pt n)) {r : ℝ} (hr0 : 0 < r)
    (h0 : ‖c0 (pt n) v‖ < r) (h1 : ‖c1 n v‖ < r) : ‖v‖ < r := by
  rw [pi_norm_lt_iff hr0]
  intro i
  have hlt : i.val < 2 := by simpa [pt_notMem_D n] using i.isLt
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0i | h1i
  · have hi0 : i.val = 0 := by omega
    have hi : i = ⟨0, by rw [if_neg (pt_notMem_D n)]; omega⟩ := Fin.ext hi0
    simpa [c0, hi] using h0
  · have hi : i = ⟨1, by rw [if_neg (pt_notMem_D n)]; omega⟩ := Fin.ext h1i
    simpa [c1, hi] using h1

lemma isUpperField_Γ : IsUpperField (X := ℝ) (A := A) Γ := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have huniv : range (fun s : Γ => s.1 x) = Set.univ := by
      ext v
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      by_cases hx : x ∈ D
      · let s : ∀ y, A y := fun y i => if i.val = 0 then c0 x v else 0
        have hsΓ : s ∈ Γ := by
          refine ⟨?_, ?_⟩
          · have h0 : (fun y => c0 y (s y)) = fun _ => c0 x v := funext fun _ => rfl
            rw [h0]
            exact continuous_const
          · have h1 : (fun n => c1 n (s (pt n))) = fun _ => 0 := funext fun _ => rfl
            rw [h1]
            exact tendsto_const_nhds
        refine ⟨⟨s, hsΓ⟩, ?_⟩
        ext i
        have hlt : i.val < 1 := by simpa [hx] using i.isLt
        have hi0 : i.val = 0 := by omega
        have hi : i = ⟨0, by rw [if_pos hx]; omega⟩ := Fin.ext hi0
        simp [s, c0, hi0, hi]
      · have hx_range : x ∈ Set.range pt := by simpa [D] using hx
        rcases hx_range with ⟨m, rfl⟩
        let s : ∀ y, A y := fun y i =>
          if i.val = 0 then c0 (pt m) v else if y = pt m then c1 m v else 0
        have hsΓ : s ∈ Γ := by
          refine ⟨?_, ?_⟩
          · have h0 : (fun y => c0 y (s y)) = fun _ => c0 (pt m) v := funext fun _ => rfl
            rw [h0]
            exact continuous_const
          · refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun n hn => ?_
            have hne : pt n ≠ pt m := fun heq => by
              have := pt_inj heq
              omega
            change (if (1 : ℕ) = 0 then c0 (pt m) v else if pt n = pt m then c1 m v else 0) = 0
            simp [hne]
        refine ⟨⟨s, hsΓ⟩, ?_⟩
        ext i
        have hlt : i.val < 2 := by simpa [pt_notMem_D m] using i.isLt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0i | h1i
        · have hi0 : i.val = 0 := by omega
          have hi : i = ⟨0, by rw [if_neg (pt_notMem_D m)]; omega⟩ := Fin.ext hi0
          simp [s, c0, hi0, hi]
        · have hi : i = ⟨1, by rw [if_neg (pt_notMem_D m)]; omega⟩ := Fin.ext h1i
          simp [s, c1, h1i, hi]
    rw [huniv]
    exact dense_univ
  · intro s hs x r hr
    have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
    have hc0x : ‖c0 x (s x)‖ < r := lt_of_le_of_lt (c0_le_norm x (s x)) hr
    have hU0 : ∀ᶠ y in 𝓝 x, ‖c0 y (s y)‖ < r :=
      (hs.1.norm.continuousAt).eventually (Iio_mem_nhds hc0x)
    by_cases hx0 : x = 0
    · subst hx0
      have hc1_ev : ∀ᶠ n in atTop, ‖c1 n (s (pt n))‖ < r := by
        have h := Metric.tendsto_atTop.mp hs.2 r hr0
        rw [Filter.eventually_atTop]
        rcases h with ⟨N, hN⟩
        exact ⟨N, fun n hn => by simpa [dist_zero_right] using hN n hn⟩
      rw [Filter.eventually_atTop] at hc1_ev
      rcases hc1_ev with ⟨N, hN⟩
      have hball : Metric.ball (0 : ℝ) (pt N) ∈ 𝓝 (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (by dsimp [pt]; positivity)
      filter_upwards [hU0, hball] with y hy0 hyball
      by_cases hyD : y ∈ D
      · rwa [norm_A_mem hyD]
      · have hy_range : y ∈ Set.range pt := by simpa [D] using hyD
        rcases hy_range with ⟨n, rfl⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by dsimp [pt]; positivity)] at hyball
        have hnN : N ≤ n := by
          by_contra hlt
          have hle : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : n + 1 ≤ N + 1)
          have hge : pt N ≤ pt n :=
            one_div_le_one_div_of_le (by positivity) hle
          linarith
        exact norm_A_lt_of_notMem (s (pt n)) hr0 hy0 (hN n hnN)
    · have hxpos : 0 < |x| / 2 := div_pos (abs_pos.mpr hx0) two_pos
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hxpos
      have hM_lt : pt M < |x| / 2 := by
        dsimp [pt]
        refine lt_of_le_of_lt ?_ hM
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      let F : Finset ℝ := ((Finset.range M).image pt).erase x
      have hF_closed : IsClosed (F : Set ℝ) := F.finite_toSet.isClosed
      have hxF : x ∉ (F : Set ℝ) := by simp [F]
      have hF_mem : (F : Set ℝ)ᶜ ∈ 𝓝 x := hF_closed.isOpen_compl.mem_nhds hxF
      have hball : Metric.ball x (|x| / 2) ∈ 𝓝 x := Metric.ball_mem_nhds x hxpos
      filter_upwards [hU0, hF_mem, hball] with y hy0 hyF hyball
      by_cases hyx : y = x
      · rwa [hyx]
      · have hyD : y ∈ D := by
          intro hy_notD
          have hy_range : y ∈ Set.range pt := by simpa [D] using hy_notD
          rcases hy_range with ⟨n, rfl⟩
          rw [Metric.mem_ball, Real.dist_eq] at hyball
          have hpt_gt : |x| / 2 < pt n := by
            have := abs_sub_abs_le_abs_sub x (pt n)
            rw [abs_sub_comm] at this
            have hpos_pt : 0 < pt n := by dsimp [pt]; positivity
            rw [abs_of_pos hpos_pt] at this
            linarith
          have hnM : n < M := by
            by_contra hge
            have hle : pt n ≤ pt M :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : M + 1 ≤ n + 1))
            linarith
          apply hyF
          simp only [F, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_image,
            Finset.mem_range, Set.mem_singleton_iff]
          exact ⟨⟨n, hnM, rfl⟩, hyx⟩
        rwa [norm_A_mem hyD]
  · intro s happrox
    refine ⟨?_, ?_⟩
    · rw [continuous_iff_continuousAt]
      intro x
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨t, htΓ, ht_near⟩ := happrox x (ε / 3) (by linarith)
      have ht_cont : ∀ᶠ y in 𝓝 x, ‖c0 y (t y) - c0 x (t x)‖ < ε / 3 := by
        have := (htΓ.1.continuousAt (x := x))
        rw [Metric.continuousAt_iff] at this
        obtain ⟨δ, hδ, hδ_prop⟩ := this (ε / 3) (by linarith)
        filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
        simpa [dist_eq_norm] using hδ_prop hy
      have hx_near : ‖c0 x (s x) - c0 x (t x)‖ < ε / 3 := by
        have hself : ‖s x - t x‖ < ε / 3 := ht_near.self_of_nhds
        have hc0_sub : c0 x (s x) - c0 x (t x) = c0 x (s x - t x) := rfl
        rw [hc0_sub]
        exact lt_of_le_of_lt (c0_le_norm x _) hself
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (ht_near.and ht_cont)
      refine ⟨δ, hδ, fun {y} hy => ?_⟩
      obtain ⟨hsy, hty⟩ := hδ_sub hy
      have hy_c0 : ‖c0 y (s y) - c0 y (t y)‖ < ε / 3 := by
        have hc0_sub : c0 y (s y) - c0 y (t y) = c0 y (s y - t y) := rfl
        rw [hc0_sub]
        exact lt_of_le_of_lt (c0_le_norm y _) hsy
      rw [dist_eq_norm]
      calc
        ‖c0 y (s y) - c0 x (s x)‖
            = ‖(c0 y (s y) - c0 y (t y)) + ((c0 y (t y) - c0 x (t x)) +
                (c0 x (t x) - c0 x (s x)))‖ := by ring_nf
        _ ≤ ‖c0 y (s y) - c0 y (t y)‖ + ‖(c0 y (t y) - c0 x (t x)) +
              (c0 x (t x) - c0 x (s x))‖ := norm_add_le _ _
        _ ≤ ‖c0 y (s y) - c0 y (t y)‖ + (‖c0 y (t y) - c0 x (t x)‖ +
              ‖c0 x (t x) - c0 x (s x)‖) := add_le_add (le_refl _) (norm_add_le _ _)
        _ < ε / 3 + (ε / 3 + ε / 3) := by
            rw [norm_sub_rev (c0 x (t x)) (c0 x (s x))]
            linarith
        _ = ε := by ring
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨t, htΓ, ht_near⟩ := happrox 0 (ε / 2) (by linarith)
      have hpt_near : ∀ᶠ n in atTop, ‖s (pt n) - t (pt n)‖ < ε / 2 :=
        tendsto_pt_zero.eventually ht_near
      have ht_zero : ∀ᶠ n in atTop, ‖c1 n (t (pt n))‖ < ε / 2 := by
        have h := Metric.tendsto_atTop.mp htΓ.2 (ε / 2) (half_pos hε)
        rw [Filter.eventually_atTop]
        rcases h with ⟨N, hN⟩
        exact ⟨N, fun n hn => by simpa [dist_zero_right] using hN n hn⟩
      rw [Filter.eventually_atTop] at hpt_near ht_zero
      rcases hpt_near with ⟨N₁, hN₁⟩
      rcases ht_zero with ⟨N₂, hN₂⟩
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [dist_zero_right]
      have h1 : ‖c1 n (s (pt n)) - c1 n (t (pt n))‖ < ε / 2 := by
        have hc1_sub : c1 n (s (pt n)) - c1 n (t (pt n)) = c1 n (s (pt n) - t (pt n)) := rfl
        rw [hc1_sub]
        exact lt_of_le_of_lt (c1_le_norm n _) (hN₁ n (le_trans (le_max_left _ _) hn))
      have h2 : ‖c1 n (t (pt n))‖ < ε / 2 := hN₂ n (le_trans (le_max_right _ _) hn)
      calc
        ‖c1 n (s (pt n))‖ = ‖(c1 n (s (pt n)) - c1 n (t (pt n))) + c1 n (t (pt n))‖ := by ring_nf
        _ ≤ ‖c1 n (s (pt n)) - c1 n (t (pt n))‖ + ‖c1 n (t (pt n))‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε

end OMA.D_mo_317291

theorem OMA.solution : type_of% @OMA.S_mo_317291.main := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance,
    OMA.D_mo_317291.A, OMA.D_mo_317291.instNonUnitalCStarA,
    OMA.D_mo_317291.Γ, OMA.D_mo_317291.D,
    OMA.D_mo_317291.isUpperField_Γ,
    OMA.D_mo_317291.dense_D,
    OMA.D_mo_317291.not_isOpen_D,
    fun _ hx => OMA.D_mo_317291.rank_A_mem hx,
    fun _ hx => OMA.D_mo_317291.rank_A_notMem hx⟩
