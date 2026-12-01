import OMAStatements.S_mo_357797

namespace OMA.P_mo_357797

open Filter

private lemma metric_uniformContinuous_of_lipschitz_one {X : Type*} [MetricSpace X]
    (φ : X → ℝ) (hφ : ∀ x x' : X, φ x ≤ φ x' + dist x x') :
    UniformContinuous φ := by
  rw [Metric.uniformContinuous_iff]
  intro δ hδ
  refine ⟨δ, hδ, fun {x x'} hxx' => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 : φ x - φ x' ≤ dist x x' := by linarith [hφ x x']
  have h2 : φ x' - φ x ≤ dist x x' := by
    have := hφ x' x
    rw [dist_comm] at this
    linarith
  constructor <;> linarith

theorem main_proof :
    ∀ (X : Type) [MetricSpace X] (F : ℕ → X → X) (f : X → X),
      (∀ n, Continuous (F n)) →
      (∀ φ : X → ℝ, UniformContinuous φ →
        TendstoUniformly (fun n => φ ∘ F n) (φ ∘ f) Filter.atTop) →
      TendstoUniformly F f Filter.atTop := by
  intro X _ F f _ hφ_unif
  by_contra hnot
  rw [Metric.tendstoUniformly_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hcof : ∀ N : ℕ, ∃ n ≥ N, ∃ x : X, ε ≤ dist (f x) (F n x) :=
    Filter.frequently_atTop.mp hfreq
  let S : Set ℕ := {n : ℕ | ∃ x : X, ε ≤ dist (f x) (F n x)}
  have hScof : ∀ N : ℕ, ∃ n ≥ N, n ∈ S := hcof
  obtain ⟨n0, _, x0, _⟩ := hScof 0
  classical
  let x : ℕ → X := fun n => if h : n ∈ S then h.choose else x0
  let y : ℕ → X := fun n => F n (x n)
  let z : ℕ → X := fun n => f (x n)
  have hx_spec : ∀ {n : ℕ}, n ∈ S → ε ≤ dist (z n) (y n) := by
    intro n hn
    change ε ≤ dist (f (x n)) (F n (x n))
    simp only [x, dif_pos hn]
    exact hn.choose_spec
  by_cases hA : ∃ p : X, ∀ N : ℕ, ∃ n ≥ N, n ∈ S ∧ dist (y n) p < ε / 3
  · obtain ⟨p, hp⟩ := hA
    let φ : X → ℝ := fun w => dist w p
    have hφ_uc : UniformContinuous φ :=
      metric_uniformContinuous_of_lipschitz_one φ fun w w' => by
        dsimp [φ]
        linarith [dist_triangle w w' p]
    have htu := (Metric.tendstoUniformly_iff.mp (hφ_unif φ hφ_uc)) (ε / 3) (by positivity)
    rw [Filter.eventually_atTop] at htu
    obtain ⟨N, hN⟩ := htu
    obtain ⟨n, hnN, hnS, hynp⟩ := hp N
    have hzn_yn := hx_spec hnS
    have htri : dist (z n) (y n) ≤ dist (z n) p + dist p (y n) := dist_triangle (z n) p (y n)
    rw [dist_comm p (y n)] at htri
    have hznp : 2 * ε / 3 < dist (z n) p := by linarith
    have hnear := hN n hnN (x n)
    change dist (dist (z n) p) (dist (y n) p) < ε / 3 at hnear
    rw [Real.dist_eq] at hnear
    have hlt := (abs_lt.mp hnear).2
    linarith
  by_cases hB : ∃ p : X, ∀ N : ℕ, ∃ n ≥ N, n ∈ S ∧ dist (z n) p < ε / 3
  · obtain ⟨p, hp⟩ := hB
    let φ : X → ℝ := fun w => dist w p
    have hφ_uc : UniformContinuous φ :=
      metric_uniformContinuous_of_lipschitz_one φ fun w w' => by
        dsimp [φ]
        linarith [dist_triangle w w' p]
    have htu := (Metric.tendstoUniformly_iff.mp (hφ_unif φ hφ_uc)) (ε / 3) (by positivity)
    rw [Filter.eventually_atTop] at htu
    obtain ⟨N, hN⟩ := htu
    obtain ⟨n, hnN, hnS, hznp⟩ := hp N
    have hzn_yn := hx_spec hnS
    have htri : dist (z n) (y n) ≤ dist (z n) p + dist p (y n) := dist_triangle (z n) p (y n)
    rw [dist_comm p (y n)] at htri
    have hynp : 2 * ε / 3 < dist (y n) p := by linarith
    have hnear := hN n hnN (x n)
    change dist (dist (z n) p) (dist (y n) p) < ε / 3 at hnear
    rw [Real.dist_eq] at hnear
    have hlt := (abs_lt.mp hnear).1
    linarith
  · push Not at hA hB
    have hsep : ∀ p : X, ∃ N : ℕ, ∀ n ≥ N, n ∈ S →
        ε / 3 ≤ dist (y n) p ∧ ε / 3 ≤ dist (z n) p := by
      intro p
      obtain ⟨N1, hN1⟩ := hA p
      obtain ⟨N2, hN2⟩ := hB p
      refine ⟨max N1 N2, fun n hn hnS => ?_⟩
      exact ⟨hN1 n (le_trans (le_max_left _ _) hn) hnS,
        hN2 n (le_trans (le_max_right _ _) hn) hnS⟩
    let bound : X → ℕ := fun p => (hsep p).choose
    have hbound : ∀ (p : X) (n : ℕ), bound p ≤ n → n ∈ S →
        ε / 3 ≤ dist (y n) p ∧ ε / 3 ≤ dist (z n) p :=
      fun p => (hsep p).choose_spec
    let listBound : List ℕ → ℕ :=
      List.foldr (fun b acc => max (max (bound (y b)) (bound (z b))) acc) 0
    have hlistBound : ∀ (L : List ℕ) (b : ℕ), b ∈ L →
        max (bound (y b)) (bound (z b)) ≤ listBound L := by
      intro L
      induction L with
      | nil => intro b hb; cases hb
      | cons a L ih =>
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hbL
          · exact le_max_left _ _
          · exact le_trans (ih b hbL) (le_max_right _ _)
    let chooseNext : List ℕ → ℕ → ℕ := fun L m => (hScof (max m (listBound L))).choose
    have hchooseNext_ge : ∀ L m, max m (listBound L) ≤ chooseNext L m :=
      fun L m => (hScof (max m (listBound L))).choose_spec.1
    have hchooseNext_mem : ∀ L m, chooseNext L m ∈ S :=
      fun L m => (hScof (max m (listBound L))).choose_spec.2
    let prefixes : ℕ → List ℕ :=
      Nat.rec [] (fun m acc => chooseNext acc m :: acc)
    let k : ℕ → ℕ := fun m => chooseNext (prefixes m) m
    have hk_mem : ∀ m, k m ∈ S := fun m => hchooseNext_mem (prefixes m) m
    have hk_ge : ∀ m, m ≤ k m := fun m => le_trans (le_max_left _ _) (hchooseNext_ge _ _)
    have hk_in_prefixes : ∀ {i m : ℕ}, i < m → k i ∈ prefixes m := by
      intro i m him
      induction m with
      | zero => omega
      | succ m ih =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp him with hlt | rfl
          · exact List.mem_cons_of_mem _ (ih hlt)
          · change k i ∈ chooseNext (prefixes i) i :: prefixes i
            exact List.mem_cons_self
    have hk_sep : ∀ i j : ℕ, ε / 3 ≤ dist (z (k j)) (y (k i)) := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hi_mem := hk_in_prefixes hij
        have hlb := le_trans (hlistBound (prefixes j) (k i) hi_mem)
          (le_trans (le_max_right _ _) (hchooseNext_ge (prefixes j) j))
        exact (hbound (y (k i)) (k j) (le_trans (le_max_left _ _) hlb) (hk_mem j)).2
      · have := hx_spec (hk_mem i)
        linarith
      · have hj_mem := hk_in_prefixes hji
        have hlb := le_trans (hlistBound (prefixes i) (k j) hj_mem)
          (le_trans (le_max_right _ _) (hchooseNext_ge (prefixes i) i))
        have hdist := (hbound (z (k j)) (k i) (le_trans (le_max_right _ _) hlb) (hk_mem i)).1
        rwa [dist_comm] at hdist
    let g : ℕ → X → ℝ := fun i w => max 0 (ε / 3 - dist w (y (k i)))
    have hg_bdd : ∀ w : X, BddAbove (Set.range fun i => g i w) := by
      intro w
      refine ⟨ε / 3, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact max_le (by linarith) (sub_le_self _ dist_nonneg)
    have hg_lip : ∀ (i : ℕ) (w w' : X), g i w ≤ g i w' + dist w w' := by
      intro i w w'
      dsimp [g]
      apply max_le
      · have : 0 ≤ max 0 (ε / 3 - dist w' (y (k i))) := le_max_left _ _
        linarith [dist_nonneg (x := w) (y := w')]
      · have htri := dist_triangle w' w (y (k i))
        rw [dist_comm w' w] at htri
        have := le_max_right (0 : ℝ) (ε / 3 - dist w' (y (k i)))
        linarith
    let φ : X → ℝ := fun w => ⨆ i : ℕ, g i w
    have hφ_uc : UniformContinuous φ :=
      metric_uniformContinuous_of_lipschitz_one φ fun w w' => by
        dsimp [φ]
        exact ciSup_le fun i => by linarith [hg_lip i w w', le_ciSup (hg_bdd w') i]
    have htu := (Metric.tendstoUniformly_iff.mp (hφ_unif φ hφ_uc)) (ε / 3) (by positivity)
    rw [Filter.eventually_atTop] at htu
    obtain ⟨N, hN⟩ := htu
    have hnear := hN (k N) (hk_ge N) (x (k N))
    change dist (φ (z (k N))) (φ (y (k N))) < ε / 3 at hnear
    have hφ_y : ε / 3 ≤ φ (y (k N)) := by
      have h1 : g N (y (k N)) ≤ φ (y (k N)) := le_ciSup (hg_bdd (y (k N))) N
      have h2 : g N (y (k N)) = ε / 3 := by
        dsimp [g]
        rw [dist_self, sub_zero]
        exact max_eq_right (by linarith)
      linarith
    have hφ_z : φ (z (k N)) = 0 := by
      apply le_antisymm
      · refine ciSup_le fun i => ?_
        dsimp [g]
        exact max_le le_rfl (sub_nonpos.mpr (hk_sep i N))
      · have h1 : g 0 (z (k N)) ≤ φ (z (k N)) := le_ciSup (hg_bdd (z (k N))) 0
        have h2 : 0 ≤ g 0 (z (k N)) := le_max_left _ _
        linarith
    rw [hφ_z, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at hnear
    linarith

end OMA.P_mo_357797

theorem OMA.solution : type_of% @OMA.S_mo_357797.main :=
  OMA.P_mo_357797.main_proof
