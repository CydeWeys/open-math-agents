import OMAStatements.S_mo_115457

open OMA.S_mo_115457

section Helpers

open Classical

private noncomputable def bipEdges {m : ℕ} (G : SimpleGraph (Fin m))
    (A B : Finset (Fin m)) : ℕ :=
  ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card

private lemma bipEdges_comm {m : ℕ} (G : SimpleGraph (Fin m)) (A B : Finset (Fin m)) :
    bipEdges G A B = bipEdges G B A := by
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, (G.adj_comm _ _).mp hp.2⟩
  · intro p₁ _ p₂ _ h
    ext <;> simp_all
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1),
      by simp [Finset.mem_filter, Finset.mem_product, hp.1.1, hp.1.2, (G.adj_comm _ _).mp hp.2], rfl⟩

private lemma bipEdges_union_left {m : ℕ} (G : SimpleGraph (Fin m))
    {A₁ A₂ B : Finset (Fin m)} (hdisj : Disjoint A₁ A₂) :
    bipEdges G (A₁ ∪ A₂) B = bipEdges G A₁ B + bipEdges G A₂ B := by
  unfold bipEdges
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  exact ((Finset.disjoint_product.mpr (Or.inl hdisj)).mono_left (Finset.filter_subset _ _)).mono_right
    (Finset.filter_subset _ _)

private lemma bipEdges_union_right {m : ℕ} (G : SimpleGraph (Fin m))
    {A B₁ B₂ : Finset (Fin m)} (hdisj : Disjoint B₁ B₂) :
    bipEdges G A (B₁ ∪ B₂) = bipEdges G A B₁ + bipEdges G A B₂ := by
  rw [bipEdges_comm, bipEdges_union_left G hdisj, bipEdges_comm G B₁ A, bipEdges_comm G B₂ A]

private lemma cutEdges_eq_bipEdges {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (S : Finset (Fin m)) : cutEdges G S = bipEdges G S Sᶜ := by
  unfold cutEdges bipEdges
  congr 1
  ext p
  simp

private noncomputable def disc {m : ℕ} (G : SimpleGraph (Fin m))
    (A B : Finset (Fin m)) : ℝ :=
  (bipEdges G A B : ℝ) - (A.card : ℝ) * (B.card : ℝ) / 2

private lemma abs_disc_le_cutDisc {m : ℕ} (G : SimpleGraph (Fin m)) {A B : Finset (Fin m)}
    (hdisj : Disjoint A B) :
    |disc G A B| ≤ (3 / 2 : ℝ) * cutDisc G := by
  have hAc : Aᶜ = B ∪ (A ∪ B)ᶜ := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_union]
    have hx := Finset.disjoint_left.mp hdisj
    tauto
  have hBc : Bᶜ = A ∪ (A ∪ B)ᶜ := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_union]
    have hx := Finset.disjoint_right.mp hdisj
    tauto
  have hdisjA : Disjoint B (A ∪ B)ᶜ :=
    Disjoint.mono_left Finset.subset_union_right disjoint_compl_right
  have hdisjB : Disjoint A (A ∪ B)ᶜ :=
    Disjoint.mono_left Finset.subset_union_left disjoint_compl_right
  have heA : bipEdges G A Aᶜ = bipEdges G A B + bipEdges G A (A ∪ B)ᶜ := by
    rw [hAc, bipEdges_union_right G hdisjA]
  have heB : bipEdges G B Bᶜ = bipEdges G B A + bipEdges G B (A ∪ B)ᶜ := by
    rw [hBc, bipEdges_union_right G hdisjB]
  have heAB : bipEdges G (A ∪ B) (A ∪ B)ᶜ = bipEdges G A (A ∪ B)ᶜ + bipEdges G B (A ∪ B)ᶜ :=
    bipEdges_union_left G hdisj
  have hcA : Aᶜ.card = B.card + (A ∪ B)ᶜ.card := by
    rw [hAc, Finset.card_union_of_disjoint hdisjA]
  have hcB : Bᶜ.card = A.card + (A ∪ B)ᶜ.card := by
    rw [hBc, Finset.card_union_of_disjoint hdisjB]
  have hcAB : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hdisc_eq : 2 * disc G A B = disc G A Aᶜ + disc G B Bᶜ - disc G (A ∪ B) (A ∪ B)ᶜ := by
    simp only [disc, heA, heB, heAB, bipEdges_comm G B A, hcA, hcB, hcAB]
    push_cast
    ring
  have hle : ∀ S : Finset (Fin m), |disc G S Sᶜ| ≤ cutDisc G := fun S => by
    unfold disc cutDisc
    rw [← cutEdges_eq_bipEdges G S]
    exact Finset.le_sup' (fun T : Finset (Fin m) =>
      |(cutEdges G T : ℝ) - (T.card : ℝ) * (Tᶜ.card : ℝ) / 2|) (Finset.mem_univ S)
  have h1 := hle A
  have h2 := hle B
  have h3 := hle (A ∪ B)
  have htri : |2 * disc G A B| ≤ |disc G A Aᶜ| + |disc G B Bᶜ| + |disc G (A ∪ B) (A ∪ B)ᶜ| := by
    rw [hdisc_eq]
    calc
      |disc G A Aᶜ + disc G B Bᶜ - disc G (A ∪ B) (A ∪ B)ᶜ|
          ≤ |disc G A Aᶜ + disc G B Bᶜ| + |disc G (A ∪ B) (A ∪ B)ᶜ| := abs_sub _ _
      _ ≤ |disc G A Aᶜ| + |disc G B Bᶜ| + |disc G (A ∪ B) (A ∪ B)ᶜ| := by
        gcongr; exact abs_add_le _ _
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  linarith

private def sgn (b : Bool) : ℝ := if b then 1 else -1

private lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

private def flipBool {m : ℕ} (u : Fin m) (s : Fin m → Bool) : Fin m → Bool :=
  fun i => if i = u then !s i else s i

private lemma flipBool_involutive {m : ℕ} (u : Fin m) : Function.Involutive (flipBool u) := by
  intro s
  ext i
  dsimp [flipBool]
  split_ifs <;> simp

private lemma sgn_flipBool_self {m : ℕ} (u : Fin m) (s : Fin m → Bool) :
    sgn (flipBool u s u) = -sgn (s u) := by
  dsimp [flipBool, sgn]
  rw [if_pos rfl]
  cases s u <;> norm_num

private lemma sgn_flipBool_ne {m : ℕ} {u i : Fin m} (h : i ≠ u) (s : Fin m → Bool) :
    sgn (flipBool u s i) = sgn (s i) := by
  dsimp [flipBool]
  rw [if_neg h]

private lemma sum_eq_zero_of_flipBool_neg {m : ℕ} (u : Fin m) (f : (Fin m → Bool) → ℝ)
    (hf : ∀ s, f (flipBool u s) = -f s) : ∑ s : Fin m → Bool, f s = 0 := by
  have h1 : ∑ s : Fin m → Bool, f (flipBool u s) = ∑ s : Fin m → Bool, f s :=
    Fintype.sum_bijective (flipBool u) (flipBool_involutive u).bijective _ _ (fun _ => rfl)
  have h2 : ∑ s : Fin m → Bool, f (flipBool u s) = -∑ s : Fin m → Bool, f s := by
    simp [hf, Finset.sum_neg_distrib]
  linarith

private lemma sum_sgn_pair {m : ℕ} (u₁ u₂ : Fin m) :
    ∑ s : Fin m → Bool, sgn (s u₁) * sgn (s u₂) =
      if u₁ = u₂ then (2 : ℝ) ^ m else 0 := by
  split_ifs with h
  · subst h
    simp [sgn_sq, Fintype.card_bool]
  · refine sum_eq_zero_of_flipBool_neg u₁ _ fun s => ?_
    rw [sgn_flipBool_self, sgn_flipBool_ne (Ne.symm h)]
    ring

private lemma sum_sgn_quad_le {m : ℕ} (c : Fin m → ℝ) (hc : ∀ u, c u * c u = 1 / 4)
    (u₁ u₂ u₃ u₄ : Fin m) :
    (c u₁ * c u₂ * c u₃ * c u₄) *
        ∑ s : Fin m → Bool, sgn (s u₁) * sgn (s u₂) * sgn (s u₃) * sgn (s u₄) ≤
      (if u₁ = u₂ ∧ u₃ = u₄ then (2 : ℝ) ^ m / 16 else 0) +
      (if u₁ = u₃ ∧ u₂ = u₄ then (2 : ℝ) ^ m / 16 else 0) +
      (if u₁ = u₄ ∧ u₂ = u₃ then (2 : ℝ) ^ m / 16 else 0) := by
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ m / 16 := by positivity
  by_cases h12 : u₁ = u₂
  · subst h12
    have hsq : ∀ s : Fin m → Bool,
        sgn (s u₁) * sgn (s u₁) * sgn (s u₃) * sgn (s u₄) = sgn (s u₃) * sgn (s u₄) := fun s => by
      rw [sgn_sq, one_mul]
    simp_rw [hsq, sum_sgn_pair]
    by_cases h34 : u₃ = u₄
    · subst h34
      have hcc : c u₁ * c u₁ * c u₃ * c u₃ = 1 / 16 := by
        calc c u₁ * c u₁ * c u₃ * c u₃ = (c u₁ * c u₁) * (c u₃ * c u₃) := by ring
          _ = (1 / 4) * (1 / 4) := by rw [hc u₁, hc u₃]
          _ = 1 / 16 := by norm_num
      rw [if_pos rfl, hcc]
      split_ifs <;> simp_all <;> linarith
    · rw [if_neg h34, mul_zero]
      have hne1 : ¬(u₁ = u₃ ∧ u₁ = u₄) := fun ⟨a, b⟩ => h34 (a.symm.trans b)
      have hne2 : ¬(u₁ = u₄ ∧ u₁ = u₃) := fun ⟨a, b⟩ => h34 (b.symm.trans a)
      rw [if_neg (fun ⟨_, b⟩ => h34 b), if_neg hne1, if_neg hne2]
      norm_num
  · by_cases h13 : u₁ = u₃
    · subst h13
      have hsq : ∀ s : Fin m → Bool,
          sgn (s u₁) * sgn (s u₂) * sgn (s u₁) * sgn (s u₄) = sgn (s u₂) * sgn (s u₄) := fun s => by
        calc sgn (s u₁) * sgn (s u₂) * sgn (s u₁) * sgn (s u₄)
            = (sgn (s u₁) * sgn (s u₁)) * (sgn (s u₂) * sgn (s u₄)) := by ring
          _ = sgn (s u₂) * sgn (s u₄) := by rw [sgn_sq, one_mul]
      simp_rw [hsq, sum_sgn_pair]
      by_cases h24 : u₂ = u₄
      · subst h24
        have hcc : c u₁ * c u₂ * c u₁ * c u₂ = 1 / 16 := by
          calc c u₁ * c u₂ * c u₁ * c u₂ = (c u₁ * c u₁) * (c u₂ * c u₂) := by ring
            _ = (1 / 4) * (1 / 4) := by rw [hc u₁, hc u₂]
            _ = 1 / 16 := by norm_num
        have hmid : (if True ∧ u₂ = u₂ then (2 : ℝ) ^ m / 16 else 0) = (2 : ℝ) ^ m / 16 :=
          if_pos ⟨trivial, rfl⟩
        rw [hmid, if_pos rfl, hcc]
        split_ifs <;> linarith
      · rw [if_neg h24, mul_zero]
        have hne1 : ¬(u₁ = u₂ ∧ u₁ = u₄) := fun ⟨a, _⟩ => h12 a
        have hne3 : ¬(u₁ = u₄ ∧ u₂ = u₁) := fun ⟨_, b⟩ => h12 b.symm
        rw [if_neg hne1, if_neg (fun ⟨_, b⟩ => h24 b), if_neg hne3]
        norm_num
    · by_cases h14 : u₁ = u₄
      · subst h14
        have hsq : ∀ s : Fin m → Bool,
            sgn (s u₁) * sgn (s u₂) * sgn (s u₃) * sgn (s u₁) = sgn (s u₂) * sgn (s u₃) :=
          fun s => by
            calc sgn (s u₁) * sgn (s u₂) * sgn (s u₃) * sgn (s u₁)
                = (sgn (s u₁) * sgn (s u₁)) * (sgn (s u₂) * sgn (s u₃)) := by ring
              _ = sgn (s u₂) * sgn (s u₃) := by rw [sgn_sq, one_mul]
        simp_rw [hsq, sum_sgn_pair]
        by_cases h23 : u₂ = u₃
        · subst h23
          have hcc : c u₁ * c u₂ * c u₂ * c u₁ = 1 / 16 := by
            calc c u₁ * c u₂ * c u₂ * c u₁ = (c u₁ * c u₁) * (c u₂ * c u₂) := by ring
              _ = (1 / 4) * (1 / 4) := by rw [hc u₁, hc u₂]
              _ = 1 / 16 := by norm_num
          have hlast : (if True ∧ u₂ = u₂ then (2 : ℝ) ^ m / 16 else 0) = (2 : ℝ) ^ m / 16 :=
            if_pos ⟨trivial, rfl⟩
          rw [hlast, if_pos rfl, hcc]
          split_ifs <;> linarith
        · rw [if_neg h23, mul_zero]
          have hne1 : ¬(u₁ = u₂ ∧ u₃ = u₁) := fun ⟨a, _⟩ => h12 a
          have hne2 : ¬(u₁ = u₃ ∧ u₂ = u₁) := fun ⟨a, _⟩ => h13 a
          rw [if_neg hne1, if_neg hne2, if_neg (fun ⟨_, b⟩ => h23 b)]
          norm_num
      · have hzero : ∑ s : Fin m → Bool, sgn (s u₁) * sgn (s u₂) * sgn (s u₃) * sgn (s u₄) = 0 := by
          refine sum_eq_zero_of_flipBool_neg u₁ _ fun s => ?_
          rw [sgn_flipBool_self, sgn_flipBool_ne (Ne.symm h12), sgn_flipBool_ne (Ne.symm h13),
            sgn_flipBool_ne (Ne.symm h14)]
          ring
        rw [hzero, mul_zero]
        rw [if_neg (fun ⟨a, _⟩ => h12 a), if_neg (fun ⟨a, _⟩ => h13 a),
          if_neg (fun ⟨a, _⟩ => h14 a)]
        norm_num

private lemma second_moment {m : ℕ} (X : Finset (Fin m)) (c : Fin m → ℝ)
    (hc : ∀ u, c u * c u = 1 / 4) :
    ∑ s : Fin m → Bool, (∑ u ∈ X, c u * sgn (s u)) ^ 2 =
      (2 : ℝ) ^ m * ((X.card : ℝ) / 4) := by
  have hsq : ∀ s : Fin m → Bool,
      (∑ u ∈ X, c u * sgn (s u)) ^ 2 =
        ∑ u₁ ∈ X, ∑ u₂ ∈ X, (c u₁ * c u₂) * (sgn (s u₁) * sgn (s u₂)) := fun s => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ => by ring
  simp_rw [hsq]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → Bool))) (t := X)]
  have hswap : ∀ u₁ ∈ X,
      ∑ s : Fin m → Bool, ∑ u₂ ∈ X, (c u₁ * c u₂) * (sgn (s u₁) * sgn (s u₂)) =
        ∑ u₂ ∈ X, (c u₁ * c u₂) * ∑ s : Fin m → Bool, sgn (s u₁) * sgn (s u₂) := fun u₁ _ => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl hswap]
  have heval : ∀ u₁ ∈ X,
      ∑ u₂ ∈ X, (c u₁ * c u₂) * ∑ s : Fin m → Bool, sgn (s u₁) * sgn (s u₂) =
        (2 : ℝ) ^ m / 4 := fun u₁ hu₁ => by
    have hpair : ∀ u₂ ∈ X,
        (c u₁ * c u₂) * ∑ s : Fin m → Bool, sgn (s u₁) * sgn (s u₂) =
          if u₁ = u₂ then (2 : ℝ) ^ m / 4 else 0 := fun u₂ _ => by
      rw [sum_sgn_pair]
      split_ifs with h
      · subst h; rw [hc u₁]; ring
      · simp
    rw [Finset.sum_congr rfl hpair, Finset.sum_ite_eq, if_pos hu₁]
  rw [Finset.sum_congr rfl heval, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma fourth_moment_le {m : ℕ} (X : Finset (Fin m)) (c : Fin m → ℝ)
    (hc : ∀ u, c u * c u = 1 / 4) :
    ∑ s : Fin m → Bool, (∑ u ∈ X, c u * sgn (s u)) ^ 4 ≤
      (2 : ℝ) ^ m * 3 * ((X.card : ℝ) / 4) ^ 2 := by
  have h4 : ∀ s : Fin m → Bool,
      (∑ u ∈ X, c u * sgn (s u)) ^ 4 =
        ∑ u₁ ∈ X, ∑ u₂ ∈ X, ∑ u₃ ∈ X, ∑ u₄ ∈ X,
          (c u₁ * c u₂ * c u₃ * c u₄) *
            (sgn (s u₁) * sgn (s u₂) * sgn (s u₃) * sgn (s u₄)) := fun s => by
    have hsq2 : (∑ u ∈ X, c u * sgn (s u)) ^ 2 =
        ∑ u₁ ∈ X, ∑ u₂ ∈ X, c u₁ * sgn (s u₁) * (c u₂ * sgn (s u₂)) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₁ _ => Finset.mul_sum _ _ _
    have hpow : (∑ u ∈ X, c u * sgn (s u)) ^ 4 =
        (∑ u ∈ X, c u * sgn (s u)) ^ 2 * (∑ u ∈ X, c u * sgn (s u)) ^ 2 := by ring
    rw [hpow, hsq2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₃ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₄ _ => by ring
  simp_rw [h4]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → Bool))) (t := X)]
  have hs1 : ∀ u₁ ∈ X,
      ∑ s : Fin m → Bool, ∑ u₂ ∈ X, ∑ u₃ ∈ X, ∑ u₄ ∈ X,
        (c u₁ * c u₂ * c u₃ * c u₄) * (sgn (s u₁) * sgn (s u₂) * sgn (s u₃) * sgn (s u₄)) =
      ∑ u₂ ∈ X, ∑ u₃ ∈ X, ∑ u₄ ∈ X,
        (c u₁ * c u₂ * c u₃ * c u₄) *
          ∑ s : Fin m → Bool, sgn (s u₁) * sgn (s u₂) * sgn (s u₃) * sgn (s u₄) := fun u₁ _ => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₃ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₄ _ => ?_
    rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl hs1]
  have hle :
      ∑ u₁ ∈ X, ∑ u₂ ∈ X, ∑ u₃ ∈ X, ∑ u₄ ∈ X,
        (c u₁ * c u₂ * c u₃ * c u₄) *
          ∑ s : Fin m → Bool, sgn (s u₁) * sgn (s u₂) * sgn (s u₃) * sgn (s u₄) ≤
      ∑ u₁ ∈ X, ∑ u₂ ∈ X, ∑ u₃ ∈ X, ∑ u₄ ∈ X,
        ((if u₁ = u₂ ∧ u₃ = u₄ then (2 : ℝ) ^ m / 16 else 0) +
         (if u₁ = u₃ ∧ u₂ = u₄ then (2 : ℝ) ^ m / 16 else 0) +
         (if u₁ = u₄ ∧ u₂ = u₃ then (2 : ℝ) ^ m / 16 else 0)) := by
    refine Finset.sum_le_sum fun u₁ _ => Finset.sum_le_sum fun u₂ _ =>
      Finset.sum_le_sum fun u₃ _ => Finset.sum_le_sum fun u₄ _ =>
        sum_sgn_quad_le c hc u₁ u₂ u₃ u₄
  refine hle.trans_eq ?_
  simp only [Finset.sum_add_distrib]
  have hsum1 :
      ∑ u₁ ∈ X, ∑ u₂ ∈ X, ∑ u₃ ∈ X, ∑ u₄ ∈ X,
        (if u₁ = u₂ ∧ u₃ = u₄ then (2 : ℝ) ^ m / 16 else 0) =
      (X.card : ℝ) ^ 2 * ((2 : ℝ) ^ m / 16) := by
    have hinner : ∀ u₁ ∈ X, ∀ u₂ ∈ X,
        ∑ u₃ ∈ X, ∑ u₄ ∈ X, (if u₁ = u₂ ∧ u₃ = u₄ then (2 : ℝ) ^ m / 16 else 0) =
          if u₁ = u₂ then (X.card : ℝ) * ((2 : ℝ) ^ m / 16) else 0 := fun u₁ _ u₂ _ => by
      by_cases h12 : u₁ = u₂
      · simp [h12]
      · simp [h12]
    calc ∑ u₁ ∈ X, ∑ u₂ ∈ X, ∑ u₃ ∈ X, ∑ u₄ ∈ X,
          (if u₁ = u₂ ∧ u₃ = u₄ then (2 : ℝ) ^ m / 16 else 0)
        = ∑ u₁ ∈ X, ∑ u₂ ∈ X, (if u₁ = u₂ then (X.card : ℝ) * ((2 : ℝ) ^ m / 16) else 0) :=
          Finset.sum_congr rfl fun u₁ hu₁ => Finset.sum_congr rfl fun u₂ hu₂ => hinner u₁ hu₁ u₂ hu₂
      _ = ∑ u₁ ∈ X, ((X.card : ℝ) * ((2 : ℝ) ^ m / 16)) :=
          Finset.sum_congr rfl fun u₁ hu₁ => by rw [Finset.sum_ite_eq, if_pos hu₁]
      _ = (X.card : ℝ) ^ 2 * ((2 : ℝ) ^ m / 16) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsum2 :
      ∑ u₁ ∈ X, ∑ u₂ ∈ X, ∑ u₃ ∈ X, ∑ u₄ ∈ X,
        (if u₁ = u₃ ∧ u₂ = u₄ then (2 : ℝ) ^ m / 16 else 0) =
      (X.card : ℝ) ^ 2 * ((2 : ℝ) ^ m / 16) := by
    have hinner : ∀ u₁ ∈ X, ∀ u₂ ∈ X,
        ∑ u₃ ∈ X, ∑ u₄ ∈ X, (if u₁ = u₃ ∧ u₂ = u₄ then (2 : ℝ) ^ m / 16 else 0) =
          (2 : ℝ) ^ m / 16 := fun u₁ hu₁ u₂ hu₂ => by
      have hi3 : ∀ u₃ ∈ X,
          ∑ u₄ ∈ X, (if u₁ = u₃ ∧ u₂ = u₄ then (2 : ℝ) ^ m / 16 else 0) =
            if u₁ = u₃ then (2 : ℝ) ^ m / 16 else 0 := fun u₃ _ => by
        by_cases h13 : u₁ = u₃
        · simp [h13, hu₂]
        · simp [h13]
      rw [Finset.sum_congr rfl hi3, Finset.sum_ite_eq, if_pos hu₁]
    rw [Finset.sum_congr rfl fun u₁ hu₁ => Finset.sum_congr rfl fun u₂ hu₂ => hinner u₁ hu₁ u₂ hu₂]
    simp [sq, mul_assoc]
  have hsum3 :
      ∑ u₁ ∈ X, ∑ u₂ ∈ X, ∑ u₃ ∈ X, ∑ u₄ ∈ X,
        (if u₁ = u₄ ∧ u₂ = u₃ then (2 : ℝ) ^ m / 16 else 0) =
      (X.card : ℝ) ^ 2 * ((2 : ℝ) ^ m / 16) := by
    have hinner : ∀ u₁ ∈ X, ∀ u₂ ∈ X,
        ∑ u₃ ∈ X, ∑ u₄ ∈ X, (if u₁ = u₄ ∧ u₂ = u₃ then (2 : ℝ) ^ m / 16 else 0) =
          (2 : ℝ) ^ m / 16 := fun u₁ hu₁ u₂ hu₂ => by
      have hi3 : ∀ u₃ ∈ X,
          ∑ u₄ ∈ X, (if u₁ = u₄ ∧ u₂ = u₃ then (2 : ℝ) ^ m / 16 else 0) =
            if u₂ = u₃ then (2 : ℝ) ^ m / 16 else 0 := fun u₃ _ => by
        by_cases h23 : u₂ = u₃
        · simp [h23, hu₁]
        · simp [h23]
      rw [Finset.sum_congr rfl hi3, Finset.sum_ite_eq, if_pos hu₂]
    rw [Finset.sum_congr rfl fun u₁ hu₁ => Finset.sum_congr rfl fun u₂ hu₂ => hinner u₁ hu₁ u₂ hu₂]
    simp [sq, mul_assoc]
  rw [hsum1, hsum2, hsum3]
  ring

private lemma abs_sum_lower_bound {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hS2_pos : 0 < ∑ i ∈ S, (f i) ^ 2) :
    (∑ i ∈ S, (f i) ^ 2) ^ 3 ≤ (∑ i ∈ S, |f i|) ^ 2 * (∑ i ∈ S, (f i) ^ 4) := by
  set S1 := ∑ i ∈ S, |f i|
  set S2 := ∑ i ∈ S, (f i) ^ 2
  set S3 := ∑ i ∈ S, |f i| ^ 3
  set S4 := ∑ i ∈ S, (f i) ^ 4
  have hcs1 : S2 ^ 2 ≤ S1 * S3 := by
    have hrew : S2 = ∑ i ∈ S, Real.sqrt |f i| * (|f i| * Real.sqrt |f i|) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmul : Real.sqrt |f i| * (|f i| * Real.sqrt |f i|) =
          |f i| * (Real.sqrt |f i| * Real.sqrt |f i|) := by ring
      rw [hmul, Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
    rw [hrew]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt |f i|)
      (fun i => |f i| * Real.sqrt |f i|)
    have ha : ∑ i ∈ S, (Real.sqrt |f i|) ^ 2 = S1 := by
      refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (abs_nonneg _)
    have hb : ∑ i ∈ S, (|f i| * Real.sqrt |f i|) ^ 2 = S3 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    rwa [ha, hb] at hsq
  have hcs2 : S3 ^ 2 ≤ S2 * S4 := by
    have hrew : S3 = ∑ i ∈ S, |f i| * (f i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by rw [← sq_abs (f i)]; ring
    rw [hrew]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => |f i|) (fun i => (f i) ^ 2)
    have ha : ∑ i ∈ S, |f i| ^ 2 = S2 := by simp [S2, sq_abs]
    have hb : ∑ i ∈ S, ((f i) ^ 2) ^ 2 = S4 := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rwa [ha, hb] at hsq
  have hS1_nonneg : 0 ≤ S1 := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hS3_nonneg : 0 ≤ S3 := Finset.sum_nonneg fun i _ => by positivity
  have hpow : S2 ^ 4 ≤ S1 ^ 2 * S2 * S4 := by
    calc S2 ^ 4 = (S2 ^ 2) ^ 2 := by ring
      _ ≤ (S1 * S3) ^ 2 := by gcongr
      _ = S1 ^ 2 * S3 ^ 2 := by ring
      _ ≤ S1 ^ 2 * (S2 * S4) := by gcongr
      _ = S1 ^ 2 * S2 * S4 := by ring
  nlinarith

private lemma cutDisc_lower_bound {m : ℕ} (G : SimpleGraph (Fin m)) (hm : 2 ≤ m) :
    (m : ℝ) ^ ((3 : ℝ) / 2) / 72 ≤ cutDisc G := by
  let X : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.val < m / 2
  let Y : Finset (Fin m) := Xᶜ
  have hX_card : X.card = m / 2 := by
    have hbi : X.card = (Finset.range (m / 2)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro j hj
        rw [Finset.mem_range] at hj
        have hjm : j < m := lt_of_lt_of_le hj (Nat.div_le_self m 2)
        exact ⟨⟨j, hjm⟩, by simp [X, hj], rfl⟩
    rw [hbi, Finset.card_range]
  have hY_card : Y.card = m - m / 2 := by
    simp [Y, Finset.card_compl, hX_card]
  have hX_pos : 0 < X.card := by rw [hX_card]; omega
  let c : Fin m → Fin m → ℝ := fun u v => if G.Adj u v then 1 / 2 else -1 / 2
  have hc_sq : ∀ v u, c u v * c u v = 1 / 4 := fun v u => by
    dsimp [c]; split_ifs <;> norm_num
  let Z : Fin m → (Fin m → Bool) → ℝ := fun v s => ∑ u ∈ X, c u v * sgn (s u)
  have hZ_bound : ∀ s (B : Finset (Fin m)), B ⊆ Y →
      |∑ v ∈ B, Z v s| ≤ 3 * cutDisc G := fun s B hBY => by
    let A₁ : Finset (Fin m) := X.filter fun u => s u = true
    let A₂ : Finset (Fin m) := X.filter fun u => s u = false
    have hA_disj : Disjoint A₁ A₂ := Finset.disjoint_filter.mpr fun u _ h1 h2 => by simp_all
    have hA_union : A₁ ∪ A₂ = X := by
      ext u
      simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
      cases s u <;> simp
    have hA₁B : Disjoint A₁ B :=
      Disjoint.mono (Finset.filter_subset _ _) hBY (disjoint_compl_right : Disjoint X Y)
    have hA₂B : Disjoint A₂ B :=
      Disjoint.mono (Finset.filter_subset _ _) hBY (disjoint_compl_right : Disjoint X Y)
    have hZ_split : ∀ v, Z v s = (∑ u ∈ A₁, c u v) - (∑ u ∈ A₂, c u v) := fun v => by
      dsimp [Z]
      rw [← hA_union, Finset.sum_union hA_disj]
      have h1 : ∑ u ∈ A₁, c u v * sgn (s u) = ∑ u ∈ A₁, c u v := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hsu : s u = true := (Finset.mem_filter.mp hu).2
        simp [sgn, hsu]
      have h2 : ∑ u ∈ A₂, c u v * sgn (s u) = -∑ u ∈ A₂, c u v := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hsu : s u = false := (Finset.mem_filter.mp hu).2
        simp [sgn, hsu]
      rw [h1, h2]
      ring
    have hsum_disc : ∀ A : Finset (Fin m),
        ∑ v ∈ B, ∑ u ∈ A, c u v = disc G A B := fun A => by
      have hcw : ∀ u v, c u v = (if G.Adj u v then (1 : ℝ) else 0) - 1 / 2 := fun u v => by
        dsimp [c]; split_ifs <;> norm_num
      simp_rw [hcw, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hedge :
          ∑ v ∈ B, ∑ u ∈ A, (if G.Adj u v then (1 : ℝ) else 0) = (bipEdges G A B : ℝ) := by
        rw [Finset.sum_comm, ← Finset.sum_product']
        unfold bipEdges
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
      rw [hedge]
      unfold disc
      ring
    have htot : ∑ v ∈ B, Z v s = disc G A₁ B - disc G A₂ B := by
      simp_rw [hZ_split, Finset.sum_sub_distrib, hsum_disc]
    rw [htot]
    calc |disc G A₁ B - disc G A₂ B|
        ≤ |disc G A₁ B| + |disc G A₂ B| := abs_sub _ _
      _ ≤ (3 / 2 : ℝ) * cutDisc G + (3 / 2 : ℝ) * cutDisc G :=
        add_le_add (abs_disc_le_cutDisc G hA₁B) (abs_disc_le_cutDisc G hA₂B)
      _ = 3 * cutDisc G := by ring
  have h_abs_s : ∀ s : Fin m → Bool, ∑ v ∈ Y, |Z v s| ≤ 6 * cutDisc G := fun s => by
    let Yp := Y.filter fun v => 0 ≤ Z v s
    let Ym := Y.filter fun v => Z v s < 0
    have hYp_sub : Yp ⊆ Y := Finset.filter_subset _ _
    have hYm_sub : Ym ⊆ Y := Finset.filter_subset _ _
    have hY_disj : Disjoint Yp Ym :=
      Finset.disjoint_filter.mpr fun v _ h1 h2 => not_le.mpr h2 h1
    have hY_union : Yp ∪ Ym = Y := by
      ext v
      simp only [Yp, Ym, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hv
        by_cases h0 : 0 ≤ Z v s
        · exact Or.inl ⟨hv, h0⟩
        · exact Or.inr ⟨hv, not_le.mp h0⟩
    have hsplit : ∑ v ∈ Y, |Z v s| = (∑ v ∈ Yp, Z v s) + (-∑ v ∈ Ym, Z v s) := by
      rw [← hY_union, Finset.sum_union hY_disj]
      have hp : ∑ v ∈ Yp, |Z v s| = ∑ v ∈ Yp, Z v s := by
        refine Finset.sum_congr rfl fun v hv => abs_of_nonneg (Finset.mem_filter.mp hv).2
      have hm_eq : ∑ v ∈ Ym, |Z v s| = -∑ v ∈ Ym, Z v s := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v hv => abs_of_neg (Finset.mem_filter.mp hv).2
      rw [hp, hm_eq]
    rw [hsplit]
    have hp_le : ∑ v ∈ Yp, Z v s ≤ 3 * cutDisc G :=
      (le_abs_self _).trans (hZ_bound s Yp hYp_sub)
    have hm_le : -∑ v ∈ Ym, Z v s ≤ 3 * cutDisc G :=
      (neg_le_abs _).trans (hZ_bound s Ym hYm_sub)
    linarith
  have hS1_lb : ∀ v ∈ Y,
      (2 : ℝ) ^ m * Real.sqrt ((X.card : ℝ) / 12) ≤ ∑ s : Fin m → Bool, |Z v s| := by
    intro v _
    have h2 : ∑ s : Fin m → Bool, (Z v s) ^ 2 = (2 : ℝ) ^ m * ((X.card : ℝ) / 4) :=
      second_moment X (fun u => c u v) (hc_sq v)
    have h4 : ∑ s : Fin m → Bool, (Z v s) ^ 4 ≤ (2 : ℝ) ^ m * 3 * ((X.card : ℝ) / 4) ^ 2 :=
      fourth_moment_le X (fun u => c u v) (hc_sq v)
    have h2_pos : 0 < ∑ s : Fin m → Bool, (Z v s) ^ 2 := by
      rw [h2]; positivity
    have hcs := abs_sum_lower_bound (Finset.univ : Finset (Fin m → Bool)) (fun s => Z v s) h2_pos
    rw [h2] at hcs
    have h4_pos : 0 < (2 : ℝ) ^ m * 3 * ((X.card : ℝ) / 4) ^ 2 := by positivity
    have hcs2 : ((2 : ℝ) ^ m * ((X.card : ℝ) / 4)) ^ 3 ≤
        (∑ s : Fin m → Bool, |Z v s|) ^ 2 * ((2 : ℝ) ^ m * 3 * ((X.card : ℝ) / 4) ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
    have hsq_lb : ((2 : ℝ) ^ m) ^ 2 * ((X.card : ℝ) / 12) ≤ (∑ s : Fin m → Bool, |Z v s|) ^ 2 := by
      have hfactor : ((2 : ℝ) ^ m * ((X.card : ℝ) / 4)) ^ 3 =
          (((2 : ℝ) ^ m) ^ 2 * ((X.card : ℝ) / 12)) * ((2 : ℝ) ^ m * 3 * ((X.card : ℝ) / 4) ^ 2) := by
        ring
      rw [hfactor] at hcs2
      exact le_of_mul_le_mul_right hcs2 h4_pos
    have hroot : (2 : ℝ) ^ m * Real.sqrt ((X.card : ℝ) / 12) ≤ ∑ s : Fin m → Bool, |Z v s| := by
      have hsq_eq : ((2 : ℝ) ^ m * Real.sqrt ((X.card : ℝ) / 12)) ^ 2 =
          ((2 : ℝ) ^ m) ^ 2 * ((X.card : ℝ) / 12) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [← hsq_eq] at hsq_lb
      exact (Real.le_sqrt_of_sq_le hsq_lb).trans_eq
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    exact hroot
  have hsum_lb :
      (Y.card : ℝ) * ((2 : ℝ) ^ m * Real.sqrt ((X.card : ℝ) / 12)) ≤
        ∑ v ∈ Y, ∑ s : Fin m → Bool, |Z v s| := by
    calc (Y.card : ℝ) * ((2 : ℝ) ^ m * Real.sqrt ((X.card : ℝ) / 12))
        = ∑ _v ∈ Y, ((2 : ℝ) ^ m * Real.sqrt ((X.card : ℝ) / 12)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Y, ∑ s : Fin m → Bool, |Z v s| := Finset.sum_le_sum hS1_lb
  have hsum_ub :
      ∑ v ∈ Y, ∑ s : Fin m → Bool, |Z v s| ≤ (2 : ℝ) ^ m * (6 * cutDisc G) := by
    rw [Finset.sum_comm]
    calc ∑ s : Fin m → Bool, ∑ v ∈ Y, |Z v s|
        ≤ ∑ _s : Fin m → Bool, (6 * cutDisc G) := Finset.sum_le_sum fun s _ => h_abs_s s
      _ = (2 : ℝ) ^ m * (6 * cutDisc G) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        norm_cast
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcomb : (Y.card : ℝ) * Real.sqrt ((X.card : ℝ) / 12) ≤ 6 * cutDisc G := by
    have hmul : (2 : ℝ) ^ m * ((Y.card : ℝ) * Real.sqrt ((X.card : ℝ) / 12)) ≤
        (2 : ℝ) ^ m * (6 * cutDisc G) := by
      linarith
    exact le_of_mul_le_mul_left hmul h2m_pos
  have hm3 : (m : ℝ) / 3 ≤ (X.card : ℝ) := by
    rw [hX_card]
    have hnat : m ≤ 3 * (m / 2) := by omega
    have hreal : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hm2 : (m : ℝ) / 2 ≤ (Y.card : ℝ) := by
    rw [hY_card]
    have hnat : m ≤ 2 * (m - m / 2) := by omega
    have hreal : (m : ℝ) ≤ 2 * ((m - m / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hdisc_nonneg : 0 ≤ cutDisc G := by
    have h0 : 0 ≤ (Y.card : ℝ) * Real.sqrt ((X.card : ℝ) / 12) := by positivity
    linarith
  have hsq_final : ((m : ℝ) ^ ((3 : ℝ) / 2) / 72) ^ 2 ≤ (cutDisc G) ^ 2 := by
    have hrpow : ((m : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (m : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hm_nonneg]
      norm_num
    have hstep1 : ((m : ℝ) / 2) ^ 2 * ((m : ℝ) / 36) ≤
        ((Y.card : ℝ) * Real.sqrt ((X.card : ℝ) / 12)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : ((m : ℝ) / 2) ^ 2 ≤ (Y.card : ℝ) ^ 2 := by gcongr
      have h2 : (m : ℝ) / 36 ≤ (X.card : ℝ) / 12 := by linarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hstep2 : ((Y.card : ℝ) * Real.sqrt ((X.card : ℝ) / 12)) ^ 2 ≤ (6 * cutDisc G) ^ 2 := by
      gcongr
    have hstep3 : ((m : ℝ) ^ ((3 : ℝ) / 2) / 72) ^ 2 = ((m : ℝ) / 2) ^ 2 * ((m : ℝ) / 36) / 36 := by
      rw [div_pow, hrpow]
      ring
    rw [hstep3]
    linarith [show (6 * cutDisc G) ^ 2 = 36 * (cutDisc G) ^ 2 by ring]
  exact (sq_le_sq₀ (by positivity) hdisc_nonneg).mp hsq_final

end Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_115457.main) := by
  rintro ⟨n, hn_mono, G, hG⟩
  obtain ⟨K, hK⟩ := hG (1 / 100) (by norm_num)
  let k := max K 2
  have hkK : K ≤ k := le_max_left K 2
  have hk2 : 2 ≤ n k := le_trans (le_max_right K 2) (hn_mono.id_le k)
  have hlb : (n k : ℝ) ^ ((3 : ℝ) / 2) / 72 ≤ cutDisc (G k) := cutDisc_lower_bound (G k) hk2
  have hub : cutDisc (G k) ≤ (1 / 100 : ℝ) * (n k : ℝ) ^ ((3 : ℝ) / 2) := hK k hkK
  have hpos : (0 : ℝ) < (n k : ℝ) ^ ((3 : ℝ) / 2) := by
    refine Real.rpow_pos_of_pos ?_ _
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hk2)
  linarith
