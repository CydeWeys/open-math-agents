import OMAStatements.S_mo_288475

open OMA.S_mo_288475
open Polynomial

private def S (d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p => p.1 + p.2 ≤ d)

private lemma mem_S {d : ℕ} {p : ℕ × ℕ} : p ∈ S d ↔ p.1 + p.2 ≤ d := by
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private lemma S_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : S d₁ ⊆ S d₂ := by
  intro p hp
  rw [mem_S] at hp ⊢
  omega

private lemma two_mul_S_card (d : ℕ) : 2 * (S d).card = (d + 1) * (d + 2) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hunion : S (d + 1) = S d ∪ (Finset.range (d + 2)).image (fun a => (a, d + 1 - a)) := by
      ext ⟨a, b⟩
      simp only [mem_S, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        by_cases hd : a + b ≤ d
        · exact Or.inl hd
        · refine Or.inr ⟨a, by omega, ?_⟩
          exact Prod.ext rfl (by omega)
      · rintro (h | ⟨a', ha', heq⟩)
        · omega
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
          omega
    have hdisj : Disjoint (S d) ((Finset.range (d + 2)).image (fun a => (a, d + 1 - a))) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      rw [mem_S] at h1
      simp only [Finset.mem_image, Finset.mem_range] at h2
      rcases h2 with ⟨a', ha', heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      omega
    have himg : ((Finset.range (d + 2)).image (fun a => (a, d + 1 - a))).card = d + 2 := by
      rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => (Prod.ext_iff.mp h).1),
        Finset.card_range]
    rw [hunion, Finset.card_union_of_disjoint hdisj, himg]
    linarith

private noncomputable def W (k : Type) [Field k] (d : ℕ) : Submodule k (Module.End k k[X]) :=
  Submodule.span k
    ((fun p : ℕ × ℕ => xOp k ^ p.1 * Polynomial.derivative ^ p.2) '' (S d : Set (ℕ × ℕ)))

private lemma W_mono (k : Type) [Field k] {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : W k d₁ ≤ W k d₂ := by
  apply Submodule.span_mono
  exact Set.image_mono (Finset.coe_subset.mpr (S_mono h))

private lemma W_finrank_le (k : Type) [Field k] (d : ℕ) :
    Module.finrank k (W k d) ≤ (S d).card := by
  classical
  refine le_trans (finrank_span_le_card _) ?_
  rw [Set.toFinset_image]
  refine le_trans Finset.card_image_le ?_
  simp

private lemma deriv_mul_xOp (k : Type) [Field k] :
    (Polynomial.derivative : Module.End k k[X]) * xOp k =
      xOp k * (Polynomial.derivative : Module.End k k[X]) + 1 := by
  refine LinearMap.ext fun f => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, xOp,
    LinearMap.mulLeft_apply]
  rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, add_comm]

private lemma xOp_mul_W (k : Type) [Field k] {d : ℕ} {u : Module.End k k[X]} (hu : u ∈ W k d) :
    xOp k * u ∈ W k (d + 1) := by
  induction hu using Submodule.span_induction with
  | mem y hy =>
    simp only [Set.mem_image, Finset.mem_coe] at hy
    rcases hy with ⟨⟨a, b⟩, hab, rfl⟩
    rw [mem_S] at hab
    apply Submodule.subset_span
    simp only [Set.mem_image, Finset.mem_coe]
    refine ⟨(a + 1, b), mem_S.mpr (by dsimp; omega), ?_⟩
    rw [← mul_assoc, ← pow_succ']
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

private lemma deriv_xOp_pow_mem (k : Type) [Field k] (i j : ℕ) :
    (Polynomial.derivative : Module.End k k[X]) * (xOp k ^ i * Polynomial.derivative ^ j) ∈
      W k (i + j + 1) := by
  induction i with
  | zero =>
    simp only [pow_zero, one_mul, zero_add]
    apply Submodule.subset_span
    simp only [Set.mem_image, Finset.mem_coe]
    refine ⟨(0, j + 1), mem_S.mpr (by dsimp; omega), ?_⟩
    rw [pow_zero, one_mul, pow_succ']
  | succ i ih =>
    have h_eq :
        (Polynomial.derivative : Module.End k k[X]) * (xOp k ^ (i + 1) * Polynomial.derivative ^ j) =
          xOp k * (Polynomial.derivative * (xOp k ^ i * Polynomial.derivative ^ j)) +
            xOp k ^ i * Polynomial.derivative ^ j := by
      calc (Polynomial.derivative : Module.End k k[X]) * (xOp k ^ (i + 1) * Polynomial.derivative ^ j)
          = (Polynomial.derivative * xOp k) * (xOp k ^ i * Polynomial.derivative ^ j) := by
            rw [pow_succ', mul_assoc, mul_assoc]
        _ = (xOp k * Polynomial.derivative + 1) * (xOp k ^ i * Polynomial.derivative ^ j) := by
            rw [deriv_mul_xOp]
        _ = xOp k * (Polynomial.derivative * (xOp k ^ i * Polynomial.derivative ^ j)) +
              xOp k ^ i * Polynomial.derivative ^ j := by
            rw [add_mul, one_mul, mul_assoc]
    rw [h_eq]
    refine Submodule.add_mem _ (W_mono k (by omega) (xOp_mul_W k ih)) ?_
    apply W_mono k (by omega : i + j ≤ i + 1 + j + 1)
    apply Submodule.subset_span
    simp only [Set.mem_image, Finset.mem_coe]
    exact ⟨(i, j), mem_S.mpr (by dsimp; omega), rfl⟩

private lemma deriv_mul_W (k : Type) [Field k] {d : ℕ} {u : Module.End k k[X]} (hu : u ∈ W k d) :
    (Polynomial.derivative : Module.End k k[X]) * u ∈ W k (d + 1) := by
  induction hu using Submodule.span_induction with
  | mem y hy =>
    simp only [Set.mem_image, Finset.mem_coe] at hy
    rcases hy with ⟨⟨a, b⟩, hab, rfl⟩
    rw [mem_S] at hab
    exact W_mono k (by omega) (deriv_xOp_pow_mem k a b)
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

private lemma xOp_pow_mul_W (k : Type) [Field k] (i : ℕ) {d : ℕ} {u : Module.End k k[X]}
    (hu : u ∈ W k d) : xOp k ^ i * u ∈ W k (d + i) := by
  induction i with
  | zero => simpa using hu
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact xOp_mul_W k ih

private lemma deriv_pow_mul_W (k : Type) [Field k] (j : ℕ) {d : ℕ} {u : Module.End k k[X]}
    (hu : u ∈ W k d) : (Polynomial.derivative : Module.End k k[X]) ^ j * u ∈ W k (d + j) := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact deriv_mul_W k ih

private lemma W_mul_W (k : Type) [Field k] {a b : ℕ} {u v : Module.End k k[X]}
    (hu : u ∈ W k a) (hv : v ∈ W k b) : u * v ∈ W k (a + b) := by
  induction hu using Submodule.span_induction with
  | mem y hy =>
    simp only [Set.mem_image, Finset.mem_coe] at hy
    rcases hy with ⟨⟨i, j⟩, hij, rfl⟩
    rw [mem_S] at hij
    rw [mul_assoc]
    refine W_mono k (by omega : b + j + i ≤ a + b) ?_
    exact xOp_pow_mul_W k i (deriv_pow_mul_W k j hv)
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

private lemma one_mem_W (k : Type) [Field k] : (1 : Module.End k k[X]) ∈ W k 0 := by
  apply Submodule.subset_span
  simp only [Set.mem_image, Finset.mem_coe]
  exact ⟨(0, 0), mem_S.mpr (by decide), by simp⟩

private lemma xOp_mem_W (k : Type) [Field k] : xOp k ∈ W k 1 := by
  apply Submodule.subset_span
  simp only [Set.mem_image, Finset.mem_coe]
  exact ⟨(1, 0), mem_S.mpr (by decide), by simp⟩

private lemma weyl_mem_W (k : Type) [Field k] {p : Module.End k k[X]} (hp : p ∈ weyl k) :
    ∃ d, p ∈ W k d := by
  let U : Subalgebra k (Module.End k k[X]) :=
    { carrier := { u | ∃ d, u ∈ W k d }
      mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, W_mul_W k ha hb⟩
      one_mem' := ⟨0, one_mem_W k⟩
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨max a b,
        Submodule.add_mem _ (W_mono k (le_max_left _ _) ha) (W_mono k (le_max_right _ _) hb)⟩
      zero_mem' := ⟨0, Submodule.zero_mem _⟩
      algebraMap_mem' := fun c => ⟨0, by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (one_mem_W k)⟩ }
  have hsub : weyl k ≤ U := by
    apply Algebra.adjoin_le
    intro y hy
    rcases hy with rfl | rfl
    · exact ⟨1, xOp_mem_W k⟩
    · refine ⟨1, Submodule.subset_span ?_⟩
      simp only [Set.mem_image, Finset.mem_coe]
      exact ⟨(0, 1), mem_S.mpr (by decide), by simp⟩
  exact hsub hp

private lemma W_pow_mem (k : Type) [Field k] {r : ℕ} {p q : Module.End k k[X]}
    (hp : p ∈ W k r) (hq : q ∈ W k r) (a b : ℕ) : p ^ a * q ^ b ∈ W k (r * (a + b)) := by
  have h_pow : ∀ {u : Module.End k k[X]}, u ∈ W k r → ∀ n, u ^ n ∈ W k (r * n) := by
    intro u hu n
    induction n with
    | zero => simpa using W_mono k (Nat.zero_le _) (one_mem_W k)
    | succ n ih =>
      rw [pow_succ', mul_add, mul_one, add_comm (r * n) r]
      exact W_mul_W k hu ih
  rw [mul_add]
  exact W_mul_W k (h_pow hp a) (h_pow hq b)

private noncomputable def adL (k : Type) [Field k] (q : Module.End k k[X]) :
    Module.End k k[X] →ₗ[k] Module.End k k[X] where
  toFun u := q * u - u * q
  map_add' u v := by noncomm_ring
  map_smul' c u := by simp [smul_sub]

private noncomputable def adR (k : Type) [Field k] (p : Module.End k k[X]) :
    Module.End k k[X] →ₗ[k] Module.End k k[X] where
  toFun u := u * p - p * u
  map_add' u v := by noncomm_ring
  map_smul' c u := by simp [smul_sub]

private lemma adL_pow_mul (k : Type) [Field k] {p q : Module.End k k[X]} (hqp : q * p - p * q = 1)
    (m a b : ℕ) :
    ((adL k q) ^ m) (p ^ a * q ^ b) =
      if m ≤ a then (Nat.descFactorial a m : k) • (p ^ (a - m) * q ^ b) else 0 := by
  have hadL_mul : ∀ u v : Module.End k k[X], adL k q (u * v) = adL k q u * v + u * adL k q v := by
    intro u v
    simp only [adL, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, sub_mul, mul_assoc]
    abel
  have hadL_q_pow : ∀ n : ℕ, adL k q (q ^ n) = 0 := by
    intro n
    induction n with
    | zero => simp [adL]
    | succ n ih =>
      rw [pow_succ', hadL_mul, ih, mul_zero, add_zero]
      simp [adL]
  have hadL_p_pow : ∀ n : ℕ, adL k q (p ^ n) = (n : k) • p ^ (n - 1) := by
    intro n
    induction n with
    | zero => simp [adL]
    | succ n ih =>
      rw [pow_succ', hadL_mul, ih]
      have hadp : adL k q p = 1 := hqp
      rw [hadp, one_mul]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_one_sub_one, mul_smul_comm, ← pow_succ']
        push_cast
        module
  have hadL_pq : ∀ a' b' : ℕ, adL k q (p ^ a' * q ^ b') = (a' : k) • (p ^ (a' - 1) * q ^ b') := by
    intro a' b'
    rw [hadL_mul, hadL_p_pow, hadL_q_pow, mul_zero, add_zero, smul_mul_assoc]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    split_ifs with h1 h2 h2
    · rw [map_smul, hadL_pq, smul_smul, Nat.descFactorial_succ, Nat.cast_mul, mul_comm,
        ← Nat.sub_add_eq]
    · have ha : a = m := by omega
      subst ha
      rw [Nat.sub_self, pow_zero, one_mul, map_smul, hadL_q_pow, smul_zero]
    · omega
    · simp

private lemma adR_pow_mul (k : Type) [Field k] {p q : Module.End k k[X]} (hqp : q * p - p * q = 1)
    (m b : ℕ) :
    ((adR k p) ^ m) (q ^ b) =
      if m ≤ b then (Nat.descFactorial b m : k) • (q ^ (b - m)) else 0 := by
  have hadR_mul : ∀ u v : Module.End k k[X], adR k p (u * v) = adR k p u * v + u * adR k p v := by
    intro u v
    simp only [adR, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, sub_mul, mul_assoc]
    abel
  have hadR_q_pow : ∀ n : ℕ, adR k p (q ^ n) = (n : k) • q ^ (n - 1) := by
    intro n
    induction n with
    | zero => simp [adR]
    | succ n ih =>
      rw [pow_succ', hadR_mul, ih]
      have hadq : adR k p q = 1 := hqp
      rw [hadq, one_mul]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_one_sub_one, mul_smul_comm, ← pow_succ']
        push_cast
        module
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    split_ifs with h1 h2 h2
    · rw [map_smul, hadR_q_pow, smul_smul, Nat.descFactorial_succ, Nat.cast_mul, mul_comm,
        ← Nat.sub_add_eq]
    · have hb : b = m := by omega
      subst hb
      rw [Nat.sub_self, pow_zero, map_smul, show adR k p 1 = 0 by simp [adR], smul_zero]
    · omega
    · simp

private lemma linearIndependent_pq (k : Type) [Field k] [CharZero k] {p q : Module.End k k[X]}
    (hqp : q * p - p * q = 1) :
    LinearIndependent k (fun ab : ℕ × ℕ => p ^ ab.1 * q ^ ab.2) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum
  by_contra hne
  push Not at hne
  rcases hne with ⟨ab_init, hab_init, hc_init⟩
  let s' := s.filter (fun ab => c ab ≠ 0)
  have hs' : s'.Nonempty := ⟨ab_init, Finset.mem_filter.mpr ⟨hab_init, hc_init⟩⟩
  let a₀ := (s'.image Prod.fst).max' (hs'.image _)
  have ha₀_mem : a₀ ∈ s'.image Prod.fst := Finset.max'_mem _ _
  let s'' := s'.filter (fun ab => ab.1 = a₀)
  have hs'' : s''.Nonempty := by
    rcases Finset.mem_image.mp ha₀_mem with ⟨ab, hab, hab_eq⟩
    exact ⟨ab, Finset.mem_filter.mpr ⟨hab, hab_eq⟩⟩
  let b₀ := (s''.image Prod.snd).max' (hs''.image _)
  have hb₀_mem : b₀ ∈ s''.image Prod.snd := Finset.max'_mem _ _
  have hab₀_mem : (a₀, b₀) ∈ s'' := by
    rcases Finset.mem_image.mp hb₀_mem with ⟨⟨a, b⟩, hab, rfl⟩
    have ha : a = a₀ := (Finset.mem_filter.mp hab).2
    simpa [ha] using hab
  have hab₀_s' : (a₀, b₀) ∈ s' := (Finset.mem_filter.mp hab₀_mem).1
  have hab₀_s : (a₀, b₀) ∈ s := (Finset.mem_filter.mp hab₀_s').1
  have hc₀ : c (a₀, b₀) ≠ 0 := (Finset.mem_filter.mp hab₀_s').2
  have ha_le : ∀ ab ∈ s', ab.1 ≤ a₀ := fun ab hab =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hab)
  have hb_le : ∀ ab ∈ s', ab.1 = a₀ → ab.2 ≤ b₀ := fun ab hab ha =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hab, ha⟩))
  have happ :
      ((adR k p) ^ b₀) (((adL k q) ^ a₀) (∑ ab ∈ s, c ab • (p ^ ab.1 * q ^ ab.2))) = 0 := by
    rw [hsum, map_zero, map_zero]
  rw [map_sum, map_sum] at happ
  have hterm :
      ∀ ab ∈ s,
        ((adR k p) ^ b₀) (((adL k q) ^ a₀) (c ab • (p ^ ab.1 * q ^ ab.2))) =
          if ab = (a₀, b₀) then
            (c (a₀, b₀) * (a₀.factorial : k) * (b₀.factorial : k)) • (1 : Module.End k k[X])
          else 0 := by
    intro ab hab
    by_cases hcab : c ab = 0
    · have hab_ne : ab ≠ (a₀, b₀) := by rintro rfl; exact hc₀ hcab
      simp [hcab, hab_ne]
    · have hab' : ab ∈ s' := Finset.mem_filter.mpr ⟨hab, hcab⟩
      have h1 := ha_le ab hab'
      rw [map_smul, map_smul, adL_pow_mul k hqp a₀ ab.1 ab.2]
      by_cases ha : ab.1 = a₀
      · have h2 := hb_le ab hab' ha
        rw [if_pos (by omega), ha, Nat.sub_self, pow_zero, one_mul, Nat.descFactorial_self,
          map_smul, adR_pow_mul k hqp b₀ ab.2]
        by_cases hb : ab.2 = b₀
        · have hab_eq : ab = (a₀, b₀) := Prod.ext ha hb
          rw [if_pos (by omega), hb, Nat.sub_self, pow_zero, Nat.descFactorial_self,
            if_pos hab_eq, smul_smul, smul_smul, hab_eq]
        · have hab_ne : ab ≠ (a₀, b₀) := fun h => hb (congrArg Prod.snd h)
          rw [if_neg (by omega), if_neg hab_ne, smul_zero, smul_zero]
      · have hab_ne : ab ≠ (a₀, b₀) := fun h => ha (congrArg Prod.fst h)
        rw [if_neg (by omega), if_neg hab_ne, map_zero, smul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hab₀_s] at happ
  have h1_ne : (1 : Module.End k k[X]) ≠ 0 := by
    intro h
    have h1 := LinearMap.congr_fun h (1 : k[X])
    simp at h1
  have hscal : c (a₀, b₀) * (a₀.factorial : k) * (b₀.factorial : k) = 0 := by
    by_contra hne_s
    simp [hne_s, h1_ne] at happ
  have ha_fac : (a₀.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb_fac : (b₀.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp [hc₀, ha_fac, hb_fac] at hscal

theorem OMA.solution : type_of% @OMA.S_mo_288475.main := by
  intro k _ _ p q hp hq hqp
  obtain ⟨dp, hdp⟩ := weyl_mem_W k hp
  obtain ⟨dq, hdq⟩ := weyl_mem_W k hq
  let r : ℕ := max 1 (max dp dq)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hpr : p ∈ W k r := W_mono k (le_trans (le_max_left _ _) (le_max_right _ _)) hdp
  have hqr : q ∈ W k r := W_mono k (le_trans (le_max_right _ _) (le_max_right _ _)) hdq
  let m : ℕ := r ^ 2
  let D : ℕ := 6 * r ^ 3 + 10
  have h_mem : ∀ (i : Fin (m + 1)) (ab : S D),
      p ^ ab.1.1 * q ^ ab.1.2 * xOp k ^ (i : ℕ) ∈ W k (r * D + m) := by
    intro i ab
    have hab := mem_S.mp ab.2
    have h1 : p ^ ab.1.1 * q ^ ab.1.2 ∈ W k (r * D) :=
      W_mono k (Nat.mul_le_mul_left r hab) (W_pow_mem k hpr hqr ab.1.1 ab.1.2)
    have h2 : xOp k ^ (i : ℕ) ∈ W k m := by
      have hx : xOp k ^ (i : ℕ) ∈ W k (1 * (i : ℕ)) := by
        have h_pow : ∀ n : ℕ, xOp k ^ n ∈ W k (1 * n) := by
          intro n
          induction n with
          | zero => simpa using one_mem_W k
          | succ n ih =>
            rw [pow_succ', mul_add, mul_one, add_comm (1 * n) 1]
            exact W_mul_W k (xOp_mem_W k) ih
        exact h_pow (i : ℕ)
      rw [one_mul] at hx
      exact W_mono k (Nat.le_of_lt_succ i.2) hx
    exact W_mul_W k h1 h2
  let Φ_raw : (Fin (m + 1) × S D → k) →ₗ[k] Module.End k k[X] :=
    { toFun := fun c => ∑ i : Fin (m + 1), ∑ ab : S D, c (i, ab) • (p ^ ab.1.1 * q ^ ab.1.2 * xOp k ^ (i : ℕ))
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun α c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have h_range : ∀ c, Φ_raw c ∈ W k (r * D + m) := by
    intro c
    dsimp only [Φ_raw, LinearMap.coe_mk, AddHom.coe_mk]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro ab _
    exact Submodule.smul_mem _ _ (h_mem i ab)
  let Φ : (Fin (m + 1) × S D → k) →ₗ[k] W k (r * D + m) := Φ_raw.codRestrict (W k (r * D + m)) h_range
  have h_finrank_dom :
      Module.finrank k (Fin (m + 1) × S D → k) = (m + 1) * (S D).card := by
    rw [Module.finrank_pi_fintype]
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  have h_finrank_cod :
      Module.finrank k (W k (r * D + m)) ≤ (S (r * D + m)).card :=
    W_finrank_le k (r * D + m)
  have h_dim_lt : (S (r * D + m)).card < (m + 1) * (S D).card := by
    have h2 : 2 * (S (r * D + m)).card < 2 * ((m + 1) * (S D).card) := by
      rw [two_mul_S_card, show 2 * ((m + 1) * (S D).card) = (m + 1) * (2 * (S D).card) by ring,
        two_mul_S_card]
      have h_diff :
          ((r * D + m + 1) * (r * D + m + 2) : ℤ) < (m + 1) * ((D + 1) * (D + 2)) := by
        have hr1z : (1 : ℤ) ≤ r := Int.ofNat_le.mpr hr1
        have hr2' : (r : ℤ) ≤ (r : ℤ) ^ 2 := by nlinarith
        have hr2 : (r : ℤ) ^ 2 ≤ (r : ℤ) ^ 3 := by nlinarith
        have hr3 : (r : ℤ) ≤ (r : ℤ) ^ 3 := le_trans hr2' hr2
        have hr4 : (r : ℤ) ^ 4 ≤ (r : ℤ) ^ 6 := by
          have : 0 ≤ (r : ℤ) ^ 2 := sq_nonneg _
          nlinarith
        have h_ident :
            ((m + 1 : ℤ) * ((D + 1 : ℤ) * (D + 2 : ℤ))) -
              ((r * D + m + 1 : ℤ) * (r * D + m + 2 : ℤ)) =
              (6 * (r : ℤ) ^ 3 + 10) * ((r : ℤ) ^ 3 + 3 * (r : ℤ) ^ 2 + (3 * (r : ℤ) ^ 3 - 3 * (r : ℤ)) + 13) -
                (r : ℤ) ^ 2 - (r : ℤ) ^ 4 := by
          dsimp only [m, D]
          push_cast
          ring
        have h_pos :
            0 < (6 * (r : ℤ) ^ 3 + 10) * ((r : ℤ) ^ 3 + 3 * (r : ℤ) ^ 2 + (3 * (r : ℤ) ^ 3 - 3 * (r : ℤ)) + 13) -
              (r : ℤ) ^ 2 - (r : ℤ) ^ 4 := by
          have hA : 6 * (r : ℤ) ^ 3 + 10 ≥ 6 * (r : ℤ) ^ 3 := by linarith
          have hB : (r : ℤ) ^ 3 + 3 * (r : ℤ) ^ 2 + (3 * (r : ℤ) ^ 3 - 3 * (r : ℤ)) + 13 ≥ (r : ℤ) ^ 3 + 13 := by
            have : 0 ≤ (r : ℤ) ^ 2 := sq_nonneg _
            linarith
          have hprod : (6 * (r : ℤ) ^ 3 + 10) * ((r : ℤ) ^ 3 + 3 * (r : ℤ) ^ 2 + (3 * (r : ℤ) ^ 3 - 3 * (r : ℤ)) + 13) ≥
              (6 * (r : ℤ) ^ 3) * ((r : ℤ) ^ 3 + 13) := by
            nlinarith
          have hr6 : 0 < (r : ℤ) ^ 6 := by positivity
          linarith [show (6 * (r : ℤ) ^ 3) * ((r : ℤ) ^ 3 + 13) = 6 * (r : ℤ) ^ 6 + 78 * (r : ℤ) ^ 3 by ring,
            show 0 ≤ (r : ℤ) ^ 3 from by positivity]
        linarith
      exact_mod_cast h_diff
    omega
  have : Module.Finite k (W k (r * D + m)) :=
    Module.Finite.span_of_finite k ((S (r * D + m)).finite_toSet.image _)
  have h_lt : Module.finrank k (W k (r * D + m)) < Module.finrank k (Fin (m + 1) × S D → k) :=
    lt_of_le_of_lt h_finrank_cod (h_dim_lt.trans_eq h_finrank_dom.symm)
  have h_not_inj : ¬ Function.Injective Φ := fun hinj =>
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) h_lt
  have h_ker_ex : ∃ c : Fin (m + 1) × S D → k, c ≠ 0 ∧ Φ c = 0 := by
    by_contra h_all
    push Not at h_all
    apply h_not_inj
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    exact h_all x hx0 hx
  rcases h_ker_ex with ⟨c, hc0, hc_ker⟩
  refine ⟨m, fun i => ∑ ab : S D, c (i, ab) • (p ^ ab.1.1 * q ^ ab.1.2), ?_, ?_, ?_⟩
  · intro i
    apply Subalgebra.sum_mem
    intro ab _
    apply Subalgebra.smul_mem
    apply Subalgebra.mul_mem
    · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _
    · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _
  · have hc_exists : ∃ i₀ ab₀, c (i₀, ab₀) ≠ 0 := by
      by_contra h_zero
      push Not at h_zero
      apply hc0
      ext ⟨i, ab⟩
      exact h_zero i ab
    rcases hc_exists with ⟨i₀, ab₀, hci⟩
    refine ⟨i₀, ?_⟩
    have hli := (linearIndependent_iff'.mp (linearIndependent_pq k hqp)) (S D)
      (fun ab => if h : ab ∈ S D then c (i₀, ⟨ab, h⟩) else 0)
    intro ha0
    have hsum_eq : ∑ ab ∈ S D, (if h : ab ∈ S D then c (i₀, ⟨ab, h⟩) else 0) • (p ^ ab.1 * q ^ ab.2) = 0 := by
      calc ∑ ab ∈ S D, (if h : ab ∈ S D then c (i₀, ⟨ab, h⟩) else 0) • (p ^ ab.1 * q ^ ab.2)
          = ∑ ab : S D, c (i₀, ab) • (p ^ ab.1.1 * q ^ ab.1.2) := by
            refine Finset.sum_bij (fun ab h => (⟨ab, h⟩ : S D)) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h) (fun ab _ => ⟨ab.1, ab.2, rfl⟩)
              (fun ab h => by simp [h])
        _ = 0 := ha0
    have hz := hli hsum_eq ab₀.1 ab₀.2
    simp [ab₀.2] at hz
    exact hci hz
  · have hsum_val : Φ_raw c = 0 := congrArg Subtype.val hc_ker
    calc ∑ i : Fin (m + 1), (∑ ab : S D, c (i, ab) • (p ^ ab.1.1 * q ^ ab.1.2)) * xOp k ^ (i : ℕ)
        = ∑ i : Fin (m + 1), ∑ ab : S D, c (i, ab) • (p ^ ab.1.1 * q ^ ab.1.2 * xOp k ^ (i : ℕ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ab _ => ?_
          rw [smul_mul_assoc]
      _ = Φ_raw c := rfl
      _ = 0 := hsum_val
