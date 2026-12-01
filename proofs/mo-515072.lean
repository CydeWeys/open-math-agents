import OMAStatements.S_mo_515072

open OMA.S_mo_515072 Filter

private lemma eq_pure_of_singleton_mem {n : ℕ} {U : Ultrafilter ℕ} (h : ({n} : Set ℕ) ∈ U) :
    U = pure n := by
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro p
  constructor
  · intro hp
    obtain ⟨x, hx0, hxp⟩ := U.nonempty_of_mem (Filter.inter_mem h hp)
    rw [Ultrafilter.coe_pure, Filter.eventually_pure, ← Set.mem_singleton_iff.mp hx0]
    exact hxp
  · intro hp
    rw [Ultrafilter.coe_pure, Filter.eventually_pure] at hp
    exact Filter.mem_of_superset h (by rintro _ rfl; exact hp)

private lemma usum_pure_left (n : ℕ) (V : Ultrafilter ℕ) :
    usum (pure n) V = V.map (n + ·) := by
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro p
  change (∀ᶠ a in (pure n : Ultrafilter ℕ), ∀ᶠ b in V, p (a + b)) ↔ ∀ᶠ k in V, p (n + k)
  simp

private lemma usum_zero_left (V : Ultrafilter ℕ) : usum (pure 0) V = V := by
  rw [usum_pure_left]
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro p
  simp

private lemma usum_eq_pure_one {U V : Ultrafilter ℕ} (h : usum U V = pure 1) :
    U = pure 0 ∨ V = pure 0 := by
  have h1 : ∀ᶠ k in ↑(usum U V), k = 1 := by
    rw [h]
    simp
  change ∀ᶠ n in U, ∀ᶠ m in V, n + m = 1 at h1
  have h01 : ({0} : Set ℕ) ∪ {1} ∈ U := by
    refine h1.mono fun n hn => ?_
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · left; simp [show n = 0 by omega]
    · right; rfl
    · exfalso
      have hne : ∀ m : ℕ, n + m ≠ 1 := fun m => by omega
      have hfalse : ∀ᶠ (_ : ℕ) in V, False := hn.mono fun m hm => hne m hm
      exact V.empty_notMem hfalse
  rcases Ultrafilter.union_mem_iff.mp h01 with h0 | h1'
  · exact Or.inl (eq_pure_of_singleton_mem h0)
  · have hU : U = pure 1 := eq_pure_of_singleton_mem h1'
    rw [hU, usum_pure_left] at h
    have hV0 : ({0} : Set ℕ) ∈ V := by
      have h1V : ∀ᶠ k in ↑(V.map (1 + ·)), k = 1 := by rw [h]; simp
      simp only [Ultrafilter.coe_map, Filter.eventually_map] at h1V
      exact h1V.mono fun m hm => Set.mem_singleton_iff.mpr (by omega)
    exact Or.inr (eq_pure_of_singleton_mem hV0)

private lemma exists_usum_pure_one {U : Ultrafilter ℕ} (hU : U ≠ pure 0) :
    ∃ V : Ultrafilter ℕ, usum (pure 1) V = U := by
  have h0 : ({0} : Set ℕ) ∉ U := fun h => hU (eq_pure_of_singleton_mem h)
  have hpos : ∀ᶠ m : ℕ in U, 1 ≤ m := by
    have hc : ({0} : Set ℕ)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr h0
    exact Filter.Eventually.mono hc fun m hm => by
      simp only [Set.mem_singleton_iff] at hm; omega
  refine ⟨U.map (· - 1), ?_⟩
  rw [usum_pure_left]
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro p
  simp only [Ultrafilter.coe_map, Filter.eventually_map]
  exact Filter.eventually_congr (hpos.mono fun m hm => by simp [show 1 + (m - 1) = m by omega])

private lemma usum_pure_one_ne_pure_zero (W : Ultrafilter ℕ) :
    usum (pure 1) W ≠ pure 0 := by
  intro h
  have h0 : ∀ᶠ k in ↑(usum (pure 1) W), k = 0 := by rw [h]; simp
  rw [usum_pure_left] at h0
  simp only [Ultrafilter.coe_map, Filter.eventually_map] at h0
  have hfalse : ∀ᶠ (_ : ℕ) in W, False := h0.mono fun m hm => by omega
  exact W.empty_notMem hfalse

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515072.main) := by
  rintro ⟨M₀, M₁, _, _, e, hM₀, hM₁, he⟩
  have he0 : e (pure 0) = (1, 1) := by
    have hZ := he (pure 0) (e.symm (1, 1))
    rw [usum_zero_left, e.apply_symm_apply] at hZ
    change (1, 1) = e (pure 0) * (1 : M₀ × M₁) at hZ
    rw [mul_one] at hZ
    exact hZ.symm
  let a : M₀ := (e (pure 1)).1
  let b : M₁ := (e (pure 1)).2
  have hfact : usum (e.symm (a, 1)) (e.symm (1, b)) = pure 1 := by
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
    ext <;> simp [a, b]
  rcases usum_eq_pure_one hfact with hL | hR
  · have ha : a = 1 := by
      have := congrArg e hL
      rw [e.apply_symm_apply, he0] at this
      exact congrArg Prod.fst this
    obtain ⟨x, hx⟩ := @exists_ne M₀ hM₀ 1
    let U := e.symm (x, 1)
    have hU : U ≠ pure 0 := fun h => hx (by
      have := congrArg e h
      rw [e.apply_symm_apply, he0] at this
      exact congrArg Prod.fst this)
    obtain ⟨V, hV⟩ := exists_usum_pure_one hU
    have hbV : b * (e V).2 = 1 := by
      have := congrArg e hV
      rw [he, e.apply_symm_apply] at this
      have hb' := congrArg Prod.snd this
      simpa [b] using hb'
    let W := e.symm (1, (e V).2)
    have hW : usum (pure 1) W = pure 0 := by
      apply e.injective
      rw [he, e.apply_symm_apply, he0]
      ext
      · simp [a, ha]
      · simpa [b] using hbV
    exact usum_pure_one_ne_pure_zero W hW
  · have hb : b = 1 := by
      have := congrArg e hR
      rw [e.apply_symm_apply, he0] at this
      exact congrArg Prod.snd this
    obtain ⟨y, hy⟩ := @exists_ne M₁ hM₁ 1
    let U := e.symm (1, y)
    have hU : U ≠ pure 0 := fun h => hy (by
      have := congrArg e h
      rw [e.apply_symm_apply, he0] at this
      exact congrArg Prod.snd this)
    obtain ⟨V, hV⟩ := exists_usum_pure_one hU
    have haV : a * (e V).1 = 1 := by
      have := congrArg e hV
      rw [he, e.apply_symm_apply] at this
      have ha' := congrArg Prod.fst this
      simpa [a] using ha'
    let W := e.symm ((e V).1, 1)
    have hW : usum (pure 1) W = pure 0 := by
      apply e.injective
      rw [he, e.apply_symm_apply, he0]
      ext
      · simpa [a] using haV
      · simp [b, hb]
    exact usum_pure_one_ne_pure_zero W hW
