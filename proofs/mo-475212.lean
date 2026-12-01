import OMAStatements.S_mo_475212

namespace OMA.P_mo_475212

lemma fg_nilpotent_pow {R : Type*} [CommRing R] (s : Finset R)
    (hs : ∀ x ∈ s, x ∈ nilradical R) :
    IsNilpotent (Ideal.span (s : Set R)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Ideal.span_empty, ← Ideal.zero_eq_bot]
    exact IsNilpotent.zero
  | insert a s ha ih =>
    have ha_nil : a ∈ nilradical R := hs a (Finset.mem_insert_self a s)
    rcases ha_nil with ⟨k, hk⟩
    have ha_pow : IsNilpotent (Ideal.span ({a} : Set R)) :=
      ⟨k, by rw [Ideal.span_singleton_pow, hk, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.zero_eq_bot]⟩
    have hs_pow : IsNilpotent (Ideal.span (s : Set R)) :=
      ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    rw [Finset.coe_insert, Set.insert_eq, Ideal.span_union, ← Ideal.add_eq_sup]
    exact (Commute.all _ _).isNilpotent_add ha_pow hs_pow

lemma isAdicComplete_of_pow_eq_bot {R : Type*} [CommRing R] {I : Ideal R} {N : ℕ}
    (hN : I ^ N = ⊥) : IsAdicComplete I R where
  haus' x hx := by
    have h := hx N
    rw [hN, Submodule.bot_smul] at h
    exact SModEq.bot.mp h
  prec' f hf := by
    refine ⟨f N, fun n => ?_⟩
    by_cases hn : n ≤ N
    · exact hf hn
    · have hle : N ≤ n := Nat.le_of_not_le hn
      have hNf : f N ≡ f n [SMOD (I ^ N • ⊤ : Submodule R R)] := hf hle
      rw [hN, Submodule.bot_smul] at hNf
      have heq : f N = f n := SModEq.bot.mp hNf
      rw [heq]

end OMA.P_mo_475212

theorem OMA.solution : type_of% @OMA.S_mo_475212.main := by
  intro R _ hfg
  obtain ⟨s, hs⟩ := hfg
  have hsub : ∀ x ∈ s, x ∈ nilradical R := by
    intro x hx
    rw [← hs]
    exact Ideal.subset_span hx
  obtain ⟨N, hN⟩ := OMA.P_mo_475212.fg_nilpotent_pow s hsub
  rw [hs, Ideal.zero_eq_bot] at hN
  exact ⟨⟨N, hN⟩, OMA.P_mo_475212.isAdicComplete_of_pow_eq_bot hN⟩
