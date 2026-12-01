import OMAStatements.S_arxiv_2211_11626

namespace OMA.S_arxiv_2211_11626

private lemma char_two_add_self {R : Type*} [Ring R] [Algebra F R] (x : R) : x + x = 0 := by
  have h2 : (1 : F) + 1 = 0 := by decide
  have h1 : (1 : R) + 1 = 0 := by
    simpa [map_add, map_one, map_zero] using congrArg (algebraMap F R) h2
  calc
    x + x = 1 * x + 1 * x := by rw [one_mul]
    _ = ((1 : R) + 1) * x := (add_mul 1 1 x).symm
    _ = 0 * x := by rw [h1]
    _ = 0 := zero_mul x

private lemma exists_omega : ∃ ω : E, ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 = ω + 1 := by
  classical
  haveI : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = 4 := by
    simpa using GaloisField.card 2 2 (by norm_num)
  have hlt : ({(0 : E), 1} : Finset E).card < (Finset.univ : Finset E).card := by
    rw [Finset.card_univ, hcard]
    exact lt_of_le_of_lt (Finset.card_le_two) (by norm_num)
  obtain ⟨ω, _, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω
  obtain ⟨hω0, hω1⟩ := hω
  refine ⟨ω, hω0, hω1, ?_⟩
  have hucard : Fintype.card Eˣ = 3 := by
    rw [Fintype.card_units, hcard]
  have hpow : (Units.mk0 ω hω0) ^ 3 = 1 := by
    rw [← hucard]
    exact pow_card_eq_one
  have hω3 : ω ^ 3 = 1 := by
    simpa using congrArg Units.val hpow
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    calc
      (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hω3
  have hpoly : ω ^ 2 + ω + 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
  have hadd : (ω ^ 2 + ω + 1) + (ω + 1) = ω ^ 2 := by
    calc
      (ω ^ 2 + ω + 1) + (ω + 1) = ω ^ 2 + (ω + ω) + (1 + 1) := by ring
      _ = ω ^ 2 + 0 + 0 := by rw [char_two_add_self ω, char_two_add_self (1 : E)]
      _ = ω ^ 2 := by ring
  calc
    ω ^ 2 = (ω ^ 2 + ω + 1) + (ω + 1) := hadd.symm
    _ = 0 + (ω + 1) := by rw [hpoly]
    _ = ω + 1 := zero_add _

private lemma linearIndependent_one_omega {ω : E} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1) :
    LinearIndependent F ![((1 : E)), ω] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : c 0 • (1 : E) + c 1 • ω = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have h01 : ∀ x : F, x = 0 ∨ x = 1 := by decide
  rcases h01 (c 0) with h0 | h0 <;> rcases h01 (c 1) with h1 | h1
  · fin_cases i <;> simp [h0, h1]
  · simp [h0, h1] at hsum; exact absurd hsum hω0
  · simp [h0, h1] at hsum
  · simp [h0, h1] at hsum
    have hω_eq : ω = 1 := by
      calc
        ω = (1 + ω) + 1 := by
          rw [add_comm (1 : E) ω, add_assoc, char_two_add_self (1 : E), add_zero]
        _ = 0 + 1 := by rw [hsum]
        _ = 1 := zero_add 1
    exact absurd hω_eq hω1

private lemma linearIndependent_one_one_add_omega {ω : E} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1) :
    LinearIndependent F ![((1 : E)), 1 + ω] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : c 0 • (1 : E) + c 1 • (1 + ω) = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have h01 : ∀ x : F, x = 0 ∨ x = 1 := by decide
  rcases h01 (c 0) with h0 | h0 <;> rcases h01 (c 1) with h1 | h1
  · fin_cases i <;> simp [h0, h1]
  · simp [h0, h1] at hsum
    have hω_eq : ω = 1 := by
      calc
        ω = (1 + ω) + 1 := by
          rw [add_comm (1 : E) ω, add_assoc, char_two_add_self (1 : E), add_zero]
        _ = 0 + 1 := by rw [hsum]
        _ = 1 := zero_add 1
    exact absurd hω_eq hω1
  · simp [h0, h1] at hsum
  · simp [h0, h1] at hsum
    have hsum' : ω = 0 := by
      calc
        ω = (1 + 1) + ω := by rw [char_two_add_self (1 : E), zero_add]
        _ = 1 + (1 + ω) := by rw [add_assoc]
        _ = 0 := hsum
    exact absurd hsum' hω0

private lemma summandRank_pos_of_ne_bot {U : Submodule F V} (hU : U ≠ ⊥) :
    1 ≤ summandRank U := by
  unfold summandRank
  have hspan_ne : Submodule.span E (U : Set V) ≠ ⊥ := by
    intro hbot
    apply hU
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : x ∈ Submodule.span E (U : Set V) := Submodule.subset_span hx
    rw [hbot] at hx'
    exact hx'
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hspan_ne
  haveI : Nontrivial (Submodule.span E (U : Set V)) := ⟨⟨⟨x, hx⟩, 0, by simpa using hx0⟩⟩
  exact Nat.succ_le_of_lt Module.finrank_pos

private lemma span_image_span_range {K : Type} [Field K] [Algebra F K]
    (g : (V × V) →ₗ[F] (Fin 4 → K)) {m : ℕ} (f : Fin m → V × V) :
    Submodule.span K (g '' (Submodule.span F (Set.range f) : Set (V × V))) =
      Submodule.span K (Set.range (g ∘ f)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    · simp
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [map_smul, ← algebraMap_smul K c (g a)]
      exact Submodule.smul_mem _ _ ha
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨f i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩

private lemma imageRank_span_range {K : Type} [Field K] [Algebra F K]
    (g : (V × V) →ₗ[F] (Fin 4 → K)) {m : ℕ} (f : Fin m → V × V) :
    imageRank K g (Submodule.span F (Set.range f)) =
      Module.finrank K (Submodule.span K (Set.range (g ∘ f))) := by
  unfold imageRank
  rw [span_image_span_range]

private lemma finrank_span_range_le {R M : Type*} [DivisionRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (f : Fin m → M) :
    Module.finrank R (Submodule.span R (Set.range f)) ≤ m := by
  classical
  have hrange : Set.range f = ((Finset.univ.image f : Finset M) : Set M) := by
    ext x; simp
  rw [hrange]
  exact (finrank_span_le_card _).trans
    (by simpa using (Finset.card_image_le (f := f) (s := Finset.univ)).trans (by simp))

private lemma finrank_le_summandRank_of_le_std (W : Submodule F V)
    (hW : W ≤ Submodule.span F (Set.range ![((1 : E), (0 : E)), ((0 : E), (1 : E))])) :
    Module.finrank F W ≤ summandRank W := by
  have hcard : Module.finrank F (Submodule.span F
      (Set.range ![((1 : E), (0 : E)), ((0 : E), (1 : E))])) ≤ 2 :=
    finrank_span_range_le _
  have hle2 : Module.finrank F W ≤ 2 := (Submodule.finrank_mono hW).trans hcard
  interval_cases h : Module.finrank F W
  · exact Nat.zero_le _
  · apply summandRank_pos_of_ne_bot
    intro hbot
    rw [hbot, finrank_bot] at h
    omega
  · have hlin : LinearIndependent F ![((1 : E), (0 : E)), ((0 : E), (1 : E))] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hsum : (c 0 • (1 : E), c 1 • (1 : E)) = ((0 : E), (0 : E)) := by
        simpa [Fin.sum_univ_two] using hc
      have h0 : c 0 = 0 := by
        have := congrArg Prod.fst hsum
        have h01 : ∀ x : F, x = 0 ∨ x = 1 := by decide
        rcases h01 (c 0) with hx | hx
        · exact hx
        · simp [hx] at this
      have h1 : c 1 = 0 := by
        have := congrArg Prod.snd hsum
        have h01 : ∀ x : F, x = 0 ∨ x = 1 := by decide
        rcases h01 (c 1) with hx | hx
        · exact hx
        · simp [hx] at this
      fin_cases i <;> assumption
    have htop_dim : Module.finrank F (Submodule.span F
        (Set.range ![((1 : E), (0 : E)), ((0 : E), (1 : E))])) = 2 := by
      simpa using finrank_span_eq_card hlin
    have hWeq : W = Submodule.span F
        (Set.range ![((1 : E), (0 : E)), ((0 : E), (1 : E))]) :=
      Submodule.eq_of_le_of_finrank_eq hW (by rw [h, htop_dim])
    have hspan_top : Submodule.span E (W : Set V) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have h10 : ((1 : E), (0 : E)) ∈ Submodule.span E (W : Set V) :=
        Submodule.subset_span (by rw [hWeq]; exact Submodule.subset_span ⟨0, rfl⟩)
      have h01 : ((0 : E), (1 : E)) ∈ Submodule.span E (W : Set V) :=
        Submodule.subset_span (by rw [hWeq]; exact Submodule.subset_span ⟨1, rfl⟩)
      have hv : v = v.1 • ((1 : E), (0 : E)) + v.2 • ((0 : E), (1 : E)) := by
        ext <;> simp
      rw [hv]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ h10) (Submodule.smul_mem _ _ h01)
    unfold summandRank
    rw [hspan_top, finrank_top, Module.finrank_prod, Module.finrank_self]

private lemma sumIndependent_basis4 :
    sumIndependent (Submodule.span F (Set.range
      ![(((1 : E), (0 : E)), ((0 : E), (0 : E))),
        (((0 : E), (1 : E)), ((0 : E), (0 : E))),
        (((0 : E), (0 : E)), ((1 : E), (0 : E))),
        (((0 : E), (0 : E)), ((0 : E), (1 : E)))])) := by
  intro W hW
  let std : Submodule F V := Submodule.span F (Set.range ![((1 : E), (0 : E)), ((0 : E), (1 : E))])
  have h1 : W.map (LinearMap.fst F V V) ≤ std := by
    refine (Submodule.map_mono hW).trans ?_
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  have h2 : W.map (LinearMap.snd F V V) ≤ std := by
    refine (Submodule.map_mono hW).trans ?_
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  have hle_prod : W ≤ (W.map (LinearMap.fst F V V)).prod (W.map (LinearMap.snd F V V)) := by
    intro x hx
    exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
  have hdim_le : Module.finrank F W ≤
      Module.finrank F (W.map (LinearMap.fst F V V)) +
      Module.finrank F (W.map (LinearMap.snd F V V)) := by
    calc
      Module.finrank F W ≤
          Module.finrank F ((W.map (LinearMap.fst F V V)).prod (W.map (LinearMap.snd F V V))) :=
        Submodule.finrank_mono hle_prod
      _ = Module.finrank F (W.map (LinearMap.fst F V V)) +
          Module.finrank F (W.map (LinearMap.snd F V V)) := by
        let e : ↥((W.map (LinearMap.fst F V V)).prod (W.map (LinearMap.snd F V V))) ≃ₗ[F]
            ↥(W.map (LinearMap.fst F V V)) × ↥(W.map (LinearMap.snd F V V)) :=
          { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun y => ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [LinearEquiv.finrank_eq e, Module.finrank_prod]
  exact hdim_le.trans (add_le_add
    (finrank_le_summandRank_of_le_std _ h1)
    (finrank_le_summandRank_of_le_std _ h2))

private lemma exists_smul_of_line_left {K : Type} [Field K] [Algebra F K]
    (g : (V × V) →ₗ[F] (Fin 4 → K))
    (hg : ∀ U, sumIndependent U ↔ imageRank K g U = Module.finrank F U)
    {ω : E} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1) {v : V} (hv : v ≠ 0) :
    ∃ a : K, g (ω • v, (0 : V)) = a • g (v, (0 : V)) := by
  have hv_lin : LinearIndependent F ![((v, (0 : V)) : V × V), ((ω • v, (0 : V)) : V × V)] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : c 0 • v + c 1 • (ω • v) = 0 := by
      simpa [Fin.sum_univ_two] using congrArg Prod.fst hc
    have hscalar : (c 0 • (1 : E) + c 1 • ω) • v = 0 := by
      calc
        (c 0 • (1 : E) + c 1 • ω) • v = (c 0 • (1 : E)) • v + (c 1 • ω) • v := add_smul _ _ _
        _ = c 0 • ((1 : E) • v) + c 1 • (ω • v) := by rw [smul_assoc, smul_assoc]
        _ = c 0 • v + c 1 • (ω • v) := by rw [one_smul]
        _ = 0 := hsum
    have hcoef : c 0 • (1 : E) + c 1 • ω = 0 := (smul_eq_zero.mp hscalar).resolve_right hv
    have hli := linearIndependent_one_omega hω0 hω1
    rw [Fintype.linearIndependent_iff] at hli
    exact hli c (by simpa [Fin.sum_univ_two] using hcoef) i
  have hgv_ne : g (v, (0 : V)) ≠ 0 := by
    let U1 : Submodule F (V × V) := Submodule.span F (Set.range ![((v, (0 : V)) : V × V)])
    have hU1_ind : sumIndependent U1 := by
      intro W hW
      have hle1 : Module.finrank F W ≤ 1 :=
        (Submodule.finrank_mono hW).trans (finrank_span_range_le _)
      by_cases hbot : W = ⊥
      · rw [hbot, finrank_bot]; exact Nat.zero_le _
      · obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hx2 : x.2 = 0 := by
          have hxU := hW hxW
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hxU
          · rintro _ ⟨i, rfl⟩; fin_cases i; rfl
          · rfl
          · intro a b _ _ ha hb; simp [ha, hb]
          · intro c a _ ha; simp [ha]
        have hx1 : x.1 ≠ 0 := by
          intro h1; apply hx0; exact Prod.ext h1 hx2
        have hmap1 : W.map (LinearMap.fst F V V) ≠ ⊥ := by
          intro hb
          have : x.1 ∈ (⊥ : Submodule F V) := hb ▸ ⟨x, hxW, rfl⟩
          exact hx1 this
        have hr1 := summandRank_pos_of_ne_bot hmap1
        omega
    have hU1_dim : Module.finrank F U1 = 1 := by
      have hli1 : LinearIndependent F ![((v, (0 : V)) : V × V)] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        fin_cases i
        have h0 : c 0 • v = 0 := by simpa using congrArg Prod.fst hc
        have h01 : ∀ x : F, x = 0 ∨ x = 1 := by decide
        rcases h01 (c 0) with hx | hx
        · exact hx
        · simp [hx] at h0; exact absurd h0 hv
      simpa [U1] using finrank_span_eq_card hli1
    have himg1 : imageRank K g U1 = 1 := (hg U1).mp hU1_ind |>.trans hU1_dim
    intro hzero
    have hspan0 : Submodule.span K (Set.range (g ∘ ![((v, (0 : V)) : V × V)])) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      exact hzero
    rw [imageRank_span_range, hspan0, finrank_bot] at himg1
    omega
  let f : Fin 2 → V × V := ![((v, (0 : V)) : V × V), ((ω • v, (0 : V)) : V × V)]
  let U : Submodule F (V × V) := Submodule.span F (Set.range f)
  have hU_dim : Module.finrank F U = 2 := by
    simpa [U, f] using finrank_span_eq_card hv_lin
  have hU_not_ind : ¬ sumIndependent U := by
    intro hind
    have hineq := hind U le_rfl
    rw [hU_dim] at hineq
    have hmap2 : U.map (LinearMap.snd F V V) = ⊥ := by
      rw [Submodule.map_span, Submodule.span_eq_bot]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i <;> rfl
    have hr2 : summandRank (U.map (LinearMap.snd F V V)) = 0 := by
      rw [hmap2]; unfold summandRank; simp
    have hmap1_le : Submodule.span E (U.map (LinearMap.fst F V V) : Set V) ≤
        Submodule.span E ({v} : Set V) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span (Set.mem_singleton v)
        · exact Submodule.smul_mem _ ω (Submodule.subset_span (Set.mem_singleton v))
      · exact Submodule.zero_mem _
      · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        simpa [algebraMap_smul] using Submodule.smul_mem _ (algebraMap F E c) ha
    have hr1 : summandRank (U.map (LinearMap.fst F V V)) ≤ 1 := by
      unfold summandRank
      exact (Submodule.finrank_mono hmap1_le).trans (by simpa using finrank_span_le_card ({v} : Set V))
    omega
  have himg_ne : imageRank K g U ≠ 2 := by
    intro heq
    exact hU_not_ind ((hg U).mpr (heq.trans hU_dim.symm))
  have hnot_li : ¬ LinearIndependent K (g ∘ f) := by
    intro hli
    apply himg_ne
    rw [imageRank_span_range]
    simpa using finrank_span_eq_card hli
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨c, hcsum, i0, hi0⟩ := hnot_li
  have hrel : c 0 • g (v, (0 : V)) + c 1 • g (ω • v, (0 : V)) = 0 := by
    simpa [f, Fin.sum_univ_two] using hcsum
  have hc1 : c 1 ≠ 0 := by
    intro h1
    rw [h1, zero_smul, add_zero] at hrel
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hrel).resolve_right hgv_ne
    fin_cases i0
    · exact hi0 hc0
    · exact hi0 h1
  refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
  have h1 : c 1 • g (ω • v, (0 : V)) = -(c 0 • g (v, (0 : V))) := eq_neg_of_add_eq_zero_right hrel
  calc
    g (ω • v, (0 : V)) = (c 1)⁻¹ • (c 1 • g (ω • v, (0 : V))) := by
      rw [inv_smul_smul₀ hc1]
    _ = (c 1)⁻¹ • -(c 0 • g (v, (0 : V))) := by rw [h1]
    _ = (-(c 1)⁻¹ * c 0) • g (v, (0 : V)) := by
      rw [smul_neg, smul_smul, neg_mul, neg_smul]

private lemma exists_smul_of_line_right {K : Type} [Field K] [Algebra F K]
    (g : (V × V) →ₗ[F] (Fin 4 → K))
    (hg : ∀ U, sumIndependent U ↔ imageRank K g U = Module.finrank F U)
    {ω : E} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1) {v : V} (hv : v ≠ 0) :
    ∃ a : K, g ((0 : V), ω • v) = a • g ((0 : V), v) := by
  let swap : (V × V) ≃ₗ[F] (V × V) := LinearEquiv.prodComm F V V
  let g' : (V × V) →ₗ[F] (Fin 4 → K) := g.comp swap.toLinearMap
  have hg' : ∀ U, sumIndependent U ↔ imageRank K g' U = Module.finrank F U := by
    intro U
    have hmap_ind : sumIndependent (U.map swap.toLinearMap) ↔ sumIndependent U := by
      constructor
      · intro h W hW
        have hW' := h (W.map swap.toLinearMap) (Submodule.map_mono hW)
        have hdim : Module.finrank F (W.map swap.toLinearMap) = Module.finrank F W :=
          LinearEquiv.finrank_map_eq swap W
        have hf : (W.map swap.toLinearMap).map (LinearMap.fst F V V) =
            W.map (LinearMap.snd F V V) := by
          ext y; simp [swap]
        have hs : (W.map swap.toLinearMap).map (LinearMap.snd F V V) =
            W.map (LinearMap.fst F V V) := by
          ext y; simp [swap]
        rw [hdim, hf, hs, add_comm] at hW'
        exact hW'
      · intro h W hW
        let W0 := W.comap swap.toLinearMap
        have hW_eq : W0.map swap.toLinearMap = W := by
          ext x
          exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy,
            fun hx => ⟨swap.symm x, by simpa [W0] using hx, swap.apply_symm_apply x⟩⟩
        have hW0_le : W0 ≤ U := by
          intro x hx
          have : swap x ∈ U.map swap.toLinearMap := hW hx
          rcases this with ⟨y, hy, hyx⟩
          exact swap.injective hyx ▸ hy
        have hW0 := h W0 hW0_le
        have hdim : Module.finrank F W = Module.finrank F W0 := by
          rw [← hW_eq, LinearEquiv.finrank_map_eq swap W0]
        have hf : W.map (LinearMap.fst F V V) = W0.map (LinearMap.snd F V V) := by
          rw [← hW_eq]; ext y; simp [swap]
        have hs : W.map (LinearMap.snd F V V) = W0.map (LinearMap.fst F V V) := by
          rw [← hW_eq]; ext y; simp [swap]
        rw [hdim, hf, hs, add_comm]
        exact hW0
    have himg : imageRank K g' U = imageRank K g (U.map swap.toLinearMap) := by
      have hset : g' '' (U : Set (V × V)) = g '' ((U.map swap.toLinearMap) : Set (V × V)) := by
        ext y
        simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, g', swap,
          LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.prodComm_apply]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.swap, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
      unfold imageRank
      rw [hset]
    have hdim : Module.finrank F (U.map swap.toLinearMap) = Module.finrank F U :=
      LinearEquiv.finrank_map_eq swap U
    rw [← hmap_ind, hg, himg, hdim]
  simpa [g', swap] using exists_smul_of_line_left g' hg' hω0 hω1 hv

private lemma sumIndependent_of_diag_pair {p q : Fin 2 → V}
    (hp : LinearIndependent F p) (hq : LinearIndependent F q) :
    sumIndependent (Submodule.span F (Set.range (fun i => (p i, q i)))) := by
  let f : Fin 2 → V × V := fun i => (p i, q i)
  intro W hW
  have hle2 : Module.finrank F W ≤ 2 :=
    (Submodule.finrank_mono hW).trans (finrank_span_range_le f)
  by_cases hbot : W = ⊥
  · rw [hbot, finrank_bot]; exact Nat.zero_le _
  · obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hxU : x ∈ Submodule.span F (Set.range f) := hW hxW
    have hex : ∃ c : Fin 2 → F, ∑ i : Fin 2, c i • f i = x := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hxU
      · rintro _ ⟨i, rfl⟩
        refine ⟨fun j => if j = i then 1 else 0, ?_⟩
        fin_cases i <;> simp [Fin.sum_univ_two]
      · exact ⟨0, by simp⟩
      · rintro a b _ _ ⟨ca, rfl⟩ ⟨cb, rfl⟩
        exact ⟨ca + cb, by simp [Finset.sum_add_distrib, add_smul]⟩
      · rintro r a _ ⟨ca, rfl⟩
        exact ⟨r • ca, by simp [Finset.smul_sum, smul_smul]⟩
    obtain ⟨c, rfl⟩ := hex
    have hc_ne : c ≠ 0 := by
      intro hc0; apply hx0; simp [hc0]
    have hfst_ne : (∑ i : Fin 2, c i • f i).1 ≠ 0 := by
      intro h0
      apply hc_ne
      ext i
      rw [Fintype.linearIndependent_iff] at hp
      exact hp c (by simpa [f] using h0) i
    have hsnd_ne : (∑ i : Fin 2, c i • f i).2 ≠ 0 := by
      intro h0
      apply hc_ne
      ext i
      rw [Fintype.linearIndependent_iff] at hq
      exact hq c (by simpa [f] using h0) i
    have hmap1 : W.map (LinearMap.fst F V V) ≠ ⊥ := by
      intro hb
      have : (∑ i : Fin 2, c i • f i).1 ∈ (⊥ : Submodule F V) := hb ▸ ⟨_, hxW, rfl⟩
      exact hfst_ne this
    have hmap2 : W.map (LinearMap.snd F V V) ≠ ⊥ := by
      intro hb
      have : (∑ i : Fin 2, c i • f i).2 ∈ (⊥ : Submodule F V) := hb ▸ ⟨_, hxW, rfl⟩
      exact hsnd_ne this
    have hr1 := summandRank_pos_of_ne_bot hmap1
    have hr2 := summandRank_pos_of_ne_bot hmap2
    omega

private theorem main_proof : type_of% @OMA.S_arxiv_2211_11626.main := by
  intro K _ _ _
  rintro ⟨g, hg⟩
  obtain ⟨ω, hω0, hω1, hω2⟩ := exists_omega
  let v1 : V := (1, 0)
  let v2 : V := (ω, 0)
  let v3 : V := (0, 1)
  let v4 : V := (0, ω)
  let b : Fin 4 → V × V := ![(v1, 0), (v3, 0), (0, v1), (0, v3)]
  have hb_li : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h11 : c 0 • (1 : E) = 0 := by
      have := congrArg (fun p : V × V => p.1.1) hc
      simpa [b, v1, v3, Fin.sum_univ_four] using this
    have h12 : c 1 • (1 : E) = 0 := by
      have := congrArg (fun p : V × V => p.1.2) hc
      simpa [b, v1, v3, Fin.sum_univ_four] using this
    have h21 : c 2 • (1 : E) = 0 := by
      have := congrArg (fun p : V × V => p.2.1) hc
      simpa [b, v1, v3, Fin.sum_univ_four] using this
    have h22 : c 3 • (1 : E) = 0 := by
      have := congrArg (fun p : V × V => p.2.2) hc
      simpa [b, v1, v3, Fin.sum_univ_four] using this
    have hscalar : ∀ x : F, x • (1 : E) = 0 → x = 0 := by
      intro x hx
      have h01 : ∀ y : F, y = 0 ∨ y = 1 := by decide
      rcases h01 x with rfl | rfl
      · rfl
      · simp at hx
    fin_cases i
    · exact hscalar _ h11
    · exact hscalar _ h12
    · exact hscalar _ h21
    · exact hscalar _ h22
  have hB_dim : Module.finrank F (Submodule.span F (Set.range b)) = 4 := by
    simpa using finrank_span_eq_card hb_li
  have hB_img : Module.finrank K (Submodule.span K (Set.range (g ∘ b))) = 4 := by
    rw [← imageRank_span_range]
    exact (hg _).mp sumIndependent_basis4 |>.trans hB_dim
  have hgb_li : LinearIndependent K (g ∘ b) := by
    have htop : Submodule.span K (Set.range (g ∘ b)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa using hB_img)
    exact linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [htop]) (by simp)
  let x1 := g (v1, 0)
  let x2 := g (v2, 0)
  let x3 := g (v3, 0)
  let x4 := g (v4, 0)
  let y1 := g (0, v1)
  let y2 := g (0, v2)
  let y3 := g (0, v3)
  let y4 := g (0, v4)
  have hx13_ind : ∀ α β : K, α • x1 + β • x3 = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    rw [Fintype.linearIndependent_iff] at hgb_li
    have hsum : ∑ i : Fin 4, (![α, β, 0, 0] : Fin 4 → K) i • (g ∘ b) i = 0 := by
      simpa [Fin.sum_univ_four, b, x1, x3] using h
    exact ⟨hgb_li ![α, β, 0, 0] hsum 0, hgb_li ![α, β, 0, 0] hsum 1⟩
  have hy13_ind : ∀ α β : K, α • y1 + β • y3 = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    rw [Fintype.linearIndependent_iff] at hgb_li
    have hsum : ∑ i : Fin 4, (![0, 0, α, β] : Fin 4 → K) i • (g ∘ b) i = 0 := by
      simpa [Fin.sum_univ_four, b, y1, y3] using h
    exact ⟨hgb_li ![0, 0, α, β] hsum 2, hgb_li ![0, 0, α, β] hsum 3⟩
  -- Left summand constraints: x2 = a • x1, x4 = a • x3, a^2 = a + 1
  obtain ⟨a, ha⟩ := exists_smul_of_line_left g hg hω0 hω1 (v := v1) (by simp [v1])
  have hx2 : x2 = a • x1 := by simpa [x2, x1, v2, v1] using ha
  obtain ⟨a', ha'⟩ := exists_smul_of_line_left g hg hω0 hω1 (v := v3) (by simp [v3])
  have hx4 : x4 = a' • x3 := by simpa [x4, x3, v4, v3] using ha'
  obtain ⟨lam, hlam⟩ := exists_smul_of_line_left g hg hω0 hω1 (v := (1, 1)) (by simp)
  have h11 : (x2 + x4) = lam • (x1 + x3) := by
    have hv : (ω • ((1 : E), (1 : E)), (0 : V)) = (v2, (0 : V)) + (v4, (0 : V)) := by
      ext <;> simp [v2, v4]
    have hv' : (((1 : E), (1 : E)), (0 : V)) = (v1, (0 : V)) + (v3, (0 : V)) := by
      ext <;> simp [v1, v3]
    rw [hv, hv', map_add, map_add] at hlam
    exact hlam
  have ha'_eq : a' = a := by
    have h0 : (a - lam) • x1 + (a' - lam) • x3 = 0 := by
      rw [sub_smul, sub_smul]
      rw [hx2, hx4, smul_add] at h11
      have := sub_eq_zero.mpr h11
      abel_nf at this ⊢
      exact this
    obtain ⟨h1, h2⟩ := hx13_ind _ _ h0
    have h1' : a = lam := sub_eq_zero.mp h1
    have h2' : a' = lam := sub_eq_zero.mp h2
    exact h2'.trans h1'.symm
  rw [ha'_eq] at hx4
  obtain ⟨mu, hmu⟩ := exists_smul_of_line_left g hg hω0 hω1 (v := (1, ω)) (by simp)
  have h1w : x2 + x3 + x4 = mu • (x1 + x4) := by
    have hv : (ω • ((1 : E), ω), (0 : V)) = (v2, (0 : V)) + (v3, (0 : V)) + (v4, (0 : V)) := by
      ext <;> simp [v2, v3, v4, ← sq, hω2, add_comm]
    have hv' : (((1 : E), ω), (0 : V)) = (v1, (0 : V)) + (v4, (0 : V)) := by
      ext <;> simp [v1, v4]
    rw [hv, hv', map_add, map_add, map_add] at hmu
    exact hmu
  have ha2 : a ^ 2 = a + 1 := by
    have h0 : (a - mu) • x1 + (1 + a - mu * a) • x3 = 0 := by
      rw [hx2, hx4] at h1w
      have h1w' : a • x1 + (1 + a) • x3 = mu • x1 + (mu * a) • x3 := by
        simpa [smul_add, add_smul, smul_smul, one_smul, add_assoc] using h1w
      have := sub_eq_zero.mpr h1w'
      rw [sub_smul, sub_smul]
      abel_nf at this ⊢
      exact this
    obtain ⟨h1, h2⟩ := hx13_ind _ _ h0
    have hmu_eq : mu = a := (sub_eq_zero.mp h1).symm
    have h2' : 1 + a = mu * a := sub_eq_zero.mp h2
    rw [hmu_eq] at h2'
    calc
      a ^ 2 = a * a := sq a
      _ = 1 + a := h2'.symm
      _ = a + 1 := add_comm 1 a
  -- Right summand constraints: y2 = c • y1, y4 = c • y3, c^2 = c + 1
  obtain ⟨c, hc⟩ := exists_smul_of_line_right g hg hω0 hω1 (v := v1) (by simp [v1])
  have hy2 : y2 = c • y1 := by simpa [y2, y1, v2, v1] using hc
  obtain ⟨c', hc'⟩ := exists_smul_of_line_right g hg hω0 hω1 (v := v3) (by simp [v3])
  have hy4 : y4 = c' • y3 := by simpa [y4, y3, v4, v3] using hc'
  obtain ⟨lam2, hlam2⟩ := exists_smul_of_line_right g hg hω0 hω1 (v := (1, 1)) (by simp)
  have hr11 : (y2 + y4) = lam2 • (y1 + y3) := by
    have hv : ((0 : V), ω • ((1 : E), (1 : E))) = ((0 : V), v2) + ((0 : V), v4) := by
      ext <;> simp [v2, v4]
    have hv' : ((0 : V), ((1 : E), (1 : E))) = ((0 : V), v1) + ((0 : V), v3) := by
      ext <;> simp [v1, v3]
    rw [hv, hv', map_add, map_add] at hlam2
    exact hlam2
  have hc'_eq : c' = c := by
    have h0 : (c - lam2) • y1 + (c' - lam2) • y3 = 0 := by
      rw [sub_smul, sub_smul]
      rw [hy2, hy4, smul_add] at hr11
      have := sub_eq_zero.mpr hr11
      abel_nf at this ⊢
      exact this
    obtain ⟨h1, h2⟩ := hy13_ind _ _ h0
    exact (sub_eq_zero.mp h2).trans (sub_eq_zero.mp h1).symm
  rw [hc'_eq] at hy4
  obtain ⟨mu2, hmu2⟩ := exists_smul_of_line_right g hg hω0 hω1 (v := (1, ω)) (by simp)
  have hr1w : y2 + y3 + y4 = mu2 • (y1 + y4) := by
    have hv : ((0 : V), ω • ((1 : E), ω)) = ((0 : V), v2) + ((0 : V), v3) + ((0 : V), v4) := by
      ext <;> simp [v2, v3, v4, ← sq, hω2, add_comm]
    have hv' : ((0 : V), ((1 : E), ω)) = ((0 : V), v1) + ((0 : V), v4) := by
      ext <;> simp [v1, v4]
    rw [hv, hv', map_add, map_add, map_add] at hmu2
    exact hmu2
  have hc2 : c ^ 2 = c + 1 := by
    have h0 : (c - mu2) • y1 + (1 + c - mu2 * c) • y3 = 0 := by
      rw [hy2, hy4] at hr1w
      have hr1w' : c • y1 + (1 + c) • y3 = mu2 • y1 + (mu2 * c) • y3 := by
        simpa [smul_add, add_smul, smul_smul, one_smul, add_assoc] using hr1w
      have := sub_eq_zero.mpr hr1w'
      rw [sub_smul, sub_smul]
      abel_nf at this ⊢
      exact this
    obtain ⟨h1, h2⟩ := hy13_ind _ _ h0
    have hmu2_eq : mu2 = c := (sub_eq_zero.mp h1).symm
    have h2' : 1 + c = mu2 * c := sub_eq_zero.mp h2
    rw [hmu2_eq] at h2'
    calc
      c ^ 2 = c * c := sq c
      _ = 1 + c := h2'.symm
      _ = c + 1 := add_comm 1 c
  -- Now (c + a) * (c + a + 1) = 0 in characteristic 2, so c = a or c + 1 = a
  have hprod0 : (c + a) * (c + a + 1) = 0 := by
    have h2ac : c * a + c * a = 0 := char_two_add_self (c * a)
    have h2c : c + c = 0 := char_two_add_self c
    have h2a : a + a = 0 := char_two_add_self a
    have h21 : (1 : K) + 1 = 0 := char_two_add_self 1
    calc
      (c + a) * (c + a + 1) = c ^ 2 + a ^ 2 + (c * a + c * a) + c + a := by ring
      _ = (c + 1) + (a + 1) + 0 + c + a := by rw [hc2, ha2, h2ac]
      _ = (c + c) + (a + a) + (1 + 1) := by ring
      _ = 0 + 0 + 0 := by rw [h2c, h2a, h21]
      _ = 0 := by ring
  have hp_li : LinearIndependent F ![v1, v2] := by
    rw [Fintype.linearIndependent_iff]
    intro d hd i
    have hfst : d 0 • (1 : E) + d 1 • ω = 0 := by
      simpa [v1, v2, Fin.sum_univ_two] using congrArg Prod.fst hd
    have hli := linearIndependent_one_omega hω0 hω1
    rw [Fintype.linearIndependent_iff] at hli
    exact hli d (by simpa [Fin.sum_univ_two] using hfst) i
  rcases mul_eq_zero.mp hprod0 with hca | hca1
  · -- Case 1: c + a = 0, so c = a
    have hceqa : c = a := by
      calc
        c = (c + a) + a := by rw [add_assoc, char_two_add_self a, add_zero]
        _ = 0 + a := by rw [hca]
        _ = a := zero_add a
    let p : Fin 2 → V := ![v1, v2]
    let f : Fin 2 → V × V := fun i => (p i, p i)
    let U : Submodule F (V × V) := Submodule.span F (Set.range f)
    have hU_ind : sumIndependent U := sumIndependent_of_diag_pair hp_li hp_li
    have hf_li : LinearIndependent F f := by
      rw [Fintype.linearIndependent_iff]
      intro d hd i
      rw [Fintype.linearIndependent_iff] at hp_li
      exact hp_li d (by simpa [f, p] using congrArg Prod.fst hd) i
    have hU_dim : Module.finrank F U = 2 := by
      simpa [U] using finrank_span_eq_card hf_li
    have himg_eq : imageRank K g U = 2 := (hg U).mp hU_ind |>.trans hU_dim
    have hgf1 : g (f 1) = a • g (f 0) := by
      have hf0 : f 0 = (v1, (0 : V)) + ((0 : V), v1) := by ext <;> simp [f, p, v1]
      have hf1 : f 1 = (v2, (0 : V)) + ((0 : V), v2) := by ext <;> simp [f, p, v2]
      rw [hf0, hf1, map_add, map_add]
      change x2 + y2 = a • (x1 + y1)
      rw [hx2, hy2, hceqa, smul_add]
    have hspan_le : Submodule.span K (Set.range (g ∘ f)) ≤ Submodule.span K ({g (f 0)} : Set (Fin 4 → K)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (Set.mem_singleton _)
      · change g (f 1) ∈ _
        rw [hgf1]
        exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _))
    have himg_le : imageRank K g U ≤ 1 := by
      rw [imageRank_span_range]
      exact (Submodule.finrank_mono hspan_le).trans
        (by simpa using finrank_span_le_card ({g (f 0)} : Set (Fin 4 → K)))
    omega
  · -- Case 2: c + a + 1 = 0, so 1 + c = a
    have h1ca : 1 + c = a := by
      calc
        1 + c = (c + a + 1) + a := by
          rw [show (c + a + 1) + a = (1 + c) + (a + a) by ring, char_two_add_self a, add_zero]
        _ = 0 + a := by rw [hca1]
        _ = a := zero_add a
    let p : Fin 2 → V := ![v1, v2]
    let q : Fin 2 → V := ![v1, ((1 + ω : E), (0 : E))]
    have hq_li : LinearIndependent F q := by
      rw [Fintype.linearIndependent_iff]
      intro d hd i
      have hfst : d 0 • (1 : E) + d 1 • (1 + ω) = 0 := by
        simpa [q, v1, Fin.sum_univ_two] using congrArg Prod.fst hd
      have hli := linearIndependent_one_one_add_omega hω0 hω1
      rw [Fintype.linearIndependent_iff] at hli
      exact hli d (by simpa [Fin.sum_univ_two] using hfst) i
    let f : Fin 2 → V × V := fun i => (p i, q i)
    let U : Submodule F (V × V) := Submodule.span F (Set.range f)
    have hU_ind : sumIndependent U := sumIndependent_of_diag_pair hp_li hq_li
    have hf_li : LinearIndependent F f := by
      rw [Fintype.linearIndependent_iff]
      intro d hd i
      rw [Fintype.linearIndependent_iff] at hp_li
      exact hp_li d (by simpa [f, p] using congrArg Prod.fst hd) i
    have hU_dim : Module.finrank F U = 2 := by
      simpa [U] using finrank_span_eq_card hf_li
    have himg_eq : imageRank K g U = 2 := (hg U).mp hU_ind |>.trans hU_dim
    have hgf1 : g (f 1) = a • g (f 0) := by
      have hf0 : f 0 = (v1, (0 : V)) + ((0 : V), v1) := by ext <;> simp [f, p, q, v1]
      have hf1 : f 1 = (v2, (0 : V)) + ((0 : V), v1) + ((0 : V), v2) := by
        ext <;> simp [f, p, q, v1, v2]
      rw [hf0, hf1, map_add, map_add, map_add]
      change x2 + y1 + y2 = a • (x1 + y1)
      rw [hx2, hy2, smul_add, add_assoc, ← h1ca, add_smul, one_smul, add_smul, one_smul]
    have hspan_le : Submodule.span K (Set.range (g ∘ f)) ≤ Submodule.span K ({g (f 0)} : Set (Fin 4 → K)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (Set.mem_singleton _)
      · change g (f 1) ∈ _
        rw [hgf1]
        exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _))
    have himg_le : imageRank K g U ≤ 1 := by
      rw [imageRank_span_range]
      exact (Submodule.finrank_mono hspan_le).trans
        (by simpa using finrank_span_le_card ({g (f 0)} : Set (Fin 4 → K)))
    omega

end OMA.S_arxiv_2211_11626

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_11626.main :=
  OMA.S_arxiv_2211_11626.main_proof
