import OMAStatements.S_mo_269749

namespace OMA.P269749

open TopologicalSpace Topology Set Filter OMA.S_mo_269749
open scoped unitInterval

/-! ### Part 1: Compactly generated reflection `Kelley` and products with `I` -/

private lemma compactlyGenerated_le (Y : Type) [t : TopologicalSpace Y] :
    TopologicalSpace.compactlyGenerated.{0} Y ≤ t := by
  simp only [TopologicalSpace.compactlyGenerated, ← continuous_iff_coinduced_le,
    continuous_sigma_iff, Sigma.forall]
  exact fun _ f => f.2

/-- Wrapper type carrying the compactly generated (`k`-ification) topology of `Y`. -/
private structure Kelley (Y : Type) where
  val : Y

private instance (Y : Type) [TopologicalSpace Y] : TopologicalSpace (Kelley Y) :=
  TopologicalSpace.induced Kelley.val (TopologicalSpace.compactlyGenerated.{0} Y)

private lemma kelley_val_continuous {Y : Type} [t : TopologicalSpace Y] :
    Continuous (Kelley.val : Kelley Y → Y) :=
  continuous_def.2 fun u hu => ⟨u, compactlyGenerated_le Y u hu, rfl⟩

private lemma continuous_to_kelley_compHaus {Y : Type} [TopologicalSpace Y]
    (S : CompHaus.{0}) (g : C(S, Y)) : Continuous (fun s : S => Kelley.mk (g s)) := by
  rw [continuous_induced_rng]
  refine continuous_def.2 fun u hu => ?_
  rw [TopologicalSpace.compactlyGenerated, isOpen_coinduced, isOpen_sigma_iff] at hu
  exact hu ⟨S, g⟩

private lemma continuous_to_kelley {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y]
    [CompactlyGeneratedSpace Z] {f : Z → Y} (hf : Continuous f) :
    Continuous (fun z => Kelley.mk (f z)) :=
  continuous_from_compactlyGeneratedSpace _ fun K _ _ _ g hg =>
    continuous_to_kelley_compHaus (CompHaus.of K) ⟨f ∘ g, hf.comp hg⟩

private lemma continuous_from_kelley {Y Z : Type} [TopologicalSpace Y] [tZ : TopologicalSpace Z]
    (f : Kelley Y → Z)
    (h : ∀ (S : CompHaus.{0}) (g : C(S, Y)), Continuous (fun s : S => f (Kelley.mk (g s)))) :
    Continuous f := by
  have h1 : Continuous[TopologicalSpace.compactlyGenerated.{0} Y, tZ]
      (fun y => f (Kelley.mk y)) :=
    continuous_from_compactlyGenerated _ h
  rcases h1 with ⟨h1⟩
  exact continuous_def.2 fun u hu => ⟨_, h1 u hu, rfl⟩

private instance (Y : Type) [TopologicalSpace Y] : CompactlyGeneratedSpace (Kelley Y) := by
  refine compactlyGeneratedSpace_of_continuous_maps fun f h => ?_
  refine continuous_from_kelley f fun S g => ?_
  exact h S (fun s => Kelley.mk (g s)) (continuous_to_kelley_compHaus S g)

private instance (Y : Type) [TopologicalSpace Y] [T2Space Y] : T2Space (Kelley Y) := by
  refine ⟨fun x y hxy => ?_⟩
  have hval : x.val ≠ y.val := fun h => hxy (by cases x; cases y; cases h; rfl)
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hval
  exact ⟨Kelley.val ⁻¹' u, Kelley.val ⁻¹' v, hu.preimage kelley_val_continuous,
    hv.preimage kelley_val_continuous, hxu, hyv, huv.preimage Kelley.val⟩

private lemma compactlyGeneratedSpace_prod_I (X : Type) [TopologicalSpace X]
    [CompactlyGeneratedSpace X] : CompactlyGeneratedSpace (X × I) := by
  let Idx := (S : CompHaus.{0}) × C(S, X)
  let q : (Σ i : Idx, i.fst) → X := fun ⟨⟨_, φ⟩, s⟩ => φ s
  have hq_surj : Function.Surjective q := fun x =>
    ⟨⟨⟨CompHaus.of PUnit, ⟨fun _ => x, continuous_const⟩⟩, PUnit.unit⟩, rfl⟩
  have hq_quot : Topology.IsQuotientMap q := ⟨⟨eq_compactlyGenerated (X := X)⟩, hq_surj⟩
  refine compactlyGeneratedSpace_of_continuous_maps fun {Z} _ f hf => ?_
  refine hq_quot.continuous_lift_prod_left ?_
  let e : (Σ i : Idx, i.fst) × I ≃ₜ (Σ i : Idx, i.fst × I) :=
    Homeomorph.sigmaProdDistrib (X := fun i : Idx => (i.fst : Type)) (Y := I)
  have hcomp : Continuous ((fun p : (Σ i : Idx, i.fst) × I => f (q p.1, p.2)) ∘ e.symm) := by
    rw [continuous_sigma_iff]
    intro ⟨S, φ⟩
    exact hf (S × I) (fun p => (φ p.1, p.2)) (φ.2.prodMap continuous_id)
  have heq : (fun p : (Σ i : Idx, i.fst) × I => f (q p.1, p.2)) =
      ((fun p : (Σ i : Idx, i.fst) × I => f (q p.1, p.2)) ∘ e.symm) ∘ e := by
    funext p; simp
  rw [heq]
  exact hcomp.comp e.continuous

/-! ### Part 2: Countable hedgehog `Hedge = (ℕ × I) / (ℕ × {0})` -/

private def hedgeRel (a b : ℕ × I) : Prop := a = b ∨ (a.2 = 0 ∧ b.2 = 0)

private def hedgeSetoid : Setoid (ℕ × I) where
  r := hedgeRel
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun he => Or.inl he.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
      trans := fun h1 h2 => by
        rcases h1 with rfl | ⟨ha, hb⟩
        · exact h2
        · rcases h2 with rfl | ⟨_, hc⟩
          · exact Or.inr ⟨ha, hb⟩
          · exact Or.inr ⟨ha, hc⟩ }

private abbrev Hedge : Type := Quotient hedgeSetoid

private def basePt : Hedge := Quotient.mk hedgeSetoid (0, 0)

private lemma mk_zero (n : ℕ) : (Quotient.mk hedgeSetoid (n, 0) : Hedge) = basePt :=
  Quotient.sound (Or.inr ⟨rfl, rfl⟩)

private lemma mk_eq_basePt_iff (n : ℕ) (t : I) :
    (Quotient.mk hedgeSetoid (n, t) : Hedge) = basePt ↔ t = 0 := by
  constructor
  · intro h
    rcases Quotient.exact h with he | ⟨ht, _⟩
    · exact congrArg Prod.snd he
    · exact ht
  · rintro rfl; exact mk_zero n

private lemma mk_eq_mk_of_ne_zero {n m : ℕ} {s t : I} (hs : s ≠ 0) :
    (Quotient.mk hedgeSetoid (n, s) : Hedge) = Quotient.mk hedgeSetoid (m, t) ↔ n = m ∧ s = t := by
  constructor
  · intro h
    rcases Quotient.exact h with he | ⟨h0, _⟩
    · exact Prod.mk.inj he
    · exact absurd h0 hs
  · rintro ⟨rfl, rfl⟩; rfl

private def radius : Hedge → ℝ :=
  Quotient.lift (fun p : ℕ × I => (p.2 : ℝ)) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · rw [ha, hb]

private lemma continuous_radius : Continuous radius :=
  continuous_quot_lift _ (continuous_subtype_val.comp continuous_snd)

private def spoke (n : ℕ) : Hedge → ℝ :=
  Quotient.lift (fun p : ℕ × I => if p.1 = n then (p.2 : ℝ) else 0) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · simp [ha, hb]

private lemma continuous_spoke (n : ℕ) : Continuous (spoke n) := by
  refine continuous_quot_lift _ ?_
  rw [continuous_iff_continuousAt]
  intro ⟨m, s⟩
  have hmem : ({m} ×ˢ (Set.univ : Set I)) ∈ 𝓝 (m, s) :=
    prod_mem_nhds (isOpen_discrete _ |>.mem_nhds rfl) univ_mem
  refine ContinuousAt.congr (f := fun p : ℕ × I => if m = n then (p.2 : ℝ) else 0) ?_ ?_
  · by_cases hmn : m = n
    · simp only [hmn, ↓reduceIte]; exact (continuous_subtype_val.comp continuous_snd).continuousAt
    · simp only [hmn, ↓reduceIte]; exact continuous_const.continuousAt
  · filter_upwards [hmem] with ⟨k, t⟩ hk
    have hkm : k = m := hk.1
    subst hkm; rfl

private instance : T2Space Hedge := by
  refine ⟨fun x y hxy => ?_⟩
  refine Quotient.inductionOn₂ x y (fun ⟨n₁, t₁⟩ ⟨n₂, t₂⟩ hne => ?_) hxy
  by_cases ht : t₁ ≠ t₂
  · have hr : radius (Quotient.mk hedgeSetoid (n₁, t₁)) ≠ radius (Quotient.mk hedgeSetoid (n₂, t₂)) :=
      fun h => ht (Subtype.ext h)
    obtain ⟨u, v, hu, hv, h1, h2, huv⟩ := t2_separation hr
    exact ⟨radius ⁻¹' u, radius ⁻¹' v, hu.preimage continuous_radius, hv.preimage continuous_radius,
      h1, h2, huv.preimage radius⟩
  · push Not at ht; subst ht
    have ht0 : t₁ ≠ 0 := fun h => hne (by rw [h, mk_zero, mk_zero])
    have hn : n₁ ≠ n₂ := fun h => hne (by rw [h])
    have hs : spoke n₁ (Quotient.mk hedgeSetoid (n₁, t₁)) ≠ spoke n₁ (Quotient.mk hedgeSetoid (n₂, t₁)) := by
      simp only [spoke, Quotient.lift_mk, ↓reduceIte, if_neg hn.symm]
      exact fun h => ht0 (Subtype.ext h)
    obtain ⟨u, v, hu, hv, h1, h2, huv⟩ := t2_separation hs
    exact ⟨spoke n₁ ⁻¹' u, spoke n₁ ⁻¹' v, hu.preimage (continuous_spoke n₁),
      hv.preimage (continuous_spoke n₁), h1, h2, huv.preimage (spoke n₁)⟩

private def contractH : Hedge × I → Hedge := fun p =>
  Quotient.liftOn p.1 (fun a : ℕ × I => Quotient.mk hedgeSetoid (a.1, a.2 * p.2)) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · simp [ha, hb, mk_zero]

private lemma continuous_contractH : Continuous contractH := by
  refine (Topology.IsQuotientMap.continuous_lift_prod_left isQuotientMap_quotient_mk' ?_)
  exact continuous_quotient_mk'.comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).mul continuous_snd))

private lemma contractH_zero (b : Hedge) : contractH (b, 0) = basePt :=
  Quotient.inductionOn b fun ⟨n, s⟩ => by
    change Quotient.mk hedgeSetoid (n, s * 0) = basePt
    rw [mul_zero]; exact mk_zero n

private lemma contractH_one (b : Hedge) : contractH (b, 1) = b :=
  Quotient.inductionOn b fun ⟨n, s⟩ => by
    change Quotient.mk hedgeSetoid (n, s * 1) = Quotient.mk hedgeSetoid (n, s)
    rw [mul_one]

/-! ### Part 3: Compact subsets of `Hedge` meet only finitely many spokes, and `Hedge × ℚ` is not CG -/

private lemma compact_hedge_finite_spokes {C : Set Hedge} (hC : IsCompact C) :
    Set.Finite {n : ℕ | ∃ t : I, t ≠ 0 ∧ Quotient.mk hedgeSetoid (n, t) ∈ C} := by
  by_contra hinf
  set S : Set ℕ := {n : ℕ | ∃ t : I, t ≠ 0 ∧ Quotient.mk hedgeSetoid (n, t) ∈ C}
  have hpick : ∀ n : S, ∃ t : I, t ≠ 0 ∧ Quotient.mk hedgeSetoid (n.1, t) ∈ C := fun n => n.2
  choose t ht_ne ht_mem using hpick
  let D : Set Hedge := Set.range (fun n : S => Quotient.mk hedgeSetoid (n.1, t n))
  have hD_closed : IsClosed D := by
    rw [← isOpen_compl_iff, isOpen_coinduced]
    rw [isOpen_iff_forall_mem_open]
    intro ⟨m, s⟩ hms
    by_cases hm : m ∈ S
    · have hs_ne : s ≠ t ⟨m, hm⟩ := fun h => hms ⟨⟨m, hm⟩, by rw [h]; rfl⟩
      refine ⟨({m} : Set ℕ) ×ˢ ({t ⟨m, hm⟩}ᶜ : Set I), ?_,
        (isOpen_discrete _).prod isClosed_singleton.isOpen_compl, rfl, hs_ne⟩
      rintro ⟨k, u⟩ ⟨hk, hu⟩ ⟨⟨n, hn⟩, heq⟩
      have hkm : k = m := hk
      rw [hkm] at heq
      rcases (mk_eq_mk_of_ne_zero (ht_ne ⟨n, hn⟩)).mp heq with ⟨hnm, hu'⟩
      have hsub : (⟨n, hn⟩ : S) = ⟨m, hm⟩ := Subtype.ext hnm
      rw [hsub] at hu'
      exact hu hu'.symm
    · refine ⟨({m} : Set ℕ) ×ˢ (Set.univ : Set I), ?_, (isOpen_discrete _).prod isOpen_univ, rfl, trivial⟩
      rintro ⟨k, u⟩ ⟨hk, _⟩ ⟨⟨n, hn⟩, heq⟩
      have hkm : k = m := hk
      rw [hkm] at heq
      have hnm := ((mk_eq_mk_of_ne_zero (ht_ne ⟨n, hn⟩)).mp heq).1
      rw [← hnm] at hm
      exact hm hn
  let U : Option S → Set Hedge
    | none => Dᶜ
    | some n => {b | 0 < spoke n.1 b}
  have hU_open : ∀ i, IsOpen (U i) := by
    rintro (_ | n)
    · exact hD_closed.isOpen_compl
    · exact isOpen_lt continuous_const (continuous_spoke n.1)
  have hU_cov : C ⊆ ⋃ i, U i := by
    intro b _
    by_cases hb : b ∈ D
    · rcases hb with ⟨n, rfl⟩
      refine Set.mem_iUnion.mpr ⟨some n, ?_⟩
      change 0 < (if n.1 = n.1 then (t n : ℝ) else 0)
      rw [if_pos rfl]
      exact lt_of_le_of_ne (t n).2.1 (fun h => ht_ne n (Subtype.ext h.symm))
    · exact Set.mem_iUnion.mpr ⟨none, hb⟩
  obtain ⟨F, hF⟩ := hC.elim_finite_subcover U hU_open hU_cov
  have hsub : ∀ n : S, some n ∈ F := fun n => by
    have hmem : Quotient.mk hedgeSetoid (n.1, t n) ∈ ⋃ i ∈ F, U i := hF (ht_mem n)
    rcases Set.mem_iUnion₂.mp hmem with ⟨i, hiF, hi⟩
    cases i with
    | none => exact absurd ⟨n, rfl⟩ hi
    | some m =>
      have hmn : n.1 = m.1 := by
        by_contra hne
        change 0 < (if n.1 = m.1 then (t n : ℝ) else 0) at hi
        rw [if_neg hne] at hi
        exact lt_irrefl 0 hi
      have : n = m := Subtype.ext hmn
      rwa [this]
  have hfinS : Finite S := Finite.of_injective (fun n : S => (⟨some n, hsub n⟩ : F))
    (fun _ _ h => Option.some.inj (Subtype.ext_iff.mp h))
  exact hinf (Set.finite_coe_iff.mp hfinS)

private noncomputable def invUnit (m : ℕ) : I :=
  ⟨1 / ((m : ℝ) + 1), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

private lemma invUnit_ne_zero (m : ℕ) : invUnit m ≠ 0 := fun h => by
  have h0 : (1 : ℝ) / ((m : ℝ) + 1) = 0 := congrArg Subtype.val h
  exact one_div_ne_zero (by positivity : ((m : ℝ) + 1) ≠ 0) h0

private noncomputable def qnm (n m : ℕ) : ℚ :=
  (⌊((m : ℝ) + 1) * Real.sqrt 2⌋ : ℚ) / (((m + 1) * (n + 1) : ℕ) : ℚ)

private lemma qnm_bounds (n m : ℕ) :
    Real.sqrt 2 / ((n : ℝ) + 1) - 1 / (((m : ℝ) + 1) * ((n : ℝ) + 1)) < (qnm n m : ℝ) ∧
    (qnm n m : ℝ) ≤ Real.sqrt 2 / ((n : ℝ) + 1) ∧ 0 ≤ (qnm n m : ℝ) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmn : (0 : ℝ) < ((m : ℝ) + 1) * ((n : ℝ) + 1) := mul_pos hm hn
  have hcast : (qnm n m : ℝ) = (⌊((m : ℝ) + 1) * Real.sqrt 2⌋ : ℝ) / (((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
    simp only [qnm]; push_cast; rfl
  rw [hcast]
  have hfl1 : ((m : ℝ) + 1) * Real.sqrt 2 - 1 < (⌊((m : ℝ) + 1) * Real.sqrt 2⌋ : ℝ) :=
    Int.sub_one_lt_floor _
  have hfl2 : (⌊((m : ℝ) + 1) * Real.sqrt 2⌋ : ℝ) ≤ ((m : ℝ) + 1) * Real.sqrt 2 :=
    Int.floor_le _
  have hfl0 : (0 : ℝ) ≤ (⌊((m : ℝ) + 1) * Real.sqrt 2⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  refine ⟨?_, ?_, div_nonneg hfl0 hmn.le⟩
  · have : Real.sqrt 2 / ((n : ℝ) + 1) - 1 / (((m : ℝ) + 1) * ((n : ℝ) + 1)) =
        (((m : ℝ) + 1) * Real.sqrt 2 - 1) / (((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
      field_simp
    rw [this]
    exact div_lt_div_of_pos_right hfl1 hmn
  · have : Real.sqrt 2 / ((n : ℝ) + 1) = (((m : ℝ) + 1) * Real.sqrt 2) / (((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hfl2 hmn.le

private lemma tendsto_qnm (n : ℕ) :
    Tendsto (fun m : ℕ => (qnm n m : ℝ)) atTop (𝓝 (Real.sqrt 2 / ((n : ℝ) + 1))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨hlo, hhi, _⟩ := qnm_bounds n m
  rw [Real.dist_eq, abs_lt]
  have hm1 : (1 : ℝ) / ε < (m : ℝ) + 1 := lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ_of_le hm)
  have hinv : 1 / ((m : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    have : 1 < ((m : ℝ) + 1) * ε := by
      have := (div_lt_iff₀ hε).mp hm1; linarith
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfrac : 1 / (((m : ℝ) + 1) * ((n : ℝ) + 1)) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  constructor <;> linarith

private def badSet : Set (Hedge × ℚ) :=
  {p | ∃ n m : ℕ, p = (Quotient.mk hedgeSetoid (n, invUnit m), qnm n m)}

private lemma badSet_inter_compact_finite {K : Set (Hedge × ℚ)} (hK : IsCompact K) :
    (badSet ∩ K).Finite := by
  have hfinN : Set.Finite {n : ℕ | ∃ t : I, t ≠ 0 ∧ Quotient.mk hedgeSetoid (n, t) ∈ Prod.fst '' K} :=
    compact_hedge_finite_spokes (hK.image continuous_fst)
  have hfinM : ∀ n : ℕ, Set.Finite {m : ℕ | (Quotient.mk hedgeSetoid (n, invUnit m), qnm n m) ∈ K} := by
    intro n
    by_contra hinf
    set T : Set ℕ := {m : ℕ | (Quotient.mk hedgeSetoid (n, invUnit m), qnm n m) ∈ K}
    have hTinf : T.Infinite := hinf
    let φ : ℕ → ℕ := Nat.nth (· ∈ T)
    have hφ_mem : ∀ k, φ k ∈ T := fun k => Nat.nth_mem_of_infinite hTinf k
    have hφ_strict : StrictMono φ := Nat.nth_strictMono hTinf
    have hK2_closed : IsClosed (((↑) : ℚ → ℝ) '' (Prod.snd '' K)) :=
      ((hK.image continuous_snd).image Rat.continuous_coe_real).isClosed
    have htend : Tendsto (fun k => (qnm n (φ k) : ℝ)) atTop (𝓝 (Real.sqrt 2 / ((n : ℝ) + 1))) :=
      (tendsto_qnm n).comp hφ_strict.tendsto_atTop
    have hmem_lim : Real.sqrt 2 / ((n : ℝ) + 1) ∈ ((↑) : ℚ → ℝ) '' (Prod.snd '' K) :=
      hK2_closed.mem_of_tendsto htend (Eventually.of_forall fun k =>
        ⟨qnm n (φ k), ⟨_, hφ_mem k, rfl⟩, rfl⟩)
    rcases hmem_lim with ⟨q, _, hq⟩
    have hrat : Real.sqrt 2 = ((q * ((n + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
      push_cast; rw [hq]; field_simp
    exact irrational_sqrt_two ⟨q * ((n + 1 : ℕ) : ℚ), hrat.symm⟩
  have hsub : badSet ∩ K ⊆
      ⋃ n ∈ {n : ℕ | ∃ t : I, t ≠ 0 ∧ Quotient.mk hedgeSetoid (n, t) ∈ Prod.fst '' K},
        (fun m => (Quotient.mk hedgeSetoid (n, invUnit m), qnm n m)) ''
          {m : ℕ | (Quotient.mk hedgeSetoid (n, invUnit m), qnm n m) ∈ K} := by
    rintro p ⟨⟨n, m, rfl⟩, hpK⟩
    exact Set.mem_biUnion ⟨invUnit m, invUnit_ne_zero m, ⟨_, hpK, rfl⟩⟩ ⟨m, hpK, rfl⟩
  exact (hfinN.biUnion fun n _ => (hfinM n).image _).subset hsub

private lemma not_continuous_kelley_mk :
    ¬ Continuous (Kelley.mk : Hedge × ℚ → Kelley (Hedge × ℚ)) := by
  intro hcont
  have hclosed_kelley : IsClosed (Kelley.val ⁻¹' badSet : Set (Kelley (Hedge × ℚ))) := by
    refine CompactlyGeneratedSpace.isClosed' fun S _ _ _ g hg => ?_
    have hcomp : IsCompact (Set.range (Kelley.val ∘ g)) :=
      isCompact_range (kelley_val_continuous.comp hg)
    have hfin : (badSet ∩ Set.range (Kelley.val ∘ g)).Finite := badSet_inter_compact_finite hcomp
    have heq : g ⁻¹' (Kelley.val ⁻¹' badSet) =
        (Kelley.val ∘ g) ⁻¹' (badSet ∩ Set.range (Kelley.val ∘ g)) := by
      ext s; simp
    rw [heq]
    exact hfin.isClosed.preimage (kelley_val_continuous.comp hg)
  have hclosed_prod : IsClosed badSet := by
    have : badSet = Kelley.mk ⁻¹' (Kelley.val ⁻¹' badSet) := rfl
    rw [this]; exact hclosed_kelley.preimage hcont
  have hnot_mem : (basePt, (0 : ℚ)) ∉ badSet := by
    rintro ⟨n, m, heq⟩
    have h1 : basePt = Quotient.mk hedgeSetoid (n, invUnit m) := congrArg Prod.fst heq
    exact invUnit_ne_zero m ((mk_eq_basePt_iff n (invUnit m)).mp h1.symm)
  have hmem_clos : (basePt, (0 : ℚ)) ∈ closure badSet := by
    rw [mem_closure_iff_nhds]
    intro W hW
    rcases mem_nhds_prod_iff.mp hW with ⟨U, hU, V, hV, hUV⟩
    have hV_real : ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℚ, |(q : ℝ)| < ε → q ∈ V := by
      rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
      refine ⟨ε, hε, fun q hq => hball ?_⟩
      rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero]
      exact hq
    obtain ⟨ε, hε, hεV⟩ := hV_real
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt 2 / ε)
    have hqV : ∀ m : ℕ, qnm n m ∈ V := fun m => by
      obtain ⟨_, hhi, hnn⟩ := qnm_bounds n m
      refine hεV (qnm n m) ?_
      rw [abs_of_nonneg hnn]
      have h1 : Real.sqrt 2 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have : Real.sqrt 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
        nlinarith
      exact lt_of_le_of_lt hhi h1
    rcases mem_nhds_iff.mp hU with ⟨U₀, hU₀_sub, hU₀_open, hbaseU₀⟩
    have hpre_open : IsOpen ((Quotient.mk hedgeSetoid) ⁻¹' U₀) := hU₀_open.preimage continuous_quotient_mk'
    have hpre_mem : (n, (0 : I)) ∈ (Quotient.mk hedgeSetoid) ⁻¹' U₀ := by
      change Quotient.mk hedgeSetoid (n, 0) ∈ U₀; rwa [mk_zero]
    have hnhds_n0 : (Quotient.mk hedgeSetoid) ⁻¹' U₀ ∈ 𝓝 (n, (0 : I)) := hpre_open.mem_nhds hpre_mem
    rcases mem_nhds_prod_iff.mp hnhds_n0 with ⟨_, _, W_I, hWI, hsubI⟩
    rcases Metric.mem_nhds_iff.mp hWI with ⟨δ, hδ, hballI⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
    have hinv_mem : invUnit m ∈ W_I := by
      refine hballI ?_
      change |(1 : ℝ) / ((m : ℝ) + 1) - 0| < δ
      rw [sub_zero, abs_of_pos (by positivity)]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have : 1 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
      nlinarith
    have hU_mem : Quotient.mk hedgeSetoid (n, invUnit m) ∈ U := by
      have : (n, invUnit m) ∈ (Quotient.mk hedgeSetoid) ⁻¹' U₀ := hsubI ⟨mem_of_mem_nhds ‹_›, hinv_mem⟩
      exact hU₀_sub this
    exact ⟨(Quotient.mk hedgeSetoid (n, invUnit m), qnm n m), hUV ⟨hU_mem, hqV m⟩, ⟨n, m, rfl⟩⟩
  rw [hclosed_prod.closure_eq] at hmem_clos
  exact hnot_mem hmem_clos

end OMA.P269749

open OMA.P269749 OMA.S_mo_269749 in
open scoped unitInterval in
theorem OMA.solution : type_of% @OMA.S_mo_269749.main := by
  refine ⟨Kelley (Hedge × ℚ), Hedge, inferInstance, inferInstance, fun e => e.val.1,
    inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨inferInstance, inferInstance, continuous_fst.comp kelley_val_continuous, ?_⟩
    intro X _ hX f H hf hH h0
    have : CompactlyGeneratedSpace X := hX
    have : CompactlyGeneratedSpace (X × I) := compactlyGeneratedSpace_prod_I X
    refine ⟨fun p => Kelley.mk (H p, (f p.1).val.2), ?_, ?_, fun _ _ => rfl⟩
    · exact continuous_to_kelley (hH.prodMk ((continuous_snd.comp kelley_val_continuous).comp (hf.comp continuous_fst)))
    · intro x
      cases hfx : f x with
      | mk v =>
        rcases v with ⟨b, q⟩
        have h0x := h0 x
        rw [hfx] at h0x
        simp [hfx, h0x]
  · intro ⟨_, hHLP⟩
    let f : Hedge × ℚ → Kelley (Hedge × ℚ) := fun p => Kelley.mk (basePt, p.2)
    have hf : Continuous f := by
      have hq : Continuous (fun q : ℚ => Kelley.mk (basePt, q)) :=
        continuous_to_kelley (continuous_const.prodMk continuous_id)
      exact hq.comp continuous_snd
    let H : (Hedge × ℚ) × I → Hedge := fun p => contractH (p.1.1, p.2)
    have hH : Continuous H := continuous_contractH.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h0 : ∀ x : Hedge × ℚ, H (x, 0) = (f x).val.1 := fun x => contractH_zero x.1
    obtain ⟨Htilde, hHt_cont, hHt_0, hHt_p⟩ := hHLP (Hedge × ℚ) f H hf hH h0
    have h1_eq : (fun x : Hedge × ℚ => Htilde (x, 1)) = Kelley.mk := by
      funext ⟨b, q⟩
      have hpath : Continuous (fun t : I => (Htilde ((b, q), t)).val.2) :=
        (continuous_snd.comp kelley_val_continuous).comp (hHt_cont.comp (continuous_const.prodMk continuous_id))
      have hconst : (Htilde ((b, q), 1)).val.2 = (Htilde ((b, q), 0)).val.2 :=
        (isPreconnected_univ.image _ hpath.continuousOn).subsingleton
          ⟨1, Set.mem_univ _, rfl⟩ ⟨0, Set.mem_univ _, rfl⟩
      have hfst : (Htilde ((b, q), 1)).val.1 = b := by
        have := hHt_p (b, q) 1
        simpa [H, contractH_one] using this
      have hsnd : (Htilde ((b, q), 1)).val.2 = q := by
        rw [hconst, hHt_0 (b, q)]
      cases h : Htilde ((b, q), 1) with
      | mk v =>
        rcases v with ⟨b', q'⟩
        rw [h] at hfst hsnd
        exact congrArg Kelley.mk (Prod.ext hfst hsnd)
    have hmk_cont : Continuous (Kelley.mk : Hedge × ℚ → Kelley (Hedge × ℚ)) := by
      rw [← h1_eq]
      exact hHt_cont.comp (continuous_id.prodMk continuous_const)
    exact not_continuous_kelley_mk hmk_cont
