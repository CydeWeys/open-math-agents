import OMAStatements.S_mo_482071

open Module

theorem OMA.solution : type_of% @OMA.S_mo_482071.main := by
  intro F V _ _ _ _ _ n q hn hq hn2
  have hq2 : 2 ≤ q := by rw [← hq]; exact Fintype.one_lt_card
  let b : Basis (Fin n) F V := Module.finBasisOfFinrankEq F V hn
  let _ : Fintype V := Module.fintypeOfFintype b
  let e : V ≃ₗ[F] (Fin n → F) := b.equivFun
  constructor
  · -- Upper bound: n + q - 1 ∈ S
    let ι := F ⊕ Fin (n - 1)
    have hcard : Fintype.card ι = n + q - 1 := by
      simp only [ι, Fintype.card_sum, Fintype.card_fin, hq]
      omega
    let eqv : Fin (n + q - 1) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let φ : ι → (V →ₗ[F] F) := fun x => match x with
      | Sum.inl c =>
        { toFun := fun v => e v i₀ - c * e v i₁
          map_add' := fun u v => by simp; ring
          map_smul' := fun r v => by simp; ring }
      | Sum.inr k =>
        { toFun := fun v => e v ⟨k.1 + 1, by omega⟩
          map_add' := fun u v => by simp
          map_smul' := fun r v => by simp }
    let W₀ : ι → Submodule F V := fun x => LinearMap.ker (φ x)
    refine ⟨fun i => W₀ (eqv i), ?_, ?_, ?_⟩
    · intro i
      have hsurj : Function.Surjective (φ (eqv i)) := by
        intro y
        cases hx : eqv i with
        | inl c =>
          refine ⟨y • b i₀, ?_⟩
          have h0 : e (b i₀) i₀ = 1 := b.equivFun_self i₀ i₀ |>.trans (if_pos rfl)
          have h1 : e (b i₀) i₁ = 0 := b.equivFun_self i₀ i₁ |>.trans (if_neg (by simp [Fin.ext_iff, i₀, i₁]))
          simp [φ, h0, h1]
        | inr k =>
          let ik : Fin n := ⟨k.1 + 1, by omega⟩
          refine ⟨y • b ik, ?_⟩
          have hk : e (b ik) ik = 1 := b.equivFun_self ik ik |>.trans (if_pos rfl)
          simp [φ, ik, hk]
      have hrange : LinearMap.range (φ (eqv i)) = ⊤ := LinearMap.range_eq_top.mpr hsurj
      have hrk := (φ (eqv i)).finrank_range_add_finrank_ker
      rw [hrange, finrank_top, Module.finrank_self, hn] at hrk
      change 1 + finrank F (W₀ (eqv i)) = n at hrk
      dsimp only
      omega
    · rw [Set.eq_univ_iff_forall]
      intro v
      rw [Set.mem_iUnion]
      by_cases hv1 : e v i₁ = 0
      · refine ⟨eqv.symm (Sum.inr ⟨0, by omega⟩), ?_⟩
        simp [W₀, φ, hv1, i₁]
      · refine ⟨eqv.symm (Sum.inl (e v i₀ / e v i₁)), ?_⟩
        simp [W₀, φ, div_mul_cancel₀ _ hv1]
    · rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_iInf] at hv
      have hv_inr : ∀ k : Fin (n - 1), e v ⟨k.1 + 1, by omega⟩ = 0 := by
        intro k
        have := hv (eqv.symm (Sum.inr k))
        simpa [W₀, φ] using this
      have hv1 : e v i₁ = 0 := hv_inr ⟨0, by omega⟩
      have hv0 : e v i₀ = 0 := by
        have := hv (eqv.symm (Sum.inl 0))
        simpa [W₀, φ] using this
      have hev : e v = 0 := by
        ext ⟨j, hj⟩
        by_cases hj0 : j = 0
        · have : (⟨j, hj⟩ : Fin n) = i₀ := Fin.ext hj0
          rw [this, hv0]; rfl
        · have : (⟨j, hj⟩ : Fin n) = ⟨(j - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [this]
          exact hv_inr ⟨j - 1, by omega⟩
      exact e.injective (by simpa using hev)
  · -- Lower bound: m ∈ S → n + q - 1 ≤ m
    classical
    rintro m ⟨W, hW_dim, hW_union, hW_inter⟩
    have hℓ_ex : ∀ i : Fin m, ∃ ℓ : V →ₗ[F] F, ℓ ≠ 0 ∧ LinearMap.ker ℓ = W i := by
      intro i
      have hqdim : finrank F (V ⧸ W i) = 1 := by
        have h := Submodule.finrank_quotient_add_finrank (W i)
        rw [hn, hW_dim i] at h
        omega
      let eq_q : (V ⧸ W i) ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (by rw [hqdim, Module.finrank_self])
      refine ⟨eq_q.toLinearMap.comp (W i).mkQ, ?_, ?_⟩
      · intro h0
        have := LinearMap.congr_fun h0 (eq_q.symm 1).out
        simp [eq_q] at this
      · ext v
        simp [eq_q]
    choose ℓ hℓ_ne hℓ_ker using hℓ_ex
    let L : Submodule F (Module.Dual F V) := Submodule.span F (Set.range ℓ)
    have hL_coann : L.dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      have hvW : v ∈ ⨅ i, W i := by
        rw [Submodule.mem_iInf]
        intro i
        rw [← hℓ_ker i, LinearMap.mem_ker]
        exact (Submodule.mem_dualCoannihilator v).mp hv (ℓ i) (Submodule.subset_span ⟨i, rfl⟩)
      rwa [hW_inter] at hvW
    have hL_top : L = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hsum := Subspace.finrank_add_finrank_dualCoannihilator_eq L
      rw [hL_coann, finrank_bot, add_zero] at hsum
      rw [hsum, Subspace.dual_finrank_eq]
    obtain ⟨b_set, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent F (Set.range ℓ)
    have hb_fin : b_set.Finite := (Set.finite_range ℓ).subset hb_sub
    let _ : Fintype b_set := hb_fin.fintype
    have hb_top : Submodule.span F b_set = ⊤ := by
      rw [hb_span]; exact hL_top
    let dual_basis : Basis b_set F (Module.Dual F V) :=
      Basis.mk hb_li (by rw [Subtype.range_coe, hb_top])
    have hb_card : Fintype.card b_set = n := by
      have := Module.finrank_eq_card_basis dual_basis
      rw [Subspace.dual_finrank_eq, hn] at this
      exact this.symm
    choose idx hidx using hb_sub
    have hidx_inj : Function.Injective (fun x : b_set => idx x.2) := by
      intro x y hxy
      apply Subtype.ext
      have := congr_arg ℓ hxy
      rwa [hidx x.2, hidx y.2] at this
    let s : Finset (Fin m) := Finset.univ.image (fun x : b_set => idx x.2)
    have hs_card : s.card = n := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hb_card]
    have hs_le_m : n ≤ m := by
      rw [← hs_card]
      exact (Finset.card_le_univ s).trans_eq (Fintype.card_fin m)
    let Φ : V →ₗ[F] (s → F) :=
      { toFun := fun v i => ℓ i.1 v
        map_add' := fun u v => by ext i; simp
        map_smul' := fun c v => by ext i; simp }
    have hΦ_inj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      rw [Submodule.mem_bot, ← Module.forall_dual_apply_eq_zero_iff F v]
      intro φ
      have hv' : ∀ i : s, ℓ i.1 v = 0 := funext_iff.mp hv
      have hmem : φ ∈ Submodule.span F b_set := hb_top ▸ Submodule.mem_top
      induction hmem using Submodule.span_induction with
      | mem x hx =>
        have hxi : idx hx ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ (⟨x, hx⟩ : b_set))
        have hv0 := hv' ⟨idx hx, hxi⟩
        simpa [hidx hx] using hv0
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul c x _ hx => simp [hx]
    let e_range : V ≃ₗ[F] LinearMap.range Φ := LinearEquiv.ofInjective Φ hΦ_inj
    have hΦ_range : LinearMap.range Φ = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [← e_range.finrank_eq, hn, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hs_card])
    let Φ_eq : V ≃ₗ[F] (s → F) :=
      LinearEquiv.ofBijective Φ ⟨hΦ_inj, LinearMap.range_eq_top.mp hΦ_range⟩
    let T : Finset V := Finset.univ.filter (fun v => ∀ i ∈ s, ℓ i v ≠ 0)
    have hT_card : T.card = (q - 1) ^ n := by
      let NZ := {c : F // c ≠ 0}
      have hNZ : Fintype.card NZ = q - 1 := by
        have h0 : Fintype.card {c : F // c = 0} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, h0, hq]
      have hbij : T.card = Fintype.card (s → NZ) := by
        refine Finset.card_bij
          (fun v hv => (fun i => ⟨ℓ i.1 v, (Finset.mem_filter.mp hv).2 i.1 i.2⟩ : s → NZ))
          (fun v _ => Finset.mem_univ _)
          (fun v₁ _ v₂ _ h => Φ_eq.injective (by ext i; exact congr_arg Subtype.val (congr_fun h i)))
          (fun y _ => ?_)
        refine ⟨Φ_eq.symm (fun i => (y i).1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
        · have := Φ_eq.apply_symm_apply (fun j : s => (y j).1)
          have h1 := congr_fun this ⟨i, hi⟩
          change ℓ i (Φ_eq.symm (fun j : s => (y j).1)) = (y ⟨i, hi⟩).1 at h1
          rw [h1]
          exact (y ⟨i, hi⟩).2
        · ext i
          have := Φ_eq.apply_symm_apply (fun j : s => (y j).1)
          exact congr_fun this i
      rw [hbij, Fintype.card_fun, hNZ, Fintype.card_coe, hs_card]
    have hT_cover : T ⊆ (Finset.univ \ s).biUnion (fun j => T.filter (fun v => v ∈ W j)) := by
      intro v hv
      have hv_all : v ∈ ⋃ j, (W j : Set V) := hW_union ▸ Set.mem_univ v
      rw [Set.mem_iUnion] at hv_all
      obtain ⟨j, hj⟩ := hv_all
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjs => ?_⟩,
        Finset.mem_filter.mpr ⟨hv, hj⟩⟩
      have h0 : ℓ j v = 0 := (LinearMap.mem_ker.mp ((hℓ_ker j).symm ▸ hj))
      exact (Finset.mem_filter.mp hv).2 j hjs h0
    have hTj_bound : ∀ j ∈ Finset.univ \ s, (T.filter (fun v => v ∈ W j)).card ≤ (q - 1) ^ (n - 1) := by
      intro j _
      let ψ : (s → F) →ₗ[F] F := (ℓ j).comp Φ_eq.symm.toLinearMap
      have hψ_ne : ψ ≠ 0 := by
        intro h0
        apply hℓ_ne j
        ext v
        have := LinearMap.congr_fun h0 (Φ_eq v)
        simpa [ψ] using this
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : s, ψ (Pi.single i₀ 1) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hψ_ne
        apply LinearMap.ext
        intro y
        have hy : y = ∑ i : s, y i • Pi.single i (1 : F) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hy, map_sum]
        simp [map_smul, hall]
      let c : s → F := fun i => ψ (Pi.single i 1)
      have hℓj_eq : ∀ v : V, ℓ j v = ∑ i : s, ℓ i.1 v * c i := by
        intro v
        have hv_eq : Φ_eq v = ∑ i : s, ℓ i.1 v • Pi.single i (1 : F) := by
          ext k
          change Φ v k = (∑ i : s, ℓ i.1 v • Pi.single i (1 : F)) k
          simp [Φ, Finset.sum_apply, Pi.single_apply]
        calc ℓ j v = ψ (Φ_eq v) := by simp [ψ]
          _ = ∑ i : s, ℓ i.1 v * c i := by rw [hv_eq, map_sum]; simp [c, smul_eq_mul]
      let Rest := {i : s // i ≠ i₀}
      let NZ := {x : F // x ≠ 0}
      have hNZ : Fintype.card NZ = q - 1 := by
        have h0 : Fintype.card {x : F // x = 0} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, h0, hq]
      have hRest : Fintype.card Rest = n - 1 := by
        have h0 : Fintype.card {i : s // i = i₀} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, h0, Fintype.card_coe, hs_card]
      have hcard_le : (T.filter (fun v => v ∈ W j)).card ≤ Fintype.card (Rest → NZ) := by
        refine Finset.card_le_card_of_injOn
          (fun v i => if h : ℓ i.1.1 v ≠ 0 then ⟨ℓ i.1.1 v, h⟩ else ⟨1, one_ne_zero⟩)
          (fun v _ => Finset.mem_univ _) ?_
        · intro v₁ hv₁ v₂ hv₂ heq
          have hv₁W : ℓ j v₁ = 0 :=
            (LinearMap.mem_ker.mp ((hℓ_ker j).symm ▸ (Finset.mem_filter.mp hv₁).2))
          have hv₂W : ℓ j v₂ = 0 :=
            (LinearMap.mem_ker.mp ((hℓ_ker j).symm ▸ (Finset.mem_filter.mp hv₂).2))
          have hv₁T := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
          have hv₂T := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
          have hrest_eq : ∀ i : s, i ≠ i₀ → ℓ i.1 v₁ = ℓ i.1 v₂ := by
            intro i hi
            have h1 := congr_arg Subtype.val (congr_fun heq ⟨i, hi⟩)
            simpa [hv₁T i.1 i.2, hv₂T i.1 i.2] using h1
          have hsum_diff : ∑ i : s, (ℓ i.1 v₁ - ℓ i.1 v₂) * c i = 0 := by
            simp only [sub_mul, Finset.sum_sub_distrib, ← hℓj_eq, hv₁W, hv₂W, sub_self]
          rw [Finset.sum_eq_single i₀
            (fun i _ hi => by rw [hrest_eq i hi, sub_self, zero_mul])
            (fun h => absurd (Finset.mem_univ i₀) h)] at hsum_diff
          have hi₀_eq : ℓ i₀.1 v₁ = ℓ i₀.1 v₂ := by
            have hsub0 : ℓ i₀.1 v₁ - ℓ i₀.1 v₂ = 0 :=
              (mul_eq_zero.mp hsum_diff).resolve_right hi₀
            exact sub_eq_zero.mp hsub0
          apply Φ_eq.injective
          ext i
          by_cases hi : i = i₀
          · subst hi; exact hi₀_eq
          · exact hrest_eq i hi
      calc (T.filter (fun v => v ∈ W j)).card
          ≤ Fintype.card (Rest → NZ) := hcard_le
        _ = (q - 1) ^ (n - 1) := by rw [Fintype.card_fun, hNZ, hRest]
    have hpow_le : (q - 1) ^ n ≤ (m - n) * (q - 1) ^ (n - 1) := by
      calc (q - 1) ^ n = T.card := hT_card.symm
        _ ≤ ((Finset.univ \ s).biUnion (fun j => T.filter (fun v => v ∈ W j))).card :=
            Finset.card_le_card hT_cover
        _ ≤ ∑ j ∈ Finset.univ \ s, (T.filter (fun v => v ∈ W j)).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Finset.univ \ s, (q - 1) ^ (n - 1) := Finset.sum_le_sum hTj_bound
        _ = (Finset.univ \ s).card * (q - 1) ^ (n - 1) := Finset.sum_const _
        _ = (m - n) * (q - 1) ^ (n - 1) := by
            congr 1
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hs_card]
    have hpow_eq : (q - 1) ^ n = (q - 1) * (q - 1) ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hpow_eq] at hpow_le
    have hq_pos : 0 < (q - 1) ^ (n - 1) := pow_pos (by omega) _
    have hqm : q - 1 ≤ m - n := Nat.le_of_mul_le_mul_right hpow_le hq_pos
    omega
