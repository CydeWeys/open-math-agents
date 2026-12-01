import OMAStatements.S_mo_180418

open OMA.S_mo_180418

private lemma comap_map_of_le {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    {P : Subgroup G} (hker : f.ker ≤ P) : (P.map f).comap f = P := by
  ext x
  simp only [Subgroup.mem_comap, Subgroup.mem_map]
  constructor
  · rintro ⟨p, hp, hfp⟩
    have hmem : x * p⁻¹ ∈ f.ker := by
      simp only [MonoidHom.mem_ker, map_mul, map_inv, hfp, mul_inv_cancel]
    have hx : x * p⁻¹ ∈ P := hker hmem
    simpa using P.mul_mem hx hp
  · intro hx
    exact ⟨x, hx, rfl⟩

private lemma map_comap_of_surjective {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hsurj : Function.Surjective f) (K : Subgroup Q) : (K.comap f).map f = K := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_comap]
  exact ⟨fun ⟨x, hx, hfx⟩ => hfx ▸ hx, fun hy => by obtain ⟨x, rfl⟩ := hsurj y; exact ⟨x, hy, rfl⟩⟩

private lemma isCoatom_map_of_surjective {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hsurj : Function.Surjective f) {H : Subgroup G} (hH : IsCoatom H) (hker : f.ker ≤ H) :
    IsCoatom (H.map f) := by
  refine ⟨?_, ?_⟩
  · intro htop
    apply hH.1
    have hc := congrArg (Subgroup.comap f) htop
    rw [comap_map_of_le f hker, Subgroup.comap_top] at hc
    exact hc
  · intro K hK
    have hlt : H < K.comap f := by
      refine lt_of_le_of_ne ?_ ?_
      · rw [← comap_map_of_le f hker]
        exact Subgroup.comap_mono hK.le
      · intro heq
        apply hK.ne
        have hm := congrArg (Subgroup.map f) heq
        rw [map_comap_of_surjective f hsurj] at hm
        exact hm
    have htop := hH.2 (K.comap f) hlt
    have hm := congrArg (Subgroup.map f) htop
    rw [map_comap_of_surjective f hsurj, Subgroup.map_top_of_surjective f hsurj] at hm
    exact hm

private lemma isCoatom_of_map {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hsurj : Function.Surjective f) {H : Subgroup G} (hHf : IsCoatom (H.map f))
    (hker : f.ker ≤ H) : IsCoatom H := by
  refine ⟨?_, ?_⟩
  · intro htop
    apply hHf.1
    rw [htop, Subgroup.map_top_of_surjective f hsurj]
  · intro K hK
    have hlt : H.map f < K.map f := by
      refine lt_of_le_of_ne (Subgroup.map_mono hK.le) ?_
      intro heq
      apply hK.ne
      have hc := congrArg (Subgroup.comap f) heq
      rw [comap_map_of_le f hker, comap_map_of_le f (hker.trans hK.le)] at hc
      exact hc
    have htop := hHf.2 (K.map f) hlt
    have hc := congrArg (Subgroup.comap f) htop
    rw [comap_map_of_le f (hker.trans hK.le), Subgroup.comap_top] at hc
    exact hc

theorem OMA.solution : type_of% @OMA.S_mo_180418.main := by
  intro G _ _ H hH G₁ G₂ _ _ _ _ H₁ H₂ ⟨φ, hφ⟩
  have h1 : IsCoatom (H.map (QuotientGroup.mk' H.normalCore)) :=
    isCoatom_map_of_surjective (QuotientGroup.mk' H.normalCore) QuotientGroup.mk_surjective hH
      (by rw [QuotientGroup.ker_mk']; exact H.normalCore_le)
  have h2 : IsCoatom ((H₁.prod H₂).map (QuotientGroup.mk' (H₁.prod H₂).normalCore)) := by
    rw [← hφ]
    exact isCoatom_map_of_surjective φ.toMonoidHom φ.surjective h1 (fun x hx => by
      rw [MonoidHom.mem_ker] at hx
      change φ x = 1 at hx
      rw [φ.map_eq_one_iff.mp hx]
      exact Subgroup.one_mem _)
  have h3 : IsCoatom (H₁.prod H₂) :=
    isCoatom_of_map (QuotientGroup.mk' (H₁.prod H₂).normalCore) QuotientGroup.mk_surjective h2
      (by rw [QuotientGroup.ker_mk']; exact (H₁.prod H₂).normalCore_le)
  have hle : H₁.prod H₂ ≤ H₁.prod ⊤ := fun ⟨x, y⟩ ⟨hx, _⟩ => ⟨hx, trivial⟩
  rcases eq_or_lt_of_le hle with heq | hlt
  · right
    ext y
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hy : (1, y) ∈ H₁.prod (⊤ : Subgroup G₂) := ⟨H₁.one_mem, trivial⟩
    rw [← heq] at hy
    exact hy.2
  · left
    have htop := h3.2 (H₁.prod ⊤) hlt
    ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hx : (x, (1 : G₂)) ∈ (⊤ : Subgroup (G₁ × G₂)) := trivial
    rw [← htop] at hx
    exact hx.1
