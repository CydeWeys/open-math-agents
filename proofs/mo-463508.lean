import OMAStatements.S_mo_463508

section Helpers

variable {R : Type} [CommRing R] [Finite R] [IsPrincipalIdealRing R]

private noncomputable def annIdeal (x : R) : Ideal R :=
  LinearMap.ker (LinearMap.mul R R x)

omit [Finite R] [IsPrincipalIdealRing R] in
private lemma mem_annIdeal_iff (x r : R) : r ∈ annIdeal x ↔ x * r = 0 := Iff.rfl

omit [Finite R] [IsPrincipalIdealRing R] in
private lemma card_span_mul_card_ann (x : R) :
    Nat.card (Ideal.span ({x} : Set R)) * Nat.card (annIdeal x) = Nat.card R := by
  let f : R →ₗ[R] R := LinearMap.mul R R x
  have hrange : LinearMap.range f = Ideal.span ({x} : Set R) := by
    ext y
    simp only [LinearMap.mem_range, f, LinearMap.mul_apply', Ideal.mem_span_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r, rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r, rfl⟩
  have heq : (R ⧸ annIdeal x) ≃ₗ[R] Ideal.span ({x} : Set R) :=
    (LinearMap.quotKerEquivRange f).trans (LinearEquiv.ofEq _ _ hrange)
  have hcard1 : Nat.card (R ⧸ (annIdeal x).toAddSubgroup) = Nat.card (Ideal.span ({x} : Set R)) :=
    Nat.card_congr heq.toEquiv
  have hcard2 := (annIdeal x).toAddSubgroup.index_mul_card
  rw [AddSubgroup.index_eq_card, hcard1] at hcard2
  exact hcard2

private lemma ann_ann_eq_span (a : R) :
    ∃ u : R, annIdeal a = Ideal.span ({u} : Set R) ∧ Ideal.span ({a} : Set R) = annIdeal u := by
  have hprin := IsPrincipalIdealRing.principal (annIdeal a)
  obtain ⟨u, hu⟩ := hprin.principal
  refine ⟨u, hu, ?_⟩
  have hle : Ideal.span ({a} : Set R) ≤ annIdeal u := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_annIdeal_iff]
    have hu_mem : u ∈ annIdeal a := by rw [hu]; exact Ideal.subset_span rfl
    rw [mem_annIdeal_iff] at hu_mem
    rw [mul_comm, hu_mem]
  have hc1 := card_span_mul_card_ann a
  have hc2 := card_span_mul_card_ann u
  rw [hu] at hc1
  have hpos : 0 < Nat.card (Ideal.span ({u} : Set R)) := Nat.card_pos
  have hcard_eq : Nat.card (Ideal.span ({a} : Set R)) = Nat.card (annIdeal u) := by
    nlinarith
  have hsub : (Ideal.span ({a} : Set R) : Set R) = (annIdeal u : Set R) := by
    apply Set.eq_of_subset_of_ncard_le hle
    simp only [Set.ncard_def, ← ENat.card_coe_set_eq, ENat.card_eq_coe_natCard, ENat.toNat_natCast]
    exact hcard_eq.ge
  exact SetLike.coe_injective hsub

private lemma pir_baer : Module.Baer R R := by
  intro I g
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  obtain ⟨u, hu, hau⟩ := ann_ann_eq_span a
  have ha_mem : a ∈ I := by rw [ha]; exact Ideal.subset_span rfl
  set b : R := g ⟨a, ha_mem⟩
  have hb_ann : b ∈ annIdeal u := by
    rw [mem_annIdeal_iff]
    have hu_mem : u ∈ annIdeal a := by rw [hu]; exact Ideal.subset_span rfl
    rw [mem_annIdeal_iff] at hu_mem
    have hzero : u • (⟨a, ha_mem⟩ : I) = 0 := by
      ext
      change u * a = 0
      rw [mul_comm, hu_mem]
    calc u * b = u • g ⟨a, ha_mem⟩ := rfl
      _ = g (u • ⟨a, ha_mem⟩) := (g.map_smul u _).symm
      _ = g 0 := by rw [hzero]
      _ = 0 := g.map_zero
  rw [← hau, Ideal.mem_span_singleton] at hb_ann
  rcases hb_ann with ⟨c, hca⟩
  refine ⟨LinearMap.mul R R c, fun x hx => ?_⟩
  have hx' : x ∈ Ideal.span ({a} : Set R) := by simpa [ha] using hx
  rw [Ideal.mem_span_singleton] at hx'
  rcases hx' with ⟨r, rfl⟩
  have hsub_eq : (⟨a * r, hx⟩ : I) = r • ⟨a, ha_mem⟩ := by
    ext
    change a * r = r * a
    rw [mul_comm]
  rw [LinearMap.mul_apply', hsub_eq, g.map_smul]
  change c * (a * r) = r * b
  rw [← mul_assoc, mul_comm c a, ← hca]
  ring

private lemma simple_quot_ideal_dual_equiv (m : Ideal R) (hm : m.IsMaximal) :
    Nonempty (((R ⧸ m) →ₗ[R] R) ≃ₗ[R] (R ⧸ m)) := by
  obtain ⟨x, hx⟩ := (IsPrincipalIdealRing.principal m).principal
  have hann_ne : annIdeal x ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective (LinearMap.mul R R x) := by
      rw [← LinearMap.ker_eq_bot]
      exact hbot
    have hsurj : Function.Surjective (LinearMap.mul R R x) :=
      (Finite.injective_iff_surjective).mp hinj
    obtain ⟨r, hr⟩ := hsurj 1
    rw [LinearMap.mul_apply'] at hr
    have h1 : (1 : R) ∈ m := by
      rw [hx, Ideal.mem_span_singleton]
      exact ⟨r, hr.symm⟩
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1)
  obtain ⟨z, hz⟩ := (IsPrincipalIdealRing.principal (annIdeal x)).principal
  have hz_ne : z ≠ 0 := by
    rintro rfl
    apply hann_ne
    rw [hz, Ideal.span_singleton_eq_bot]
  have hz_mem : z ∈ annIdeal x := by rw [hz]; exact Ideal.subset_span rfl
  rw [mem_annIdeal_iff] at hz_mem
  have hker_z : annIdeal z = m := by
    have hle : m ≤ annIdeal z := by
      rw [hx, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_annIdeal_iff,
        mul_comm, hz_mem]
    have hne : annIdeal z ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ annIdeal z := htop ▸ Submodule.mem_top
      rw [mem_annIdeal_iff, mul_one] at h1
      exact hz_ne h1
    exact (hm.eq_of_le hne hle).symm
  let ψ : R →ₗ[R] R := LinearMap.mul R R z
  have hrange_z : LinearMap.range ψ = annIdeal x := by
    rw [hz]
    ext y
    simp only [LinearMap.mem_range, ψ, LinearMap.mul_apply', Ideal.mem_span_singleton]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨r, rfl⟩
    · rintro ⟨r, rfl⟩; exact ⟨r, rfl⟩
  have e1 : (R ⧸ m) ≃ₗ[R] annIdeal x :=
    (Submodule.quotEquivOfEq m (annIdeal z) hker_z.symm).trans
      ((LinearMap.quotKerEquivRange ψ).trans (LinearEquiv.ofEq _ _ hrange_z))
  let toAnn : ((R ⧸ m) →ₗ[R] R) →ₗ[R] annIdeal x :=
    { toFun := fun f => ⟨f (Ideal.Quotient.mk m 1), by
        rw [mem_annIdeal_iff]
        have hx_mem : x ∈ m := by rw [hx]; exact Ideal.subset_span rfl
        have hzero : x • (Ideal.Quotient.mk m 1 : R ⧸ m) = 0 := by
          change Ideal.Quotient.mk m (x * 1) = 0
          rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
          exact hx_mem
        calc x * f (Ideal.Quotient.mk m 1) = x • f (Ideal.Quotient.mk m 1) := rfl
          _ = f (x • Ideal.Quotient.mk m 1) := (f.map_smul x _).symm
          _ = f 0 := by rw [hzero]
          _ = 0 := f.map_zero⟩
      map_add' := fun f g => by ext; rfl
      map_smul' := fun r f => by ext; rfl }
  let ofAnn : annIdeal x →ₗ[R] ((R ⧸ m) →ₗ[R] R) :=
    { toFun := fun y =>
        Submodule.liftQ m (LinearMap.mul R R y.1) (by
          rw [hx, Ideal.span_le, Set.singleton_subset_iff]
          change LinearMap.mul R R y.1 x = 0
          rw [LinearMap.mul_apply', mul_comm]
          exact y.2)
      map_add' := fun y₁ y₂ => by
        apply LinearMap.ext
        intro q
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        change (y₁.1 + y₂.1) * r = y₁.1 * r + y₂.1 * r
        ring
      map_smul' := fun r y => by
        apply LinearMap.ext
        intro q
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
        change (r * y.1) * s = r * (y.1 * s)
        ring }
  have e2 : ((R ⧸ m) →ₗ[R] R) ≃ₗ[R] annIdeal x :=
    LinearEquiv.ofLinearMap toAnn ofAnn
      (by
        ext y
        change (y : R) * 1 = y
        exact mul_one _)
      (by
        apply LinearMap.ext
        intro f
        apply LinearMap.ext
        intro q
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        change f (Ideal.Quotient.mk m 1) * r = f (Ideal.Quotient.mk m r)
        have hr : (Ideal.Quotient.mk m r : R ⧸ m) = r • Ideal.Quotient.mk m 1 := by
          change Ideal.Quotient.mk m r = Ideal.Quotient.mk m (r * 1)
          rw [mul_one]
        rw [hr, f.map_smul, smul_eq_mul, mul_comm])
  exact ⟨e2.trans e1.symm⟩

private lemma simple_dual_length_one (S : Type*) [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] : Module.length R (S →ₗ[R] R) = 1 := by
  obtain ⟨m, hm_max, ⟨eS⟩⟩ := (isSimpleModule_iff_quot_maximal (R := R) (M := S)).mp ‹_›
  obtain ⟨eDual⟩ := simple_quot_ideal_dual_equiv m hm_max
  have eHom : (S →ₗ[R] R) ≃ₗ[R] ((R ⧸ m) →ₗ[R] R) := LinearEquiv.congrLeft R R eS
  rw [eHom.length_eq, eDual.length_eq, eS.symm.length_eq, Module.length_eq_one R S]

private lemma length_dual_eq_of_isFiniteLength :
    ∀ (M : Type*) [AddCommGroup M] [Module R M],
      IsFiniteLength R M → Module.length R (M →ₗ[R] R) = Module.length R M := by
  intro M _ _ hfl
  induction hfl with
  | of_subsingleton =>
    simp [Module.length_eq_zero]
  | @of_simple_quotient M _ _ N hsimple _ ih =>
    have hlenM : Module.length R M = Module.length R N + Module.length R (M ⧸ N) :=
      Module.length_eq_add_of_exact N.subtype N.mkQ Subtype.val_injective
        (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N)
    let gStar : ((M ⧸ N) →ₗ[R] R) →ₗ[R] (M →ₗ[R] R) := LinearMap.lcomp R R N.mkQ
    let fStar : (M →ₗ[R] R) →ₗ[R] (N →ₗ[R] R) := LinearMap.lcomp R R N.subtype
    have hgStar_inj : Function.Injective gStar := by
      intro φ₁ φ₂ h
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N q
      exact LinearMap.congr_fun h x
    have hfStar_surj : Function.Surjective fStar := by
      intro g
      exact pir_baer.extension_property N.subtype Subtype.val_injective g
    have hexact : Function.Exact gStar fStar := by
      rw [LinearMap.exact_iff]
      ext φ
      simp only [LinearMap.mem_ker, LinearMap.mem_range, fStar, gStar]
      constructor
      · intro h
        have hker : N ≤ LinearMap.ker φ := by
          intro x hx
          exact LinearMap.congr_fun h ⟨x, hx⟩
        refine ⟨N.liftQ φ hker, ?_⟩
        ext x
        rfl
      · rintro ⟨ψ, rfl⟩
        ext ⟨x, hx⟩
        simp [(Submodule.Quotient.mk_eq_zero N).mpr hx]
    have hlenDual : Module.length R (M →ₗ[R] R) =
        Module.length R ((M ⧸ N) →ₗ[R] R) + Module.length R (N →ₗ[R] R) :=
      Module.length_eq_add_of_exact gStar fStar hgStar_inj hfStar_surj hexact
    rw [hlenDual, hlenM, ih, simple_dual_length_one (M ⧸ N), Module.length_eq_one R (M ⧸ N),
      add_comm]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_463508.main := by
  intro R _ _ _ M _ _ _
  have : Finite M := Module.finite_of_finite R
  have : IsNoetherian R M := inferInstance
  have : IsArtinian R M := inferInstance
  exact length_dual_eq_of_isFiniteLength M
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨‹_›, ‹_›⟩)
