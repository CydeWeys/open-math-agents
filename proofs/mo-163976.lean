import OMAStatements.S_mo_163976
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Maximal Cohen-Macaulay modules of type one (non-Cohen-Macaulay ring)

We take `S = ℚ⟦X⟧` (a 1-dimensional DVR with residue field `K = ResidueField S`) and
`R = TrivSqZeroExt S K` (the Nagata idealization `S ⋉ K`). Then:
- `R` is a commutative Noetherian local ring of Krull dimension 1 (since `kerIdeal S K` is
  square-zero and `R / kerIdeal ≃+* S`).
- `R` is not Cohen-Macaulay: `inr 1` is killed by `maximalIdeal R`, giving a nonzero morphism
  `ResidueField R →ₗ[R] R` in `Ext⁰`, so `¬ HasDepth R 1`.
- `M = S` (with `R`-action via `fstHom : R →+* S`) is finitely generated, has depth 1
  (multiplication by `X` is injective on `S`), and `Ext¹(ResidueField R, S) ≃ₗ[R] ResidueField R`
  by the contravariant long exact sequence applied to `0 → m_R → R → k_R → 0`.
-/

namespace OMA.P_mo_163976

open CategoryTheory CategoryTheory.Abelian IsLocalRing PowerSeries TrivSqZeroExt

noncomputable section

abbrev S : Type := PowerSeries ℚ
abbrev K : Type := ResidueField S

local instance : SMul Sᵐᵒᵖ K where
  smul s k := s.unop • k

local instance : Module Sᵐᵒᵖ K where
  one_smul a := one_smul S a
  mul_smul s t k := by
    change (t.unop * s.unop) • k = s.unop • t.unop • k
    rw [mul_comm, mul_smul]
  smul_zero s := smul_zero s.unop
  smul_add s a b := smul_add s.unop a b
  add_smul s t k := add_smul s.unop t.unop k
  zero_smul k := zero_smul S k

local instance : IsCentralScalar S K :=
  ⟨fun _ _ => rfl⟩

abbrev R : Type := TrivSqZeroExt S K

instance : IsLocalRing R := by
  refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add ?_
  intro a b hab
  simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst] at hab ⊢
  exact IsLocalRing.isUnit_or_isUnit_of_isUnit_add hab

lemma fstHom_surj : Function.Surjective (fstHom S S K) :=
  fun s => ⟨inl s, rfl⟩

instance : IsNoetherianRing R := by
  have : Module.Finite S R := by
    rw [Module.finite_def]
    classical
    let T : Finset R := {inl (1 : S), inr (1 : K)}
    refine ⟨T, eq_top_iff.mpr fun x _ => ?_⟩
    obtain ⟨s, k⟩ := x
    obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective k
    have h1 : ((s, residue S t) : R) = s • (inl (1 : S) : R) + t • (inr (1 : K) : R) := by
      apply TrivSqZeroExt.ext
      · simp [fst_smul]
      · change residue S t = (s • (inl (1 : S) : R)).snd + (t • (inr (1 : K) : R)).snd
        rw [snd_smul, snd_smul, snd_inl, snd_inr, smul_zero, zero_add, Algebra.smul_def, mul_one,
          ResidueField.algebraMap_eq]
    rw [h1]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ s (Submodule.subset_span (by simp [T])))
      (Submodule.smul_mem _ t (Submodule.subset_span (by simp [T])))
  exact IsNoetherianRing.of_finite S R

lemma ringKrullDim_R : ringKrullDim R = 1 := by
  have hS1 : ringKrullDim S = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one S
  have hker : ∀ P : PrimeSpectrum R, RingHom.ker (fstHom S S K) ≤ P.asIdeal := by
    intro P z hz
    change z ∈ kerIdeal S K at hz
    have hz2 : z ^ 2 ∈ kerIdeal S K ^ 2 := Ideal.pow_mem_pow hz 2
    rw [kerIdeal_sq] at hz2
    simp only [Ideal.mem_bot] at hz2
    exact P.isPrime.mem_of_pow_mem 2 (hz2 ▸ P.asIdeal.zero_mem)
  apply le_antisymm
  · rw [← hS1]
    refine Order.krullDim_le_of_strictMono
      (fun P => ⟨Ideal.map (fstHom S S K) P.asIdeal,
        Ideal.map_isPrime_of_surjective fstHom_surj (hker P)⟩) ?_
    intro P Q hPQ
    refine lt_of_le_of_ne (Ideal.map_mono hPQ.le) fun heq => hPQ.ne ?_
    ext1
    have := congrArg (Ideal.comap (fstHom S S K)) (congrArg PrimeSpectrum.asIdeal heq)
    simpa [Ideal.comap_map_of_surjective' _ fstHom_surj, hker P, hker Q] using this
  · rw [← hS1]
    exact ringKrullDim_le_of_surjective (fstHom S S K) fstHom_surj

lemma not_hasDepth_R : ¬ OMA.S_mo_163976.HasDepth (ModuleCat.of R R) 1 := by
  rintro ⟨hsub, _⟩
  have := hsub 0 Nat.zero_lt_one
  let g : R →ₗ[R] R := LinearMap.toSpanSingleton R R (inr (1 : K))
  have hg : IsLocalRing.maximalIdeal R ≤ LinearMap.ker g := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    have hx1 : x.fst ∈ IsLocalRing.maximalIdeal S := by
      simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst]
        using hx
    change x * inr (1 : K) = 0
    apply TrivSqZeroExt.ext
    · simp
    · simp only [snd_mul, snd_inr, fst_inr, MulOpposite.op_zero, zero_smul, add_zero, snd_zero]
      change x.fst • (1 : K) = 0
      rw [Algebra.smul_def, mul_one, ResidueField.algebraMap_eq,
        (IsLocalRing.residue_eq_zero_iff x.fst).mpr hx1]
  let f : ResidueField R →ₗ[R] R := (IsLocalRing.maximalIdeal R).liftQ g hg
  let α : Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 0 :=
    (Ext.linearEquiv₀ (R := R)).symm (ModuleCat.ofHom f)
  have h0 : α = 0 := Subsingleton.elim α 0
  have h1 := congrArg
    (fun z : Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 0 =>
      (Ext.linearEquiv₀ (R := R) z).hom (1 : ResidueField R)) h0
  simp only [α, LinearEquiv.apply_symm_apply, map_zero, ModuleCat.hom_zero, LinearMap.zero_apply] at h1
  change (IsLocalRing.maximalIdeal R).liftQ g hg (Submodule.Quotient.mk (1 : R)) = 0 at h1
  rw [Submodule.liftQ_apply] at h1
  simp only [g, LinearMap.toSpanSingleton_apply, one_smul] at h1
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h1)

/-! Module M = S over R via fstHom -/

local instance instAlgRS : Algebra R S := (fstHom S S K).toAlgebra

lemma smul_S_eq (r : R) (s : S) : r • s = r.fst * s := rfl

lemma finite_M : Module.Finite R S := by
  rw [Module.finite_def]
  refine ⟨({1} : Finset S), eq_top_iff.mpr fun s _ => ?_⟩
  have hs : s = (inl s : R) • (1 : S) := by simp [smul_S_eq]
  rw [hs]
  exact Submodule.smul_mem _ (inl s) (Submodule.subset_span (by simp))

lemma X_mem_maxR : (inl (X : S) : R) ∈ IsLocalRing.maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst,
    fst_inl, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, maximalIdeal_eq_span_X]
  exact Ideal.subset_span rfl

lemma ext0_M_subsingleton :
    Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R S) 0) := by
  refine ⟨fun a b => (Ext.linearEquiv₀ (R := R)).injective (ModuleCat.hom_ext (LinearMap.ext fun z => ?_))⟩
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective z
  have hkill : ∀ α : Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R S) 0,
      (Ext.linearEquiv₀ (R := R) α).hom (residue R 1) = 0 := by
    intro α
    have hX : (inl (X : S) : R) • (residue R 1) = 0 := by
      change algebraMap R (ResidueField R) (inl X) * residue R 1 = 0
      rw [ResidueField.algebraMap_eq, (IsLocalRing.residue_eq_zero_iff (inl X)).mpr X_mem_maxR,
        zero_mul]
    have h0 := congrArg ((Ext.linearEquiv₀ (R := R) α).hom) hX
    rw [map_smul, map_zero, smul_S_eq, fst_inl] at h0
    exact (mul_eq_zero.mp h0).resolve_left (PowerSeries.X_ne_zero)
  have hr : residue R r = r • residue R 1 := by
    change algebraMap R (ResidueField R) r = algebraMap R (ResidueField R) r * 1
    simp
  change (Ext.linearEquiv₀ (R := R) a).hom (residue R r) =
    (Ext.linearEquiv₀ (R := R) b).hom (residue R r)
  rw [hr, map_smul, map_smul, hkill a, hkill b]

/-! Ext¹(ResidueField R, M) ≃ₗ[R] ResidueField R -/

local instance instAlgRK : Algebra R K :=
  ((algebraMap S K).comp (fstHom S S K)).toAlgebra

lemma resR_equiv_K : Nonempty (ResidueField R ≃ₗ[R] K) := by
  let g : R →ₗ[R] K := Algebra.linearMap R K
  have hg : IsLocalRing.maximalIdeal R ≤ LinearMap.ker g := by
    intro r hr
    rw [LinearMap.mem_ker]
    change residue S r.fst = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst]
      using hr
  let q : ResidueField R →ₗ[R] K := (IsLocalRing.maximalIdeal R).liftQ g hg
  refine ⟨LinearEquiv.ofBijective q ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective z
    change (IsLocalRing.maximalIdeal R).liftQ g hg (Submodule.Quotient.mk r) = 0 at hz
    rw [Submodule.liftQ_apply] at hz
    change residue S r.fst = 0 at hz
    rw [IsLocalRing.residue_eq_zero_iff] at hz
    have hr : r ∈ IsLocalRing.maximalIdeal R := by
      simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst]
        using hz
    exact (IsLocalRing.residue_eq_zero_iff r).mpr hr
  · intro k
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective k
    refine ⟨residue R (inl s), ?_⟩
    change (IsLocalRing.maximalIdeal R).liftQ g hg (Submodule.Quotient.mk (inl s : R)) = residue S s
    rw [Submodule.liftQ_apply]
    rfl

lemma ext1_M_iso :
    Nonempty (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R S) 1 ≃ₗ[R] ResidueField R) := by
  obtain ⟨eRK⟩ := resR_equiv_K
  let π : R →ₗ[R] ResidueField R := (IsLocalRing.maximalIdeal R).mkQ
  let C := π.shortComplexKer
  have hC : C.ShortExact := LinearMap.shortExact_shortComplexKer (Submodule.mkQ_surjective _)
  let δ : Ext C.X₁ (ModuleCat.of R S) 0 →ₗ[R] Ext C.X₃ (ModuleCat.of R S) 1 :=
    { toFun := fun x => hC.extClass.comp x (add_comm 1 0)
      map_add' := fun x y => Ext.comp_add _ _ _ _
      map_smul' := fun r x => Ext.comp_smul _ _ _ _ }
  have hδ_surj : Function.Surjective δ :=
    precomp_extClass_surjective_of_projective_X₂ (ModuleCat.of R S) hC 0
  let x0 : LinearMap.ker π := ⟨inl (X : S), by
    rw [LinearMap.mem_ker]
    exact (IsLocalRing.residue_eq_zero_iff (inl X)).mpr X_mem_maxR⟩
  let ev : Ext C.X₁ (ModuleCat.of R S) 0 →ₗ[R] K :=
    { toFun := fun x => residue S ((Ext.linearEquiv₀ (R := R) x).hom x0)
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun r x => by
        simp only [map_smul, ModuleCat.hom_smul, LinearMap.smul_apply, smul_S_eq, map_mul]
        rfl }
  have hz_dvd : ∀ z : LinearMap.ker π, (X : S) ∣ z.1.fst := by
    intro z
    rw [← Ideal.mem_span_singleton, ← maximalIdeal_eq_span_X]
    have hz : z.1 ∈ IsLocalRing.maximalIdeal R := by
      rw [← IsLocalRing.residue_eq_zero_iff]
      exact LinearMap.mem_ker.mp z.2
    simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst]
      using hz
  have hev_surj : Function.Surjective ev := by
    intro k
    obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective k
    let φ : LinearMap.ker π →ₗ[R] S :=
      { toFun := fun z => t * Classical.choose (hz_dvd z)
        map_add' := fun z₁ z₂ => by
          have h1 := Classical.choose_spec (hz_dvd z₁)
          have h2 := Classical.choose_spec (hz_dvd z₂)
          have h12 := Classical.choose_spec (hz_dvd (z₁ + z₂))
          have hX : (X : S) * Classical.choose (hz_dvd (z₁ + z₂)) =
              (X : S) * (Classical.choose (hz_dvd z₁) + Classical.choose (hz_dvd z₂)) := by
            rw [mul_add, ← h1, ← h2, ← h12]
            rfl
          rw [mul_left_cancel₀ PowerSeries.X_ne_zero hX, mul_add]
        map_smul' := fun r z => by
          have hz := Classical.choose_spec (hz_dvd z)
          have hrz := Classical.choose_spec (hz_dvd (r • z))
          have hX : (X : S) * Classical.choose (hz_dvd (r • z)) =
              (X : S) * (r.fst * Classical.choose (hz_dvd z)) := by
            rw [← mul_assoc, mul_comm (X : S) r.fst, mul_assoc, ← hz, ← hrz]
            rfl
          rw [mul_left_cancel₀ PowerSeries.X_ne_zero hX]
          change t * (r.fst * Classical.choose (hz_dvd z)) = r.fst * (t * Classical.choose (hz_dvd z))
          ring }
    refine ⟨(Ext.linearEquiv₀ (R := R)).symm (ModuleCat.ofHom φ), ?_⟩
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, ModuleCat.hom_ofHom]
    have hx0 : Classical.choose (hz_dvd x0) = 1 := by
      apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℚ))
      rw [mul_one]
      exact (Classical.choose_spec (hz_dvd x0)).symm
    change residue S (t * Classical.choose (hz_dvd x0)) = residue S t
    rw [hx0, mul_one]
  have hker : LinearMap.ker δ = LinearMap.ker ev := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ hC (ModuleCat.of R S) x (add_comm 1 0) hx
      have heq : (Ext.linearEquiv₀ (R := R) ((Ext.mk₀ C.f).comp y (zero_add 0))).hom =
          (Ext.linearEquiv₀ (R := R) y).hom.comp (LinearMap.ker π).subtype := by
        have hcomp : (Ext.mk₀ C.f).comp y (zero_add 0) =
            (Ext.linearEquiv₀ (R := R)).symm (C.f ≫ Ext.linearEquiv₀ (R := R) y) := by
          conv_lhs => rw [← Ext.mk₀_linearEquiv₀_apply (R := R) y]
          rw [Ext.mk₀_comp_mk₀]
          rfl
        rw [hcomp, LinearEquiv.apply_symm_apply]
        rfl
      change residue S ((Ext.linearEquiv₀ (R := R) ((Ext.mk₀ C.f).comp y (zero_add 0))).hom x0) = 0
      rw [heq]
      change residue S ((Ext.linearEquiv₀ (R := R) y).hom (inl (X : S))) = 0
      have hinl : (inl (X : S) : R) = (inl (X : S) : R) • (1 : R) := by simp
      rw [hinl, map_smul, smul_S_eq, fst_inl, map_mul,
        (IsLocalRing.residue_eq_zero_iff (X : S)).mpr
          (maximalIdeal_eq_span_X (k := ℚ) ▸ Ideal.subset_span rfl),
        zero_mul]
    · intro hx
      change residue S ((Ext.linearEquiv₀ (R := R) x).hom x0) = 0 at hx
      rw [IsLocalRing.residue_eq_zero_iff, maximalIdeal_eq_span_X, Ideal.mem_span_singleton] at hx
      obtain ⟨s, hs⟩ := hx
      let φ := (Ext.linearEquiv₀ (R := R) x).hom
      let ψ : R →ₗ[R] S := LinearMap.toSpanSingleton R S s
      have hφψ : φ = ψ.comp (LinearMap.ker π).subtype := by
        refine LinearMap.ext fun z => ?_
        obtain ⟨g, hg⟩ := hz_dvd z
        let z_inr : LinearMap.ker π := ⟨inr z.1.snd, by
          rw [LinearMap.mem_ker]
          apply (IsLocalRing.residue_eq_zero_iff _).mpr
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst,
            fst_inr]
          exact not_isUnit_zero⟩
        have hz_eq : z = (inl g : R) • x0 + z_inr := by
          ext1
          apply TrivSqZeroExt.ext
          · change z.1.fst = g * X + 0
            rw [add_zero, mul_comm, hg]
          · change z.1.snd = ((inl g : R) • (inl (X : S) : R) + inr z.1.snd).snd
            simp [Algebra.smul_def, fst_inl, snd_inl]
        have hkill_inr : φ z_inr = 0 := by
          have hXinr : (inl (X : S) : R) • z_inr = 0 := by
            ext1
            apply TrivSqZeroExt.ext
            · simp [z_inr]
            · change (X : S) • z.1.snd + (0 : S) • (0 : K) = 0
              rw [zero_smul, add_zero, Algebra.smul_def, ResidueField.algebraMap_eq,
                (IsLocalRing.residue_eq_zero_iff (X : S)).mpr
                  (maximalIdeal_eq_span_X (k := ℚ) ▸ Ideal.subset_span rfl),
                zero_mul]
          have h0 := congrArg φ hXinr
          rw [map_smul, map_zero, smul_S_eq, fst_inl] at h0
          exact (mul_eq_zero.mp h0).resolve_left PowerSeries.X_ne_zero
        change φ z = z.1.fst * s
        conv_lhs => rw [hz_eq, map_add, map_smul, smul_S_eq, fst_inl, hs, hkill_inr, add_zero]
        rw [hg]
        ring
      have hx_eq : x = (Ext.mk₀ C.f).comp ((Ext.linearEquiv₀ (R := R)).symm (ModuleCat.ofHom ψ)) (zero_add 0) := by
        conv_rhs => rw [Ext.linearEquiv₀_symm_apply, Ext.mk₀_comp_mk₀]
        apply (Ext.linearEquiv₀ (R := R)).injective
        rw [← Ext.linearEquiv₀_symm_apply (R := R), LinearEquiv.apply_symm_apply]
        exact ModuleCat.hom_ext hφψ
      rw [hx_eq]
      change hC.extClass.comp ((Ext.mk₀ C.f).comp _ (zero_add 0)) (add_comm 1 0) = 0
      rw [← Ext.comp_assoc_of_second_deg_zero _ _ _ (add_comm 1 0),
        ShortComplex.ShortExact.extClass_comp, Ext.zero_comp]
  let e1 := δ.quotKerEquivOfSurjective hδ_surj
  let e2 := ev.quotKerEquivOfSurjective hev_surj
  let e3 := Submodule.quotEquivOfEq _ _ hker
  exact ⟨e1.symm.trans (e3.trans (e2.trans eRK.symm))⟩

lemma witness :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (d : ℕ),
      ringKrullDim R = d ∧
        ¬ OMA.S_mo_163976.HasDepth (ModuleCat.of R R) d ∧
        ∃ M : ModuleCat R,
          Module.Finite R M ∧ OMA.S_mo_163976.HasDepth M d ∧
            Nonempty (Ext (ModuleCat.of R (ResidueField R)) M d ≃ₗ[R] ResidueField R) := by
  refine ⟨R, inferInstance, inferInstance, inferInstance, 1, ?_, not_hasDepth_R,
    ModuleCat.of R S, finite_M, ⟨fun i hi => ?_, ?_⟩, ext1_M_iso⟩
  · simpa using ringKrullDim_R
  · obtain rfl := Nat.lt_one_iff.mp hi
    exact ext0_M_subsingleton
  · obtain ⟨e⟩ := ext1_M_iso
    exact ⟨⟨e.symm 0, e.symm 1, fun h => zero_ne_one (e.symm.injective h)⟩⟩

end

end OMA.P_mo_163976

theorem OMA.solution : type_of% @OMA.S_mo_163976.main :=
  OMA.P_mo_163976.witness
