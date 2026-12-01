import OMAStatements.S_mo_159625

namespace OMA_mo_159625_aux

private lemma fg_of_rep_fp {G : Type*} [Group G]
    (hfp : Module.FinitePresentation (MonoidAlgebra ℚ G)
      (Representation.trivial ℚ G (ULift ℚ)).asModule) : Group.FG G := by
  classical
  let ρ := Representation.trivial ℚ G (ULift ℚ)
  let ε : MonoidAlgebra ℚ G →ₗ[MonoidAlgebra ℚ G] ρ.asModule :=
    { toFun := fun r => r • ρ.asModuleEquiv.symm (ULift.up 1)
      map_add' := fun r s => add_smul r s _
      map_smul' := fun r s => smul_eq_mul r s ▸ mul_smul r s _ }
  have hε_surj : Function.Surjective ε := by
    intro y
    refine ⟨algebraMap ℚ (MonoidAlgebra ℚ G) (ρ.asModuleEquiv y).down, ?_⟩
    apply ρ.asModuleEquiv.injective
    simp only [ε]
    change (ρ.asAlgebraHom (algebraMap ℚ (MonoidAlgebra ℚ G) (ρ.asModuleEquiv y).down))
      (ULift.up 1) = ρ.asModuleEquiv y
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply]
    ext
    simp
  have hker_fg : (LinearMap.ker ε).FG := Module.FinitePresentation.fg_ker ε hε_surj
  obtain ⟨T, hT⟩ := hker_fg
  let S : Finset G := T.biUnion fun t => t.coeff.support
  let H : Subgroup G := Subgroup.closure (S : Set G)
  let χ₀ : MonoidAlgebra ℚ G →ₗ[ℚ] ℚ :=
    { toFun := fun r => r.coeff.sum fun _ a => a
      map_add' := fun r s => by
        rw [MonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      map_smul' := fun q r => by
        change (q • r).coeff.sum (fun _ a => a) = q * r.coeff.sum (fun _ a => a)
        rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ => rfl),
          Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        rfl }
  have hχ₀_ε : ∀ r : MonoidAlgebra ℚ G, χ₀ r = (ρ.asModuleEquiv (ε r)).down := by
    intro r
    apply MonoidAlgebra.induction_on r
    · intro g
      simp only [χ₀, LinearMap.coe_mk, AddHom.coe_mk, MonoidAlgebra.of_apply,
        MonoidAlgebra.coeff_single, Finsupp.sum_single_index, ε, Representation.asModuleEquiv_map_smul]
      change (1 : ℚ) = (ρ.asAlgebraHom (MonoidAlgebra.single g 1) (ULift.up 1)).down
      simp [ρ]
    · intro f g hf hg
      simp only [map_add, hf, hg, ULift.add_down]
    · intro q f hf
      simp only [map_smul, hf, smul_eq_mul]
      have hsm : ε (q • f) = algebraMap ℚ (MonoidAlgebra ℚ G) q • ε f := by
        rw [Algebra.smul_def]
        exact ε.map_smul (algebraMap ℚ (MonoidAlgebra ℚ G) q) f
      rw [hsm, Representation.asModuleEquiv_map_smul]
      change q * (ρ.asModuleEquiv (ε f)).down =
        ((ρ.asAlgebraHom (algebraMap ℚ (MonoidAlgebra ℚ G) q)) (ρ.asModuleEquiv (ε f))).down
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply]
      rfl
  let χ : MonoidAlgebra ℚ G →ₗ[ℚ] ℚ :=
    { toFun := fun r => r.coeff.sum fun x a => if x ∈ H then a else 0
      map_add' := fun r s => by
        rw [MonoidAlgebra.coeff_add]
        apply Finsupp.sum_add_index
        · intro x _; split_ifs <;> rfl
        · intro x _ a b; split_ifs <;> ring
      map_smul' := fun q r => by
        change (q • r).coeff.sum (fun x a => if x ∈ H then a else 0) =
          q * r.coeff.sum (fun x a => if x ∈ H then a else 0)
        rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun x => by split_ifs <;> rfl),
          Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring }
  have hχ_single : ∀ (x : G) (q : ℚ), χ (MonoidAlgebra.single x q) = if x ∈ H then q else 0 := by
    intro x q
    by_cases hq : q = 0
    · subst hq; simp [χ]
    · simp only [χ, LinearMap.coe_mk, AddHom.coe_mk, MonoidAlgebra.coeff_single]
      rw [Finsupp.sum_single_index (by split_ifs <;> rfl)]
  have hχ_mul_mem : ∀ (c t : MonoidAlgebra ℚ G), t ∈ T → χ (c * t) = 0 := by
    intro c t ht
    have ht_ker : t ∈ LinearMap.ker ε := by
      rw [← hT]
      exact Submodule.subset_span ht
    have ht_sum : χ₀ t = 0 := by
      rw [hχ₀_ε, LinearMap.mem_ker.mp ht_ker]
      rfl
    have ht_supp : ∀ y ∈ t.coeff.support, y ∈ H := by
      intro y hy
      exact Subgroup.subset_closure (Finset.mem_biUnion.mpr ⟨t, ht, hy⟩)
    apply MonoidAlgebra.induction_on c
    · intro x
      have hxt : MonoidAlgebra.of ℚ G x * t =
          t.coeff.sum (fun y b => MonoidAlgebra.single (x * y) b) := by
        rw [MonoidAlgebra.of_apply]
        conv_lhs => rw [← MonoidAlgebra.sum_coeff_single t, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [MonoidAlgebra.single_mul_single, one_mul]
      rw [hxt]
      change χ (∑ y ∈ t.coeff.support, MonoidAlgebra.single (x * y) (t.coeff y)) = 0
      rw [map_sum]
      calc ∑ y ∈ t.coeff.support, χ (MonoidAlgebra.single (x * y) (t.coeff y))
          = ∑ y ∈ t.coeff.support, (if x * y ∈ H then t.coeff y else 0) :=
            Finset.sum_congr rfl fun y _ => hχ_single (x * y) (t.coeff y)
        _ = ∑ y ∈ t.coeff.support, (if x ∈ H then t.coeff y else 0) := by
            refine Finset.sum_congr rfl fun y hy => ?_
            rw [H.mul_mem_cancel_right (ht_supp y hy)]
        _ = (if x ∈ H then (1 : ℚ) else 0) * ∑ y ∈ t.coeff.support, t.coeff y := by
            split_ifs <;> simp
        _ = (if x ∈ H then (1 : ℚ) else 0) * χ₀ t := rfl
        _ = 0 := by rw [ht_sum, mul_zero]
    · intro c₁ c₂ h₁ h₂
      rw [add_mul, map_add, h₁, h₂, add_zero]
    · intro q c hc
      rw [smul_mul_assoc, map_smul, hc, smul_zero]
  have hH_top : H = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    have hmem_ker : MonoidAlgebra.of ℚ G g - 1 ∈ LinearMap.ker ε := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      simp only [ε, LinearMap.coe_mk, AddHom.coe_mk, one_smul]
      rw [← ρ.asModuleEquiv_symm_map_rho g (ULift.up 1)]
      rfl
    rw [← hT, Submodule.mem_span_finset] at hmem_ker
    obtain ⟨f, -, hf⟩ := hmem_ker
    have hχ_eq : χ (MonoidAlgebra.of ℚ G g - 1) = 0 := by
      rw [← hf, map_sum]
      exact Finset.sum_eq_zero fun t ht => by
        rw [smul_eq_mul]
        exact hχ_mul_mem (f t) t ht
    rw [map_sub, MonoidAlgebra.of_apply, hχ_single, show (1 : MonoidAlgebra ℚ G) =
      MonoidAlgebra.single (1 : G) 1 from rfl, hχ_single, if_pos H.one_mem] at hχ_eq
    by_contra hgH
    rw [if_neg hgH] at hχ_eq
    norm_num at hχ_eq
  exact ⟨⟨S, hH_top⟩⟩

private lemma fp_of_fg {G : Type*} [Group G] (hfg : Group.FG G)
    (V : Type*) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρ : Representation ℚ G V) : Module.FinitePresentation (MonoidAlgebra ℚ G) ρ.asModule := by
  classical
  let R := MonoidAlgebra ℚ G
  let d := Module.finrank ℚ V
  let b : Module.Basis (Fin d) ℚ V := Module.finBasis ℚ V
  let l : (Fin d → R) →ₗ[R] ρ.asModule :=
    { toFun := fun f => ∑ i : Fin d, f i • ρ.asModuleEquiv.symm (b i)
      map_add' := fun f g => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hq_smul : ∀ (q : ℚ) (v : V),
      algebraMap ℚ R q • ρ.asModuleEquiv.symm v = ρ.asModuleEquiv.symm (q • v) :=
    fun q v => (ρ.asModuleEquiv_symm_map_smul q v).symm
  have hl_alg : ∀ (c : Fin d → ℚ),
      l (fun i => algebraMap ℚ R (c i)) = ρ.asModuleEquiv.symm (∑ i : Fin d, c i • b i) := by
    intro c
    simp only [l, LinearMap.coe_mk, AddHom.coe_mk, hq_smul, ← map_sum]
  have hl_surj : Function.Surjective l := by
    intro x
    refine ⟨fun i => algebraMap ℚ R (b.repr (ρ.asModuleEquiv x) i), ?_⟩
    rw [hl_alg, b.sum_repr]
    exact ρ.asModuleEquiv.symm_apply_apply x
  let rel : G → Fin d → (Fin d → R) := fun g j =>
    Pi.single j (MonoidAlgebra.of ℚ G g) - fun i => algebraMap ℚ R (b.repr (ρ g (b j)) i)
  have hrel_ker : ∀ g j, rel g j ∈ LinearMap.ker l := by
    intro g j
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, hl_alg, b.sum_repr]
    change (∑ i : Fin d,
      (Pi.single j (MonoidAlgebra.of ℚ G g) : Fin d → R) i • ρ.asModuleEquiv.symm (b i)) =
      ρ.asModuleEquiv.symm (ρ g (b j))
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, ρ.asModuleEquiv_symm_map_rho]
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  obtain ⟨S, hS⟩ := hfg.out
  let S' : Finset G := S ∪ S.image (·⁻¹)
  let K₀ : Submodule R (Fin d → R) :=
    Submodule.span R (Set.range fun p : S' × Fin d => rel p.1.1 p.2)
  have hK₀_fg : K₀.FG := Submodule.fg_span (Set.finite_range _)
  have hK₀_le : K₀ ≤ LinearMap.ker l := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨⟨g, _⟩, j⟩, rfl⟩
    exact hrel_ker g j
  let P : G → Prop := fun g => ∀ j : Fin d, ∃ c : Fin d → ℚ,
    Pi.single j (MonoidAlgebra.of ℚ G g) - (fun i => algebraMap ℚ R (c i)) ∈ K₀
  have hP_mul : ∀ a b, P a → P b → P (a * b) := by
    intro a b ha hb j
    obtain ⟨cb, hcb⟩ := hb j
    choose ca hca using ha
    refine ⟨fun i => ∑ k : Fin d, cb k * ca k i, ?_⟩
    have h1 : MonoidAlgebra.of ℚ G a •
        (Pi.single j (MonoidAlgebra.of ℚ G b) - fun i => algebraMap ℚ R (cb i)) ∈ K₀ :=
      K₀.smul_mem _ hcb
    have h2 : (∑ k : Fin d, algebraMap ℚ R (cb k) •
        (Pi.single k (MonoidAlgebra.of ℚ G a) - fun i => algebraMap ℚ R (ca k i))) ∈ K₀ :=
      K₀.sum_mem fun k _ => K₀.smul_mem _ (hca k)
    have hsum := K₀.add_mem h1 h2
    convert hsum using 1
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      map_sum, map_mul]
    have hmul_single : MonoidAlgebra.of ℚ G a *
        (Pi.single j (MonoidAlgebra.of ℚ G b) : Fin d → R) i =
        (Pi.single j (MonoidAlgebra.of ℚ G (a * b)) : Fin d → R) i := by
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same, Pi.single_eq_same, ← map_mul]
      · simp [Pi.single_eq_of_ne hij]
    have hsum_single : (∑ k : Fin d, algebraMap ℚ R (cb k) *
        (Pi.single k (MonoidAlgebra.of ℚ G a) : Fin d → R) i) =
        MonoidAlgebra.of ℚ G a * algebraMap ℚ R (cb i) := by
      rw [Finset.sum_eq_single i]
      · simp [Algebra.commutes]
      · intro k _ hki; simp [Pi.single_eq_of_ne (Ne.symm hki)]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    simp only [mul_sub, Finset.sum_sub_distrib, hmul_single, hsum_single, ← map_mul]
    rw [sub_add_sub_cancel]
  have hP : ∀ g : G, P g ∧ P g⁻¹ := by
    intro g
    have hg : g ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      refine ⟨fun j => ?_, fun j => ?_⟩
      · refine ⟨fun i => b.repr (ρ x (b j)) i, ?_⟩
        exact Submodule.subset_span ⟨(⟨x, Finset.mem_union_left _ hx⟩, j), rfl⟩
      · refine ⟨fun i => b.repr (ρ x⁻¹ (b j)) i, ?_⟩
        exact Submodule.subset_span
          ⟨(⟨x⁻¹, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩, j), rfl⟩
    | one =>
      have hone : P 1 := fun j => ⟨Pi.single j 1, by
        have heq : (fun i : Fin d => algebraMap ℚ R ((Pi.single j (1 : ℚ) : Fin d → ℚ) i)) =
            Pi.single j (MonoidAlgebra.of ℚ G 1) := by
          funext i
          by_cases hij : i = j
          · subst hij
            simp only [Pi.single_eq_same, map_one]
          · simp [Pi.single_eq_of_ne hij]
        rw [heq, sub_self]
        exact K₀.zero_mem⟩
      exact ⟨hone, by simpa using hone⟩
    | mul x y _ _ hx hy =>
      exact ⟨hP_mul x y hx.1 hy.1, by rw [mul_inv_rev]; exact hP_mul y⁻¹ x⁻¹ hy.2 hx.2⟩
    | inv x _ hx =>
      exact ⟨hx.2, by simpa using hx.1⟩
  have hker_eq : LinearMap.ker l = K₀ := by
    refine le_antisymm (fun f hf => ?_) hK₀_le
    have hf_decomp : f = ∑ j : Fin d, ∑ g ∈ (f j).coeff.support,
        algebraMap ℚ R ((f j).coeff g) • Pi.single j (MonoidAlgebra.of ℚ G g) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · have hterm : ∀ g : G, algebraMap ℚ R ((f i).coeff g) *
            (Pi.single i (MonoidAlgebra.of ℚ G g) : Fin d → R) i =
            MonoidAlgebra.single g ((f i).coeff g) := by
          intro g
          rw [Pi.single_eq_same, MonoidAlgebra.of_apply, Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, one_mul]
          ext x
          change (f i).coeff g * (MonoidAlgebra.single g 1).coeff x =
            (MonoidAlgebra.single g ((f i).coeff g)).coeff x
          simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
        simp_rw [hterm]
        exact (MonoidAlgebra.sum_coeff_single (f i)).symm
      · intro j _ hji
        refine Finset.sum_eq_zero fun g _ => ?_
        simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    choose c hc using fun g j => (hP g).1 j
    let c₀ : Fin d → ℚ := fun i =>
      ∑ j : Fin d, ∑ g ∈ (f j).coeff.support, (f j).coeff g * c g j i
    let v₀ : Fin d → R := fun i => algebraMap ℚ R (c₀ i)
    have hdiff : f - v₀ ∈ K₀ := by
      have hsum : (∑ j : Fin d, ∑ g ∈ (f j).coeff.support, algebraMap ℚ R ((f j).coeff g) •
          (Pi.single j (MonoidAlgebra.of ℚ G g) - fun i => algebraMap ℚ R (c g j i))) ∈ K₀ :=
        K₀.sum_mem fun j _ => K₀.sum_mem fun g _ => K₀.smul_mem _ (hc g j)
      convert hsum using 1
      funext i
      have hfi : f i = ∑ j : Fin d, ∑ g ∈ (f j).coeff.support,
          algebraMap ℚ R ((f j).coeff g) * (Pi.single j (MonoidAlgebra.of ℚ G g) : Fin d → R) i := by
        have h1 := congrArg (fun u : Fin d → R => u i) hf_decomp
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
      simp only [v₀, c₀, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
      rw [hfi]
    have hv₀_ker : v₀ ∈ LinearMap.ker l := by
      have hd := hK₀_le hdiff
      rw [LinearMap.mem_ker, map_sub, LinearMap.mem_ker.mp hf, zero_sub, neg_eq_zero] at hd
      exact LinearMap.mem_ker.mpr hd
    have hc₀_zero : ∀ i, c₀ i = 0 := by
      have h0 : (∑ i : Fin d, c₀ i • b i) = 0 := by
        have hv0 := LinearMap.mem_ker.mp hv₀_ker
        rw [hl_alg] at hv0
        have := congrArg ρ.asModuleEquiv hv0
        simpa using this
      intro i
      have hrepr := congrArg (fun v => b.repr v i) h0
      simp [map_sum, map_smul, Finsupp.single_apply] at hrepr
      exact hrepr
    have hv₀_zero : v₀ = 0 := by
      ext i; simp [v₀, hc₀_zero i]
    rwa [hv₀_zero, sub_zero] at hdiff
  exact Module.finitePresentation_of_surjective l hl_surj (by rw [hker_eq]; exact hK₀_fg)

end OMA_mo_159625_aux

theorem OMA.solution : type_of% @OMA.S_mo_159625.main := by
  intro G _ _
  constructor
  · intro hfg V _ _ _ ρ
    exact OMA_mo_159625_aux.fp_of_fg hfg V ρ
  · intro hrep
    exact OMA_mo_159625_aux.fg_of_rep_fp (hrep (ULift ℚ) (Representation.trivial ℚ G (ULift ℚ)))
