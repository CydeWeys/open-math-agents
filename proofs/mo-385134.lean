import OMAStatements.S_mo_385134

namespace OMA.P_mo_385134

open scoped Classical Pointwise
open Finset Module

/-! ### Part 1: Exposed faces of a finite point set and their lattice structure -/

section Faces

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]

/-- `F` is an exposed face of a finite point set `S` in a real vector space. -/
def IsFace (S F : Finset V) : Prop :=
  F = ∅ ∨ ∃ (ℓ : V →ₗ[ℝ] ℝ) (c : ℝ), (∀ v ∈ S, ℓ v ≤ c) ∧ F = S.filter (fun v => ℓ v = c)

lemma isFace_empty (S : Finset V) : IsFace S ∅ := Or.inl rfl

lemma isFace_self (S : Finset V) : IsFace S S :=
  Or.inr ⟨0, 0, fun _ _ => le_rfl, by simp⟩

lemma isFace_subset {S F : Finset V} (h : IsFace S F) : F ⊆ S := by
  rcases h with rfl | ⟨_, _, _, rfl⟩
  · exact empty_subset S
  · exact filter_subset _ _

lemma isFace_inter {S F G : Finset V} (hF : IsFace S F) (hG : IsFace S G) :
    IsFace S (F ∩ G) := by
  rcases hF with rfl | ⟨ℓ₁, c₁, h₁, rfl⟩
  · simp [isFace_empty]
  rcases hG with rfl | ⟨ℓ₂, c₂, h₂, rfl⟩
  · simp [isFace_empty]
  refine Or.inr ⟨ℓ₁ + ℓ₂, c₁ + c₂, fun v hv => add_le_add (h₁ v hv) (h₂ v hv), ?_⟩
  ext v
  simp only [Finset.mem_inter, Finset.mem_filter, LinearMap.add_apply]
  constructor
  · rintro ⟨⟨hv, h1⟩, ⟨_, h2⟩⟩
    exact ⟨hv, by linarith⟩
  · rintro ⟨hv, h12⟩
    have hv1 := h₁ v hv
    have hv2 := h₂ v hv
    exact ⟨⟨hv, by linarith⟩, ⟨hv, by linarith⟩⟩

lemma isFace_of_subset {S F G : Finset V} (hF : IsFace S F) (hFG : F ⊆ G) (hGS : G ⊆ S) :
    IsFace G F := by
  rcases hF with rfl | ⟨ℓ, c, hℓ, rfl⟩
  · exact isFace_empty G
  refine Or.inr ⟨ℓ, c, fun v hv => hℓ v (hGS hv), ?_⟩
  ext v
  constructor
  · intro hv
    exact Finset.mem_filter.mpr ⟨hFG hv, (Finset.mem_filter.mp hv).2⟩
  · intro hv
    have hv' := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hGS hv'.1, hv'.2⟩

lemma isFace_trans {S G F : Finset V} (hG : IsFace S G) (hF : IsFace G F) :
    IsFace S F := by
  rcases hF with rfl | ⟨ℓF, cF, hℓF, rfl⟩
  · exact isFace_empty S
  rcases hG with rfl | ⟨ℓG, cG, hℓG, rfl⟩
  · simp [isFace_empty]
  set G' := S.filter (fun v => ℓG v = cG)
  set R := S \ G'
  by_cases hR : R.Nonempty
  · set m := R.inf' hR (fun v => cG - ℓG v)
    have hm : 0 < m := by
      rw [lt_inf'_iff]
      intro v hv
      have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
      have hvG : v ∉ G' := (Finset.mem_sdiff.mp hv).2
      have hne : ℓG v ≠ cG := fun h => hvG (Finset.mem_filter.mpr ⟨hvS, h⟩)
      have hle := hℓG v hvS
      linarith [lt_of_le_of_ne hle hne]
    set M := 1 + R.sup' hR (fun v => |ℓF v - cF|)
    have hM_ge : ∀ v ∈ R, |ℓF v - cF| < M := by
      intro v hv
      have hle : |ℓF v - cF| ≤ R.sup' hR (fun u => |ℓF u - cF|) :=
        le_sup' (fun u => |ℓF u - cF|) hv
      linarith
    have hM_pos : 0 < M := by
      rcases hR with ⟨v, hv⟩
      have := hM_ge v hv
      linarith [abs_nonneg (ℓF v - cF)]
    set δ := m / (2 * M)
    have hδ : 0 < δ := div_pos hm (by linarith)
    refine Or.inr ⟨ℓG + δ • ℓF, cG + δ * cF, ?_, ?_⟩
    · intro v hv
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hvG : v ∈ G'
      · have h1 : ℓG v = cG := (Finset.mem_filter.mp hvG).2
        have h2 : ℓF v ≤ cF := hℓF v hvG
        nlinarith
      · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨hv, hvG⟩
        have hm_le : m ≤ cG - ℓG v := inf'_le (fun u => cG - ℓG u) hvR
        have habs : ℓF v - cF ≤ |ℓF v - cF| := le_abs_self _
        have hlt : |ℓF v - cF| < M := hM_ge v hvR
        have hδM : δ * M = m / 2 := by
          dsimp [δ]; field_simp
        have hstep : δ * (ℓF v - cF) < cG - ℓG v := by nlinarith
        linarith
    · ext v
      simp only [Finset.mem_filter, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      constructor
      · rintro ⟨hvG, hF'⟩
        have hvS := (Finset.mem_filter.mp hvG).1
        have hG' := (Finset.mem_filter.mp hvG).2
        exact ⟨hvS, by rw [hG', hF']⟩
      · rintro ⟨hvS, heq⟩
        by_cases hvG : v ∈ G'
        · have hG' : ℓG v = cG := (Finset.mem_filter.mp hvG).2
          have hF' : ℓF v = cF := by nlinarith
          exact ⟨hvG, hF'⟩
        · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨hvS, hvG⟩
          have hm_le : m ≤ cG - ℓG v := inf'_le (fun u => cG - ℓG u) hvR
          have habs : ℓF v - cF ≤ |ℓF v - cF| := le_abs_self _
          have hlt : |ℓF v - cF| < M := hM_ge v hvR
          have hδM : δ * M = m / 2 := by
            dsimp [δ]; field_simp
          nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hR
    have hGS : G' = S := Finset.Subset.antisymm (filter_subset _ _) hR
    rw [hGS] at hℓF ⊢
    exact Or.inr ⟨ℓF, cF, hℓF, rfl⟩

/-- The subtype of exposed faces of `S`. -/
abbrev Faces (S : Finset V) : Type _ := {F : Finset V // IsFace S F}

noncomputable instance instFintypeFaces (S : Finset V) : Fintype (Faces S) := by
  let e : Faces S ≃ {F : Finset V // F ∈ S.powerset.filter (IsFace S)} :=
    { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨mem_powerset.mpr (isFace_subset x.2), x.2⟩⟩
      invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.ofEquiv _ e.symm

@[simp] lemma faces_le_iff {S : Finset V} {F G : Faces S} : F ≤ G ↔ F.1 ⊆ G.1 := Iff.rfl
@[simp] lemma faces_lt_iff {S : Finset V} {F G : Faces S} : F < G ↔ F.1 ⊂ G.1 := Iff.rfl

noncomputable instance instSemilatticeInfFaces (S : Finset V) : SemilatticeInf (Faces S) where
  inf F G := ⟨F.1 ∩ G.1, isFace_inter F.2 G.2⟩
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ h1 h2 := subset_inter h1 h2

noncomputable instance instOrderTopFaces (S : Finset V) : OrderTop (Faces S) where
  top := ⟨S, isFace_self S⟩
  le_top F := isFace_subset F.2

noncomputable instance instOrderBotFaces (S : Finset V) : OrderBot (Faces S) where
  bot := ⟨∅, isFace_empty S⟩
  bot_le F := empty_subset F.1

noncomputable instance instLatticeFaces (S : Finset V) : Lattice (Faces S) := by
  let upper (F G : Faces S) : Finset (Faces S) :=
    Finset.univ.filter (fun H => F ≤ H ∧ G ≤ H)
  have hupper : ∀ F G : Faces S, (upper F G).Nonempty := fun F G =>
    ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_top, le_top⟩⟩
  exact
    { sup := fun F G => (upper F G).inf' (hupper F G) id
      le_sup_left := fun F G => by
        rw [le_inf'_iff]
        intro H hH
        exact (Finset.mem_filter.mp hH).2.1
      le_sup_right := fun F G => by
        rw [le_inf'_iff]
        intro H hH
        exact (Finset.mem_filter.mp hH).2.2
      sup_le := fun F G H hF hG =>
        inf'_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF, hG⟩) }

/-- The `Finset` of all exposed faces of `S`. -/
noncomputable def facesFinset (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter (IsFace S)

lemma mem_facesFinset {S F : Finset V} : F ∈ facesFinset S ↔ IsFace S F := by
  simp only [facesFinset, Finset.mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact isFace_subset

/-! ### Part 2: Dimension, rank, gradedness, and interval reduction -/

noncomputable def faceDim (F : Finset V) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (F : Set V))

noncomputable def faceRank (F : Finset V) : ℕ :=
  if F = ∅ then 0 else faceDim F + 1

lemma faceDim_singleton (x : V) : faceDim ({x} : Finset V) = 0 := by
  unfold faceDim
  rw [Finset.coe_singleton, vectorSpan_singleton, finrank_bot]

lemma vectorSpan_le_ker_iff {s : Set V} {ℓ : V →ₗ[ℝ] ℝ} :
    vectorSpan ℝ s ≤ LinearMap.ker ℓ ↔ ∀ x ∈ s, ∀ y ∈ s, ℓ x = ℓ y := by
  rw [vectorSpan_def, Submodule.span_le]
  constructor
  · intro h x hx y hy
    have hxy : x - y ∈ s -ᵥ s := Set.vsub_mem_vsub hx hy
    have h0 : ℓ (x - y) = 0 := h hxy
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  · rintro h _ ⟨x, hx, y, hy, rfl⟩
    change ℓ (x - y) = 0
    rw [map_sub, sub_eq_zero]
    exact h x hx y hy

lemma vectorSpan_convexHull_eq (s : Set V) :
    vectorSpan ℝ (convexHull ℝ s) = vectorSpan ℝ s := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx' : x ∈ affineSpan ℝ s := convexHull_subset_affineSpan s hx
    have hy' : y ∈ affineSpan ℝ s := convexHull_subset_affineSpan s hy
    have hdir := AffineSubspace.vsub_mem_direction hx' hy'
    rwa [direction_affineSpan] at hdir
  · exact vectorSpan_mono ℝ (subset_convexHull ℝ s)

lemma linearMap_image_faces {W : Type*} [AddCommGroup W] [Module ℝ W] [DecidableEq W]
    (e : V ≃ₗ[ℝ] W) (S : Finset V) :
    ∀ F : Finset V, IsFace S F ↔ IsFace (S.image e) (F.image e) := by
  intro F
  constructor
  · rintro (rfl | ⟨ℓ, c, hℓ, rfl⟩)
    · simp [isFace_empty]
    · refine Or.inr ⟨ℓ.comp e.symm.toLinearMap, c, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        simpa using hℓ v hv
      · ext w
        simp only [Finset.mem_image, Finset.mem_filter, LinearMap.comp_apply, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨v, ⟨hvS, hvc⟩, rfl⟩
          exact ⟨⟨v, hvS, rfl⟩, by simpa using hvc⟩
        · rintro ⟨⟨v, hvS, rfl⟩, hvc⟩
          exact ⟨v, ⟨hvS, by simpa using hvc⟩, rfl⟩
  · rintro (h0 | ⟨ℓ, c, hℓ, hF⟩)
    · rw [Finset.image_eq_empty] at h0
      rw [h0]
      exact isFace_empty S
    · refine Or.inr ⟨ℓ.comp e.toLinearMap, c, ?_, ?_⟩
      · intro v hv
        exact hℓ (e v) (mem_image_of_mem _ hv)
      · ext v
        have hmem : e v ∈ F.image e ↔ v ∈ F := by
          simp [e.injective.eq_iff]
        rw [← hmem, hF, Finset.mem_filter]
        simp [e.injective.eq_iff]

lemma faceDim_image_equiv {W : Type*} [AddCommGroup W] [Module ℝ W] [DecidableEq W]
    (e : V ≃ₗ[ℝ] W) (F : Finset V) :
    faceDim (F.image e) = faceDim F := by
  unfold faceDim
  have hcast : ((F.image e : Finset W) : Set W) = e '' (F : Set V) := by
    simp [Finset.coe_image]
  rw [hcast]
  have hmap : vectorSpan ℝ (e '' (F : Set V)) =
      (vectorSpan ℝ (F : Set V)).map e.toLinearMap := by
    rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
    congr 1
    ext w
    simp only [Set.mem_vsub, Set.mem_image, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, map_sub e a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_sub e a b).symm⟩
  rw [hmap]
  exact LinearEquiv.finrank_map_eq e (vectorSpan ℝ (F : Set V))

lemma mem_convexHull_iff_sum {s : Finset V} {x : V} :
    x ∈ convexHull ℝ (s : Set V) ↔
      ∃ w : V → ℝ, (∀ y ∈ s, 0 ≤ w y) ∧ ∑ y ∈ s, w y = 1 ∧ ∑ y ∈ s, w y • y = x := by
  rw [Finset.mem_convexHull]
  constructor
  · rintro ⟨w, hw, hsum, hcm⟩
    refine ⟨w, hw, hsum, ?_⟩
    rwa [Finset.centerMass_eq_of_sum_1 s id hsum] at hcm
  · rintro ⟨w, hw, hsum, hlin⟩
    refine ⟨w, hw, hsum, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 s id hsum]
    exact hlin

lemma linearMap_le_on_convexHull {s : Finset V} {ℓ : V →ₗ[ℝ] ℝ} {c : ℝ}
    (hℓ : ∀ v ∈ s, ℓ v ≤ c) {x : V} (hx : x ∈ convexHull ℝ (s : Set V)) :
    ℓ x ≤ c := by
  rcases mem_convexHull_iff_sum.mp hx with ⟨w, hw, hsum, rfl⟩
  rw [map_sum]
  calc ∑ y ∈ s, ℓ (w y • y)
      = ∑ y ∈ s, w y * ℓ y := by simp [map_smul, smul_eq_mul]
    _ ≤ ∑ y ∈ s, w y * c := Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hℓ y hy) (hw y hy)
    _ = (∑ y ∈ s, w y) * c := (Finset.sum_mul _ _ _).symm
    _ = c := by rw [hsum, one_mul]

lemma linearMap_eq_on_convexHull {s : Finset V} {ℓ : V →ₗ[ℝ] ℝ} {c : ℝ}
    (hℓ : ∀ v ∈ s, ℓ v = c) {x : V} (hx : x ∈ convexHull ℝ (s : Set V)) :
    ℓ x = c := by
  rcases mem_convexHull_iff_sum.mp hx with ⟨w, _, hsum, rfl⟩
  rw [map_sum]
  calc ∑ y ∈ s, ℓ (w y • y)
      = ∑ y ∈ s, w y * c := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [map_smul, smul_eq_mul, hℓ y hy]
    _ = (∑ y ∈ s, w y) * c := (Finset.sum_mul _ _ _).symm
    _ = c := by rw [hsum, one_mul]

section FiniteDim

variable [FiniteDimensional ℝ V]

lemma faceRank_strictMono {S : Finset V} {F G : Faces S} (hFG : F < G) :
    faceRank F.1 < faceRank G.1 := by
  have hsub : F.1 ⊂ G.1 := hFG
  have hGne : G.1 ≠ ∅ := by
    intro h
    rw [h] at hsub
    exact Finset.not_ssubset_empty F.1 hsub
  by_cases hF : F.1 = ∅
  · simp [faceRank, hF, hGne]
  · simp only [faceRank, hF, hGne, ↓reduceIte]
    have hFne : F.1.Nonempty := nonempty_iff_ne_empty.mpr hF
    rcases hFne with ⟨x₀, hx₀⟩
    have hGF : IsFace G.1 F.1 := isFace_of_subset F.2 hsub.subset (isFace_subset G.2)
    rcases hGF with hcontra | ⟨ℓ, c, _, hFeq⟩
    · exact absurd hcontra hF
    obtain ⟨v, hvG, hvF⟩ := Finset.exists_of_ssubset hsub
    have hle : vectorSpan ℝ (F.1 : Set V) ≤ vectorSpan ℝ (G.1 : Set V) :=
      vectorSpan_mono ℝ (Finset.coe_subset.mpr hsub.subset)
    have hlt : vectorSpan ℝ (F.1 : Set V) < vectorSpan ℝ (G.1 : Set V) := by
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hvx : v - x₀ ∈ vectorSpan ℝ (G.1 : Set V) :=
        vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hvG) (Finset.mem_coe.mpr (hsub.subset hx₀))
      rw [← heq] at hvx
      have hker : vectorSpan ℝ (F.1 : Set V) ≤ LinearMap.ker ℓ := by
        rw [vectorSpan_le_ker_iff]
        intro a ha b hb
        rw [hFeq] at ha hb
        rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
      have h0 : ℓ (v - x₀) = 0 := hker hvx
      rw [map_sub, sub_eq_zero] at h0
      have hx0c : ℓ x₀ = c := by
        rw [hFeq] at hx₀
        exact (Finset.mem_filter.mp hx₀).2
      have hvc : ℓ v = c := h0.trans hx0c
      exact hvF (hFeq ▸ Finset.mem_filter.mpr ⟨hvG, hvc⟩)
    have hlt_dim : faceDim F.1 < faceDim G.1 := Submodule.finrank_lt_finrank_of_lt hlt
    omega

lemma exists_linear_ne_zero {v : V} (hv : v ≠ 0) :
    ∃ ℓ : V →ₗ[ℝ] ℝ, ℓ v = 1 := by
  let b := Module.finBasis ℝ V
  have hrepr : b.repr v ≠ 0 := by
    intro h
    exact hv (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hrepr (Finsupp.ext h)
  refine ⟨(b.repr v i)⁻¹ • b.coord i, ?_⟩
  simp [Basis.coord_apply, inv_mul_cancel₀ hi]

lemma graded_faces {S : Finset V} {F G : Faces S} (hcov : F ⋖ G) :
    faceRank G.1 = faceRank F.1 + 1 := by
  have hlt : F < G := hcov.lt
  have hrlt : faceRank F.1 < faceRank G.1 := faceRank_strictMono hlt
  by_contra hne
  have hr2 : faceRank F.1 + 2 ≤ faceRank G.1 := by omega
  have hsub : F.1 ⊂ G.1 := hlt
  have hGne : G.1.Nonempty := by
    obtain ⟨v, hv, _⟩ := Finset.exists_of_ssubset hsub
    exact ⟨v, hv⟩
  by_cases hF : F.1 = ∅
  · have hdimG : 1 ≤ faceDim G.1 := by
      simp [faceRank, hF, hGne.ne_empty] at hr2
      omega
    have hspan_ne : vectorSpan ℝ (G.1 : Set V) ≠ ⊥ := by
      intro hbot
      have : faceDim G.1 = 0 := by simp [faceDim, hbot]
      omega
    have h2 : ∃ u ∈ G.1, ∃ v ∈ G.1, u ≠ v := by
      by_contra h
      push Not at h
      apply hspan_ne
      rw [vectorSpan_def, Submodule.span_eq_bot]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      dsimp only
      rw [h u hu v hv]
      exact vsub_self v
    rcases h2 with ⟨u, hu, v, hv, huv⟩
    obtain ⟨ℓ, hℓ⟩ := exists_linear_ne_zero (sub_ne_zero.mpr huv)
    set c := G.1.sup' hGne ℓ
    set H := G.1.filter (fun x => ℓ x = c)
    have hHG : IsFace G.1 H := Or.inr ⟨ℓ, c, fun x hx => le_sup' ℓ hx, rfl⟩
    have hHS : IsFace S H := isFace_trans G.2 hHG
    have hHne : H.Nonempty := by
      obtain ⟨w, hwG, hwc⟩ := exists_mem_eq_sup' hGne ℓ
      exact ⟨w, Finset.mem_filter.mpr ⟨hwG, hwc.symm⟩⟩
    have hHltG : H ⊂ G.1 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
      intro heq
      have hu' : u ∈ H := heq ▸ hu
      have hv' : v ∈ H := heq ▸ hv
      have huH : ℓ u = c := (Finset.mem_filter.mp hu').2
      have hvH : ℓ v = c := (Finset.mem_filter.mp hv').2
      have : ℓ (u - v) = 0 := by rw [map_sub, huH, hvH, sub_self]
      linarith
    have hFltH : F < (⟨H, hHS⟩ : Faces S) := by
      change F.1 ⊂ H
      rw [hF]
      exact empty_ssubset.mpr hHne
    exact hcov.2 hFltH hHltG
  · have hFne : F.1.Nonempty := nonempty_iff_ne_empty.mpr hF
    rcases hFne with ⟨x₀, hx₀⟩
    have hdim2 : faceDim F.1 + 2 ≤ faceDim G.1 := by
      simp [faceRank, hF, hGne.ne_empty] at hr2
      omega
    have hGF : IsFace G.1 F.1 := isFace_of_subset F.2 hsub.subset (isFace_subset G.2)
    rcases hGF with hcontra | ⟨ℓF, cF, hℓF, hFeq⟩
    · exact absurd hcontra hF
    set U : Submodule ℝ V := vectorSpan ℝ (F.1 : Set V)
    set W : Submodule ℝ V := vectorSpan ℝ (G.1 : Set V)
    have hUW : U ≤ W := vectorSpan_mono ℝ (Finset.coe_subset.mpr hsub.subset)
    have hUker : U ≤ LinearMap.ker ℓF := by
      rw [vectorSpan_le_ker_iff]
      intro a ha b hb
      rw [hFeq] at ha hb
      rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
    set WK : Submodule ℝ V := W ⊓ LinearMap.ker ℓF
    have hU_le_WK : U ≤ WK := le_inf hUW hUker
    have hWK_finrank : Module.finrank ℝ W ≤ Module.finrank ℝ WK + 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (ℓF.domRestrict W)
      have hrange : Module.finrank ℝ (LinearMap.range (ℓF.domRestrict W)) ≤ 1 := by
        simpa [Module.finrank_self] using
          Submodule.finrank_le (LinearMap.range (ℓF.domRestrict W))
      have hker_eq : Module.finrank ℝ (LinearMap.ker (ℓF.domRestrict W)) =
          Module.finrank ℝ WK := by
        have heq : (LinearMap.ker (ℓF.domRestrict W)).map W.subtype = WK := by
          ext x
          simp only [WK, Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
            Submodule.coe_subtype, Submodule.mem_inf]
          constructor
          · rintro ⟨⟨y, hyW⟩, hy0, rfl⟩; exact ⟨hyW, hy0⟩
          · rintro ⟨hxW, hx0⟩; exact ⟨⟨x, hxW⟩, hx0, rfl⟩
        rw [← heq]
        exact (Submodule.finrank_map_subtype_eq W _).symm
      omega
    have hU_lt_WK : U < WK := by
      refine lt_of_le_of_ne hU_le_WK ?_
      intro heq
      have hdim_eq : Module.finrank ℝ U = Module.finrank ℝ WK := by rw [heq]
      change Module.finrank ℝ U + 2 ≤ Module.finrank ℝ W at hdim2
      omega
    obtain ⟨w, hwWK, hwU⟩ := SetLike.exists_of_lt hU_lt_WK
    have hwW : w ∈ W := hwWK.1
    have hwker : ℓF w = 0 := hwWK.2
    have hqw_ne : U.mkQ w ≠ 0 := by
      intro h
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
      exact hwU h
    obtain ⟨α, hα⟩ := exists_linear_ne_zero hqw_ne
    set ψ : V →ₗ[ℝ] ℝ := α.comp U.mkQ
    have hψU : U ≤ LinearMap.ker ψ := by
      intro u hu
      change α (U.mkQ u) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hu, map_zero]
    have hψw : ψ w = 1 := hα
    set Rset := G.1 \ F.1
    have hRne : Rset.Nonempty := by
      obtain ⟨v, hvG, hvF⟩ := Finset.exists_of_ssubset hsub
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hvG, hvF⟩⟩
    have hpos : ∀ v ∈ Rset, 0 < cF - ℓF v := by
      intro v hv
      have hvG := (Finset.mem_sdiff.mp hv).1
      have hvF := (Finset.mem_sdiff.mp hv).2
      have hne : ℓF v ≠ cF := fun h => hvF (hFeq ▸ Finset.mem_filter.mpr ⟨hvG, h⟩)
      have hle := hℓF v hvG
      linarith [lt_of_le_of_ne hle hne]
    let ratio : V → ℝ := fun v => (ψ v - ψ x₀) / (cF - ℓF v)
    set R := Rset.sup' hRne ratio
    set ℓH : V →ₗ[ℝ] ℝ := ψ + R • ℓF
    set cH : ℝ := ψ x₀ + R * cF
    set H : Finset V := G.1.filter (fun v => ℓH v = cH)
    have hℓH_le : ∀ v ∈ G.1, ℓH v ≤ cH := by
      intro v hvG
      simp only [ℓH, cH, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hvF : v ∈ F.1
      · have h1 : ψ v = ψ x₀ := by
          have : v - x₀ ∈ U := vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hvF) (Finset.mem_coe.mpr hx₀)
          have h0 : ψ (v - x₀) = 0 := hψU this
          rw [map_sub, sub_eq_zero] at h0
          exact h0
        have h2 : ℓF v = cF := by rw [hFeq] at hvF; exact (Finset.mem_filter.mp hvF).2
        rw [h1, h2]
      · have hvR : v ∈ Rset := Finset.mem_sdiff.mpr ⟨hvG, hvF⟩
        have hrat : ratio v ≤ R := le_sup' ratio hvR
        have hdp := hpos v hvR
        have hmul : ψ v - ψ x₀ ≤ R * (cF - ℓF v) := (div_le_iff₀ hdp).mp hrat
        linarith
    have hHG : IsFace G.1 H := Or.inr ⟨ℓH, cH, hℓH_le, rfl⟩
    have hHS : IsFace S H := isFace_trans G.2 hHG
    have hF_sub_H : F.1 ⊆ H := by
      intro v hvF
      refine Finset.mem_filter.mpr ⟨hsub.subset hvF, ?_⟩
      simp only [ℓH, cH, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have h1 : ψ v = ψ x₀ := by
        have : v - x₀ ∈ U := vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hvF) (Finset.mem_coe.mpr hx₀)
        have h0 : ψ (v - x₀) = 0 := hψU this
        rw [map_sub, sub_eq_zero] at h0
        exact h0
      have h2 : ℓF v = cF := by rw [hFeq] at hvF; exact (Finset.mem_filter.mp hvF).2
      rw [h1, h2]
    have hF_lt_H : F < (⟨H, hHS⟩ : Faces S) := by
      change F.1 ⊂ H
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hF_sub_H, ?_⟩
      obtain ⟨vstar, hvstar, hrat_eq⟩ := exists_mem_eq_sup' hRne ratio
      have hvstarG : vstar ∈ G.1 := (Finset.mem_sdiff.mp hvstar).1
      have hvstarF : vstar ∉ F.1 := (Finset.mem_sdiff.mp hvstar).2
      have hdp := hpos vstar hvstar
      have hvstarH : vstar ∈ H := by
        refine Finset.mem_filter.mpr ⟨hvstarG, ?_⟩
        simp only [ℓH, cH, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        have hmul : ψ vstar - ψ x₀ = R * (cF - ℓF vstar) := by
          have : ratio vstar = R := hrat_eq.symm
          exact (div_eq_iff (ne_of_gt hdp)).mp this
        linarith
      intro heq
      exact hvstarF (heq ▸ hvstarH)
    have hH_lt_G : (⟨H, hHS⟩ : Faces S) < G := by
      change H ⊂ G.1
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
      intro heq
      have hWker : W ≤ LinearMap.ker ℓH := by
        rw [vectorSpan_le_ker_iff]
        intro a ha b hb
        have ha' : a ∈ H := heq ▸ ha
        have hb' : b ∈ H := heq ▸ hb
        have haH : ℓH a = cH := (Finset.mem_filter.mp ha').2
        have hbH : ℓH b = cH := (Finset.mem_filter.mp hb').2
        rw [haH, hbH]
      have h0 : ℓH w = 0 := hWker hwW
      simp only [ℓH, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hψw, hwker,
        mul_zero, add_zero] at h0
      norm_num at h0
    exact hcov.2 hF_lt_H hH_lt_G

/-- Interval `[A, B]` in `Faces S` for nonempty `A < B` is rank-shifted equivalent to `Faces S'`
in the quotient space `V ⧸ vectorSpan ℝ A`. -/
lemma interval_equiv_faces_nonempty {V : Type u} [AddCommGroup V] [Module ℝ V]
    [DecidableEq V] [FiniteDimensional ℝ V] {S : Finset V} {A B : Faces S}
    (hAne : A.1.Nonempty) (hAB : A < B) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℝ W) (_ : DecidableEq W)
      (_ : FiniteDimensional ℝ W)
      (S' : Finset W) (_ : S'.Nonempty) (e : {F : Faces S // A ≤ F ∧ F ≤ B} ≃ Faces S'),
      ∀ F : {F : Faces S // A ≤ F ∧ F ≤ B}, faceRank F.1.1 = faceRank A.1 + faceRank (e F).1 := by
  have hsubAB : A.1 ⊂ B.1 := hAB
  rcases hAne with ⟨x₀, hx₀⟩
  have hBA : IsFace B.1 A.1 := isFace_of_subset A.2 hsubAB.subset (isFace_subset B.2)
  rcases hBA with hcontra | ⟨ℓA, cA, hℓA, hAeq⟩
  · exact absurd (hcontra ▸ hx₀) (notMem_empty _)
  set U : Submodule ℝ V := vectorSpan ℝ (A.1 : Set V)
  let W := V ⧸ U
  set q : V →ₗ[ℝ] W := U.mkQ
  have hUker : U ≤ LinearMap.ker ℓA := by
    rw [vectorSpan_le_ker_iff]
    intro a ha b hb
    rw [hAeq] at ha hb
    rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
  set ℓbarA : W →ₗ[ℝ] ℝ := U.liftQ ℓA hUker
  have hℓbarA_q : ∀ v : V, ℓbarA (q v) = ℓA v := fun v => rfl
  have hpos : ∀ v ∈ B.1 \ A.1, 0 < cA - ℓA v := by
    intro v hv
    have hvB := (Finset.mem_sdiff.mp hv).1
    have hvA := (Finset.mem_sdiff.mp hv).2
    have hne : ℓA v ≠ cA := fun h => hvA (hAeq ▸ Finset.mem_filter.mpr ⟨hvB, h⟩)
    have hle := hℓA v hvB
    linarith [lt_of_le_of_ne hle hne]
  have hx0cA : ℓA x₀ = cA := by rw [hAeq] at hx₀; exact (Finset.mem_filter.mp hx₀).2
  let π : V → W := fun v => (cA - ℓA v)⁻¹ • q (v - x₀)
  have hℓbarA_π : ∀ v ∈ B.1 \ A.1, ℓbarA (π v) = -1 := by
    intro v hv
    have hdp := hpos v hv
    simp only [π, map_smul, hℓbarA_q, map_sub, hx0cA, smul_eq_mul]
    have hne : cA - ℓA v ≠ 0 := ne_of_gt hdp
    have : ℓA v - cA = -(cA - ℓA v) := by ring
    rw [this, mul_neg, inv_mul_cancel₀ hne]
  set S' : Finset W := (B.1 \ A.1).image π
  have hS'ne : S'.Nonempty := by
    obtain ⟨v, hvB, hvA⟩ := Finset.exists_of_ssubset hsubAB
    exact ⟨π v, mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩)⟩
  have hfwd : ∀ F : Faces S, A ≤ F → F ≤ B →
      IsFace S' ((F.1 \ A.1).image π) ∧
      ∀ v ∈ B.1 \ A.1, π v ∈ (F.1 \ A.1).image π → v ∈ F.1 := by
    intro F hAF hFB
    by_cases hFA : F.1 = A.1
    · rw [hFA, Finset.sdiff_self, Finset.image_empty]
      exact ⟨isFace_empty S', fun v _ hv => absurd hv (notMem_empty _)⟩
    · have hBF : IsFace B.1 F.1 := isFace_of_subset F.2 hFB (isFace_subset B.2)
      rcases hBF with hF0 | ⟨ℓ, c, hℓ, hFeq⟩
      · exact absurd (hF0 ▸ hAF hx₀) (notMem_empty _)
      have hUkerℓ : U ≤ LinearMap.ker ℓ := by
        rw [vectorSpan_le_ker_iff]
        intro a ha b hb
        have ha' : a ∈ F.1 := hAF ha
        have hb' : b ∈ F.1 := hAF hb
        rw [hFeq] at ha' hb'
        rw [(Finset.mem_filter.mp ha').2, (Finset.mem_filter.mp hb').2]
      set ℓbar : W →ₗ[ℝ] ℝ := U.liftQ ℓ hUkerℓ
      have hx0c : ℓ x₀ = c := by
        have h := hAF hx₀
        rw [hFeq] at h
        exact (Finset.mem_filter.mp h).2
      have hℓbar_π : ∀ v ∈ B.1 \ A.1, ℓbar (π v) = (cA - ℓA v)⁻¹ * (ℓ v - c) := by
        intro v _
        change ℓbar ((cA - ℓA v)⁻¹ • q (v - x₀)) = _
        rw [map_smul, smul_eq_mul]
        change (cA - ℓA v)⁻¹ * ℓ (v - x₀) = _
        rw [map_sub, hx0c]
      have hle0 : ∀ w ∈ S', ℓbar w ≤ 0 := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        rw [hℓbar_π v hv]
        have hdp := hpos v hv
        have hvB := (Finset.mem_sdiff.mp hv).1
        have h1 : ℓ v - c ≤ 0 := sub_nonpos.mpr (hℓ v hvB)
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hdp)) h1
      have hfilt : (F.1 \ A.1).image π = S'.filter (fun w => ℓbar w = 0) := by
        ext w
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨v, hvFA, rfl⟩
          have hvF := (Finset.mem_sdiff.mp hvFA).1
          have hvA := (Finset.mem_sdiff.mp hvFA).2
          have hvBA : v ∈ B.1 \ A.1 := Finset.mem_sdiff.mpr ⟨hFB hvF, hvA⟩
          have hvc : ℓ v = c := by rw [hFeq] at hvF; exact (Finset.mem_filter.mp hvF).2
          refine ⟨mem_image_of_mem _ hvBA, ?_⟩
          rw [hℓbar_π v hvBA, hvc, sub_self, mul_zero]
        · rintro ⟨hwS', h0⟩
          rcases Finset.mem_image.mp hwS' with ⟨v, hvBA, rfl⟩
          rw [hℓbar_π v hvBA] at h0
          have hdp := hpos v hvBA
          have hvc : ℓ v = c := by
            rcases mul_eq_zero.mp h0 with hinv | hsub0
            · exact absurd hinv (inv_ne_zero (ne_of_gt hdp))
            · linarith
          have hvF : v ∈ F.1 := hFeq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvBA).1, hvc⟩
          exact ⟨v, Finset.mem_sdiff.mpr ⟨hvF, (Finset.mem_sdiff.mp hvBA).2⟩, rfl⟩
      refine ⟨Or.inr ⟨ℓbar, 0, hle0, hfilt⟩, ?_⟩
      intro v hvBA hmem
      rw [hfilt, Finset.mem_filter] at hmem
      rw [hℓbar_π v hvBA] at hmem
      have hdp := hpos v hvBA
      have hvc : ℓ v = c := by
        rcases mul_eq_zero.mp hmem.2 with hinv | hsub0
        · exact absurd hinv (inv_ne_zero (ne_of_gt hdp))
        · linarith
      exact hFeq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvBA).1, hvc⟩
  have hbwd : ∀ G' : Faces S',
      IsFace S (A.1 ∪ (B.1 \ A.1).filter (fun v => π v ∈ G'.1)) := by
    intro G'
    rcases G'.2 with h0 | ⟨ψ, M, hψ, hG'eq⟩
    · rw [h0]
      have : (B.1 \ A.1).filter (fun v => π v ∈ (∅ : Finset W)) = ∅ := by simp
      rw [this, Finset.union_empty]
      exact A.2
    · set ℓ : V →ₗ[ℝ] ℝ := ψ.comp q + M • ℓA
      set c : ℝ := ψ (q x₀) + M * cA
      have hℓ_eval : ∀ v : V, ℓ v - c = ψ (q (v - x₀)) + M * (ℓA v - cA) := by
        intro v
        simp only [ℓ, c, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          smul_eq_mul, map_sub]
        ring
      have hℓ_BA : ∀ v ∈ B.1 \ A.1, ℓ v - c = (cA - ℓA v) * (ψ (π v) - M) := by
        intro v hv
        rw [hℓ_eval]
        have hdp := hpos v hv
        have hne : cA - ℓA v ≠ 0 := ne_of_gt hdp
        have hq : q (v - x₀) = (cA - ℓA v) • π v := by
          simp only [π, smul_smul, mul_inv_cancel₀ hne, one_smul]
        rw [hq, map_smul, smul_eq_mul]
        ring
      have hle : ∀ v ∈ B.1, ℓ v ≤ c := by
        intro v hvB
        by_cases hvA : v ∈ A.1
        · have hvx : v - x₀ ∈ U :=
            vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hvA) (Finset.mem_coe.mpr hx₀)
          have hq0 : q (v - x₀) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hvx
          have hvcA : ℓA v = cA := by rw [hAeq] at hvA; exact (Finset.mem_filter.mp hvA).2
          have h0' : ℓ v - c = 0 := by rw [hℓ_eval, hq0, map_zero, hvcA]; ring
          linarith
        · have hvBA : v ∈ B.1 \ A.1 := Finset.mem_sdiff.mpr ⟨hvB, hvA⟩
          have hdp := hpos v hvBA
          have hψle : ψ (π v) ≤ M := hψ (π v) (mem_image_of_mem _ hvBA)
          have := hℓ_BA v hvBA
          nlinarith
      have heq : A.1 ∪ (B.1 \ A.1).filter (fun v => π v ∈ G'.1) =
          B.1.filter (fun v => ℓ v = c) := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro (hvA | ⟨⟨hvB, hvA⟩, hπG⟩)
          · refine ⟨hsubAB.subset hvA, ?_⟩
            have hvx : v - x₀ ∈ U :=
              vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hvA) (Finset.mem_coe.mpr hx₀)
            have hq0 : q (v - x₀) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hvx
            have hvcA : ℓA v = cA := by rw [hAeq] at hvA; exact (Finset.mem_filter.mp hvA).2
            have h0' : ℓ v - c = 0 := by rw [hℓ_eval, hq0, map_zero, hvcA]; ring
            linarith
          · refine ⟨hvB, ?_⟩
            have hvBA : v ∈ B.1 \ A.1 := Finset.mem_sdiff.mpr ⟨hvB, hvA⟩
            rw [hG'eq] at hπG
            have hψeq : ψ (π v) = M := (Finset.mem_filter.mp hπG).2
            have := hℓ_BA v hvBA
            rw [hψeq, sub_self, mul_zero] at this
            linarith
        · rintro ⟨hvB, hℓc⟩
          by_cases hvA : v ∈ A.1
          · exact Or.inl hvA
          · right
            have hvBA : v ∈ B.1 \ A.1 := Finset.mem_sdiff.mpr ⟨hvB, hvA⟩
            have hdp := hpos v hvBA
            have := hℓ_BA v hvBA
            rw [hℓc, sub_self] at this
            have hψeq : ψ (π v) = M := by
              rcases mul_eq_zero.mp this.symm with h0' | hsub0
              · linarith
              · linarith
            refine ⟨⟨hvB, hvA⟩, ?_⟩
            rw [hG'eq]
            exact Finset.mem_filter.mpr ⟨mem_image_of_mem _ hvBA, hψeq⟩
      have hBF : IsFace B.1 (A.1 ∪ (B.1 \ A.1).filter (fun v => π v ∈ G'.1)) :=
        Or.inr ⟨ℓ, c, hle, heq⟩
      exact isFace_trans B.2 hBF
  let toFun : {F : Faces S // A ≤ F ∧ F ≤ B} → Faces S' := fun F =>
    ⟨(F.1.1 \ A.1).image π, (hfwd F.1 F.2.1 F.2.2).1⟩
  let invFun : Faces S' → {F : Faces S // A ≤ F ∧ F ≤ B} := fun G' =>
    ⟨⟨A.1 ∪ (B.1 \ A.1).filter (fun v => π v ∈ G'.1), hbwd G'⟩,
      subset_union_left,
      union_subset hsubAB.subset (Finset.Subset.trans (filter_subset _ _) Finset.sdiff_subset)⟩
  let e : {F : Faces S // A ≤ F ∧ F ≤ B} ≃ Faces S' :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun F => by
        apply Subtype.ext
        apply Subtype.ext
        ext v
        simp only [invFun, toFun, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro (hvA | ⟨⟨hvB, hvA⟩, hπ⟩)
          · exact F.2.1 hvA
          · exact (hfwd F.1 F.2.1 F.2.2).2 v (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩) hπ
        · intro hvF
          by_cases hvA : v ∈ A.1
          · exact Or.inl hvA
          · exact Or.inr ⟨⟨F.2.2 hvF, hvA⟩, mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hvF, hvA⟩)⟩
      right_inv := fun G' => by
        apply Subtype.ext
        ext w
        simp only [toFun, invFun, Finset.mem_image, Finset.mem_sdiff, Finset.mem_union,
          Finset.mem_filter]
        constructor
        · rintro ⟨v, ⟨hvA | ⟨⟨_, _⟩, hπ⟩, hvnotA⟩, rfl⟩
          · exact absurd hvA hvnotA
          · exact hπ
        · intro hwG'
          have hwS' : w ∈ S' := isFace_subset G'.2 hwG'
          rcases Finset.mem_image.mp hwS' with ⟨v, hvBA, rfl⟩
          exact ⟨v, ⟨Or.inr ⟨Finset.mem_sdiff.mp hvBA, hwG'⟩, (Finset.mem_sdiff.mp hvBA).2⟩, rfl⟩ }
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, S', hS'ne, e, ?_⟩
  intro F
  by_cases hFA : F.1.1 = A.1
  · have he0 : (e F).1 = ∅ := by
      change (F.1.1 \ A.1).image π = ∅
      rw [hFA, Finset.sdiff_self, Finset.image_empty]
    rw [hFA, he0]
    simp [faceRank]
  · have hAne' : A.1 ≠ ∅ := nonempty_iff_ne_empty.mp ⟨x₀, hx₀⟩
    have hFne : F.1.1 ≠ ∅ := nonempty_iff_ne_empty.mp ⟨x₀, F.2.1 hx₀⟩
    have hFAssub : A.1 ⊂ F.1.1 := Finset.ssubset_iff_subset_ne.mpr ⟨F.2.1, Ne.symm hFA⟩
    obtain ⟨v₁, hv₁F, hv₁A⟩ := Finset.exists_of_ssubset hFAssub
    set F' : Finset W := (e F).1
    have hF'ne : F' ≠ ∅ := by
      refine nonempty_iff_ne_empty.mp ⟨π v₁, ?_⟩
      exact mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hv₁F, hv₁A⟩)
    simp only [faceRank, hFne, hAne', hF'ne, ↓reduceIte]
    set K : Submodule ℝ V := vectorSpan ℝ (F.1.1 : Set V)
    have hUK : U ≤ K := vectorSpan_mono ℝ (Finset.coe_subset.mpr F.2.1)
    have hker_eq : Module.finrank ℝ (LinearMap.ker (q.domRestrict K)) = Module.finrank ℝ U := by
      have hmap : (LinearMap.ker (q.domRestrict K)).map K.subtype = U := by
        ext x
        simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
          Submodule.coe_subtype, q]
        constructor
        · rintro ⟨⟨y, _⟩, hyU, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero U).mp hyU
        · intro hxU
          exact ⟨⟨x, hUK hxU⟩, (Submodule.Quotient.mk_eq_zero U).mpr hxU, rfl⟩
      have hfin := Submodule.finrank_map_subtype_eq K (LinearMap.ker (q.domRestrict K))
      rw [← hfin]
      exact congrArg (fun S : Submodule ℝ V => Module.finrank ℝ S) hmap
    have hrn := LinearMap.finrank_range_add_finrank_ker (q.domRestrict K)
    have hrange_eq : LinearMap.range (q.domRestrict K) = K.map q := by
      ext w
      simp [Submodule.mem_map]
    rw [hrange_eq, hker_eq] at hrn
    set w₁ : W := π v₁
    have hw₁_eval : ℓbarA w₁ = -1 := hℓbarA_π v₁ (Finset.mem_sdiff.mpr ⟨F.2.2 hv₁F, hv₁A⟩)
    have hw₁_ne : w₁ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hw₁_eval
      norm_num at hw₁_eval
    have hF'_ker : vectorSpan ℝ (F' : Set W) ≤ LinearMap.ker ℓbarA := by
      rw [vectorSpan_le_ker_iff]
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨va, hva, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨vb, hvb, rfl⟩
      have hvaBA : va ∈ B.1 \ A.1 :=
        Finset.mem_sdiff.mpr ⟨F.2.2 (Finset.mem_sdiff.mp hva).1, (Finset.mem_sdiff.mp hva).2⟩
      have hvbBA : vb ∈ B.1 \ A.1 :=
        Finset.mem_sdiff.mpr ⟨F.2.2 (Finset.mem_sdiff.mp hvb).1, (Finset.mem_sdiff.mp hvb).2⟩
      rw [hℓbarA_π va hvaBA, hℓbarA_π vb hvbBA]
    have hdisj : Disjoint (vectorSpan ℝ (F' : Set W)) (ℝ ∙ w₁) := by
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      rcases Submodule.mem_span_singleton.mp hx2 with ⟨r, rfl⟩
      have h0 : ℓbarA (r • w₁) = 0 := hF'_ker hx1
      rw [map_smul, hw₁_eval, smul_eq_mul] at h0
      have hr : r = 0 := by linarith
      simp [hr]
    have hmap_eq : K.map q = vectorSpan ℝ (F' : Set W) ⊔ (ℝ ∙ w₁) := by
      apply le_antisymm
      · rw [Submodule.map_le_iff_le_comap]
        have hKeq : K = Submodule.span ℝ ((· -ᵥ x₀) '' (F.1.1 : Set V)) :=
          vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr (F.2.1 hx₀))
        rw [hKeq, Submodule.span_le]
        rintro _ ⟨v, hvF, rfl⟩
        change q (v - x₀) ∈ vectorSpan ℝ (F' : Set W) ⊔ (ℝ ∙ w₁)
        by_cases hvA : v ∈ A.1
        · have hvx : v - x₀ ∈ U :=
            vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hvA) (Finset.mem_coe.mpr hx₀)
          have hq0 : q (v - x₀) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hvx
          rw [hq0]
          exact Submodule.zero_mem _
        · have hvBA : v ∈ B.1 \ A.1 := Finset.mem_sdiff.mpr ⟨F.2.2 hvF, hvA⟩
          have hdp := hpos v hvBA
          have hne : cA - ℓA v ≠ 0 := ne_of_gt hdp
          have hq : q (v - x₀) = (cA - ℓA v) • ((π v - w₁) + w₁) := by
            simp only [sub_add_cancel, π, smul_smul, mul_inv_cancel₀ hne, one_smul]
          rw [hq]
          refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
          · apply Submodule.mem_sup_left
            exact vsub_mem_vectorSpan ℝ
              (Finset.mem_coe.mpr (mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hvF, hvA⟩)))
              (Finset.mem_coe.mpr (mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hv₁F, hv₁A⟩)))
          · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w₁)
      · refine sup_le ?_ ?_
        · rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨a, ha, b, hb, rfl⟩
          rcases Finset.mem_image.mp ha with ⟨va, hva, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨vb, hvb, rfl⟩
          have hvaF := (Finset.mem_sdiff.mp hva).1
          have hvbF := (Finset.mem_sdiff.mp hvb).1
          have h1 : π va ∈ K.map q := by
            refine Submodule.smul_mem _ _ ⟨va - x₀, ?_, rfl⟩
            exact vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hvaF)
              (Finset.mem_coe.mpr (F.2.1 hx₀))
          have h2 : π vb ∈ K.map q := by
            refine Submodule.smul_mem _ _ ⟨vb - x₀, ?_, rfl⟩
            exact vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hvbF)
              (Finset.mem_coe.mpr (F.2.1 hx₀))
          exact Submodule.sub_mem _ h1 h2
        · rw [Submodule.span_singleton_le_iff_mem]
          refine Submodule.smul_mem _ _ ⟨v₁ - x₀, ?_, rfl⟩
          exact vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hv₁F)
            (Finset.mem_coe.mpr (F.2.1 hx₀))
    have hsup_dim : Module.finrank ℝ (K.map q) = faceDim F' + 1 := by
      rw [hmap_eq]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ (F' : Set W)) (ℝ ∙ w₁)
      rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hw₁_ne] at hadd
      exact hadd
    change Module.finrank ℝ K + 1 = Module.finrank ℝ U + 1 + (faceDim F' + 1)
    omega

end FiniteDim
end Faces

/-! ### Part 3: Euler–Poincaré formula for `Faces S` via hyperplane sweep -/

section EulerPoincare

/-- Every face `F` of a finite point set `S` in `Fin n → ℝ` lies in the convex hull of its
extreme vertices `F ∩ S₀`, where `S₀ = {v ∈ S | IsFace S {v}}`. -/
lemma face_subset_convexHull_vertices {n : ℕ} (S : Finset (Fin n → ℝ)) :
    let S₀ := S.filter (fun v => IsFace S {v})
    ∀ F : Finset (Fin n → ℝ), IsFace S F →
      (F : Set (Fin n → ℝ)) ⊆ convexHull ℝ ((F ∩ S₀ : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
  intro S₀ F hF u hu
  by_contra hu_not
  set K : Set (Fin n → ℝ) := convexHull ℝ ((F ∩ S₀ : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hK_closed : IsClosed K := ((F ∩ S₀).finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨f, t, hft_u, hft_K⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hu_not
  -- Flip sign so `ℓ = -f` has `ℓ < -t` on `K` and `ℓ u > -t`
  set ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ := -f.toLinearMap
  have hFne : F.Nonempty := ⟨u, hu⟩
  set M := F.sup' hFne ℓ
  have hM_gt : -t < M := by
    have hle : ℓ u ≤ M := le_sup' ℓ hu
    have hlu : -t < ℓ u := by
      change -t < -f u
      linarith
    linarith
  set H := F.filter (fun v => ℓ v = M)
  have hHF : IsFace F H := Or.inr ⟨ℓ, M, fun v hv => le_sup' ℓ hv, rfl⟩
  have hHS : IsFace S H := isFace_trans hF hHF
  have hHne : H.Nonempty := by
    obtain ⟨w, hwF, hwM⟩ := exists_mem_eq_sup' hFne ℓ
    exact ⟨w, Finset.mem_filter.mpr ⟨hwF, hwM.symm⟩⟩
  have hH_disj : ∀ v ∈ H, v ∉ S₀ := by
    intro v hvH hvS₀
    have hvF : v ∈ F := (Finset.mem_filter.mp hvH).1
    have hvK : v ∈ K := subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hvF, hvS₀⟩))
    have hfv : t < f v := hft_K v hvK
    have hlv : ℓ v = M := (Finset.mem_filter.mp hvH).2
    have : ℓ v = -f v := rfl
    linarith
  -- Take a minimum-cardinality nonempty face `G ⊆ H`
  set cand := (facesFinset S).filter (fun G => G.Nonempty ∧ G ⊆ H)
  have hcand_ne : cand.Nonempty :=
    ⟨H, Finset.mem_filter.mpr ⟨mem_facesFinset.mpr hHS, hHne, Subset.rfl⟩⟩
  obtain ⟨G, hGcand, hGmin⟩ := Finset.exists_min_image cand Finset.card hcand_ne
  have hGS : IsFace S G := mem_facesFinset.mp (Finset.mem_filter.mp hGcand).1
  have hGne : G.Nonempty := (Finset.mem_filter.mp hGcand).2.1
  have hGH : G ⊆ H := (Finset.mem_filter.mp hGcand).2.2
  rcases hGne with ⟨w₀, hw₀⟩
  have hG_sing : G = {w₀} := by
    ext v
    simp only [Finset.mem_singleton]
    constructor
    · intro hv
      by_contra hne
      obtain ⟨ψ, hψ⟩ := exists_linear_ne_zero (sub_ne_zero.mpr hne)
      set c := G.sup' ⟨w₀, hw₀⟩ ψ
      set G' := G.filter (fun x => ψ x = c)
      have hG'G : IsFace G G' := Or.inr ⟨ψ, c, fun x hx => le_sup' ψ hx, rfl⟩
      have hG'S : IsFace S G' := isFace_trans hGS hG'G
      have hG'ne : G'.Nonempty := by
        obtain ⟨z, hzG, hzc⟩ := exists_mem_eq_sup' ⟨w₀, hw₀⟩ ψ
        exact ⟨z, Finset.mem_filter.mpr ⟨hzG, hzc.symm⟩⟩
      have hG'sub : G' ⊆ G := filter_subset _ _
      have hG'lt : G' ⊂ G := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hG'sub, ?_⟩
        intro heq
        have hv1 : v ∈ G' := heq ▸ hv
        have hw1 : w₀ ∈ G' := heq ▸ hw₀
        have hv' : ψ v = c := (Finset.mem_filter.mp hv1).2
        have hw' : ψ w₀ = c := (Finset.mem_filter.mp hw1).2
        have : ψ (v - w₀) = 0 := by rw [map_sub, hv', hw', sub_self]
        linarith
      have hG'cand : G' ∈ cand :=
        Finset.mem_filter.mpr ⟨mem_facesFinset.mpr hG'S, hG'ne, Finset.Subset.trans hG'sub hGH⟩
      have hcard_le := hGmin G' hG'cand
      have hcard_lt := Finset.card_lt_card hG'lt
      omega
    · rintro rfl; exact hw₀
  rw [hG_sing] at hGS
  have hw₀S : w₀ ∈ S := isFace_subset hGS (Finset.mem_singleton_self w₀)
  have hw₀S₀ : w₀ ∈ S₀ := Finset.mem_filter.mpr ⟨hw₀S, hGS⟩
  exact hH_disj w₀ (hGH hw₀) hw₀S₀

/-- Reducing `S` to its extreme vertices `S₀` preserves the Euler sum and `faceDim`. -/
lemma vertex_reduction_euler {n : ℕ} (S : Finset (Fin n → ℝ)) :
    let S₀ := S.filter (fun v => IsFace S {v})
    (∀ v ∈ S₀, IsFace S₀ {v}) ∧
    faceDim S₀ = faceDim S ∧
    ∑ F ∈ (facesFinset S).erase ∅, (-1 : ℤ) ^ faceDim F =
      ∑ F ∈ (facesFinset S₀).erase ∅, (-1 : ℤ) ^ faceDim F := by
  intro S₀
  have hS₀_sub : S₀ ⊆ S := filter_subset _ _
  have hvert : ∀ v ∈ S₀, IsFace S₀ {v} := by
    intro v hv
    exact isFace_of_subset (Finset.mem_filter.mp hv).2 (singleton_subset_iff.mpr hv) hS₀_sub
  have hconv := face_subset_convexHull_vertices S
  have hdim_eq : ∀ F, IsFace S F → faceDim (F ∩ S₀) = faceDim F := by
    intro F hF
    unfold faceDim
    have hspan : vectorSpan ℝ ((F ∩ S₀ : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) =
        vectorSpan ℝ (F : Set (Fin n → ℝ)) := by
      apply le_antisymm
      · exact vectorSpan_mono ℝ (Finset.coe_subset.mpr inter_subset_left)
      · calc vectorSpan ℝ (F : Set (Fin n → ℝ))
            ≤ vectorSpan ℝ (convexHull ℝ ((F ∩ S₀ : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))) :=
              vectorSpan_mono ℝ (hconv F hF)
          _ = vectorSpan ℝ ((F ∩ S₀ : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
              vectorSpan_convexHull_eq _
    rw [hspan]
  have hdimS : faceDim S₀ = faceDim S := by
    have h := hdim_eq S (isFace_self S)
    rwa [Finset.inter_eq_right.mpr hS₀_sub] at h
  refine ⟨hvert, hdimS, ?_⟩
  refine Finset.sum_nbij (fun F => F ∩ S₀) ?_ ?_ ?_ ?_
  · intro F hF
    rw [Finset.mem_erase, mem_facesFinset] at hF ⊢
    have hFne : F.Nonempty := nonempty_iff_ne_empty.mpr hF.1
    have hF0ne : (F ∩ S₀).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      rcases hFne with ⟨u, hu⟩
      have huK := hconv F hF.2 hu
      rw [h0, Finset.coe_empty, convexHull_empty] at huK
      exact huK
    refine ⟨hF0ne.ne_empty, ?_⟩
    rcases hF.2 with hcontra | ⟨ℓ, c, hℓ, hFeq⟩
    · exact absurd hcontra hF.1
    refine Or.inr ⟨ℓ, c, fun v hv => hℓ v (hS₀_sub hv), ?_⟩
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, hFeq]
    tauto
  · intro F₁ hF₁ F₂ hF₂ heq
    rw [Finset.mem_coe, Finset.mem_erase, mem_facesFinset] at hF₁ hF₂
    have hsub : ∀ A B, IsFace S A → IsFace S B → A ≠ ∅ → A ∩ S₀ = B ∩ S₀ → B ⊆ A := by
      intro A B hA hB hAne hAB v hvB
      rcases hA with hcontra | ⟨ℓ, c, hℓ, hAeq⟩
      · exact absurd hcontra hAne
      have hv_conv : v ∈ convexHull ℝ ((B ∩ S₀ : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
        hconv B hB hvB
      rw [← hAB] at hv_conv
      have hℓeq : ∀ w ∈ A ∩ S₀, ℓ w = c := by
        intro w hw
        have hwA : w ∈ S.filter (fun u => ℓ u = c) := hAeq ▸ (Finset.mem_inter.mp hw).1
        exact (Finset.mem_filter.mp hwA).2
      have hvc : ℓ v = c := linearMap_eq_on_convexHull hℓeq hv_conv
      exact hAeq ▸ Finset.mem_filter.mpr ⟨isFace_subset hB hvB, hvc⟩
    exact Finset.Subset.antisymm (hsub F₂ F₁ hF₂.2 hF₁.2 hF₂.1 heq.symm)
      (hsub F₁ F₂ hF₁.2 hF₂.2 hF₁.1 heq)
  · intro G hG
    rw [Finset.mem_coe, Finset.mem_erase, mem_facesFinset] at hG
    rcases hG.2 with hcontra | ⟨ℓ, c, hℓ, hGeq⟩
    · exact absurd hcontra hG.1
    have hℓS : ∀ v ∈ S, ℓ v ≤ c := by
      intro v hv
      have hv' : v ∈ convexHull ℝ ((S ∩ S₀ : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
        hconv S (isFace_self S) hv
      rw [Finset.inter_eq_right.mpr hS₀_sub] at hv'
      exact linearMap_le_on_convexHull hℓ hv'
    set F := S.filter (fun v => ℓ v = c)
    have hFS : IsFace S F := Or.inr ⟨ℓ, c, hℓS, rfl⟩
    have hFG : F ∩ S₀ = G := by
      ext v
      simp only [F, Finset.mem_inter, Finset.mem_filter, hGeq]
      exact ⟨fun ⟨⟨_, hvc⟩, hv0⟩ => ⟨hv0, hvc⟩, fun ⟨hv0, hvc⟩ => ⟨⟨hS₀_sub hv0, hvc⟩, hv0⟩⟩
    have hFne : F ≠ ∅ := by
      intro h0
      rw [h0, Finset.empty_inter] at hFG
      exact hG.1 hFG.symm
    exact ⟨F, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hFne, mem_facesFinset.mpr hFS⟩), hFG⟩
  · intro F hF
    rw [Finset.mem_erase, mem_facesFinset] at hF
    rw [hdim_eq F hF.2]

/-- Existence of a linear functional injective on a finite subset of `Fin n → ℝ`. -/
lemma exists_inj_functional {n : ℕ} (S : Finset (Fin n → ℝ)) :
    ∃ φ : (Fin n → ℝ) →ₗ[ℝ] ℝ, Set.InjOn φ (S : Set (Fin n → ℝ)) := by
  let polyOf : (Fin n → ℝ) × (Fin n → ℝ) → Polynomial ℝ := fun uv =>
    ∑ i : Fin n, Polynomial.C (uv.1 i - uv.2 i) * Polynomial.X ^ (i : ℕ)
  let badPairs := (S ×ˢ S).filter (fun uv => uv.1 ≠ uv.2)
  let badRoots : Finset ℝ := badPairs.biUnion (fun uv => (polyOf uv).roots.toFinset)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset badRoots
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ i : Fin n, c ^ (i : ℕ) * v i
      map_add' := fun u v => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  refine ⟨φ, ?_⟩
  intro u hu v hv heq
  by_contra huv
  have hpair : (u, v) ∈ badPairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩
  have hne : polyOf (u, v) ≠ 0 := by
    intro h0
    apply huv
    ext i
    have hcoeff : (polyOf (u, v)).coeff (i : ℕ) = 0 := by rw [h0, Polynomial.coeff_zero]
    simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at hcoeff
    have hsimp : ∑ j : Fin n, (u j - v j) * (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) =
        u i - v i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
        simp [this]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsimp] at hcoeff
    linarith
  have heval : Polynomial.eval c (polyOf (u, v)) = 0 := by
    simp only [polyOf, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have h0 : φ u - φ v = 0 := sub_eq_zero.mpr heq
    change (∑ i : Fin n, c ^ (i : ℕ) * u i) - (∑ i : Fin n, c ^ (i : ℕ) * v i) = 0 at h0
    rw [← Finset.sum_sub_distrib] at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hcroot : c ∈ (polyOf (u, v)).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact heval
  exact hc (Finset.mem_biUnion.mpr ⟨(u, v), hpair, hcroot⟩)

section Slice

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]

/-- Intersection point of segment `[x, y]` with hyperplane `{z | φ z = t}`. -/
noncomputable def segPt (φ : V →ₗ[ℝ] ℝ) (t : ℝ) (x y : V) : V :=
  ((t - φ y) / (φ x - φ y)) • x + ((φ x - t) / (φ x - φ y)) • y

/-- Finite generating set for the hyperplane slice `convexHull ℝ F ∩ {z | φ z = t}`. -/
noncomputable def sliceSet (φ : V →ₗ[ℝ] ℝ) (F : Finset V) (t : ℝ) : Finset V :=
  F.filter (fun v => φ v = t) ∪
    ((F.filter (fun x => t < φ x)) ×ˢ (F.filter (fun y => φ y < t))).image
      (fun xy => segPt φ t xy.1 xy.2)

lemma segPt_mem_sliceSet {φ : V →ₗ[ℝ] ℝ} {F : Finset V} {t : ℝ} {x y : V}
    (hx : x ∈ F) (hy : y ∈ F) (hxt : t < φ x) (hyt : φ y < t) :
    segPt φ t x y ∈ sliceSet φ F t :=
  Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(x, y), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx, hxt⟩,
      Finset.mem_filter.mpr ⟨hy, hyt⟩⟩, rfl⟩)

lemma segPt_phi {φ : V →ₗ[ℝ] ℝ} {t : ℝ} {x y : V} (hxy : φ x ≠ φ y) :
    φ (segPt φ t x y) = t := by
  simp only [segPt, map_add, map_smul, smul_eq_mul]
  have hne : φ x - φ y ≠ 0 := sub_ne_zero.mpr hxy
  field_simp
  ring

lemma segPt_mem_convexHull {φ : V →ₗ[ℝ] ℝ} {t : ℝ} {F : Finset V} {x y : V}
    (hx : x ∈ F) (hy : y ∈ F) (hxt : t < φ x) (hyt : φ y < t) :
    segPt φ t x y ∈ convexHull ℝ (F : Set V) := by
  have hdiff : 0 < φ x - φ y := by linarith
  have ha : 0 ≤ (t - φ y) / (φ x - φ y) := div_nonneg (by linarith) (le_of_lt hdiff)
  have hb : 0 ≤ (φ x - t) / (φ x - φ y) := div_nonneg (by linarith) (le_of_lt hdiff)
  have hab : (t - φ y) / (φ x - φ y) + (φ x - t) / (φ x - φ y) = 1 := by
    field_simp; ring
  exact convex_convexHull ℝ (F : Set V)
    (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx))
    (subset_convexHull ℝ _ (Finset.mem_coe.mpr hy)) ha hb hab

lemma sliceSet_phi_eq {φ : V →ₗ[ℝ] ℝ} {F : Finset V} {t : ℝ} {p : V}
    (hp : p ∈ sliceSet φ F t) : φ p = t := by
  rcases Finset.mem_union.mp hp with hp0 | hp1
  · exact (Finset.mem_filter.mp hp0).2
  · rcases Finset.mem_image.mp hp1 with ⟨⟨x, y⟩, hxy, rfl⟩
    have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).1).2
    have hy := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).2
    exact segPt_phi (by linarith)

lemma sliceSet_subset_convexHull {φ : V →ₗ[ℝ] ℝ} {F : Finset V} {t : ℝ} :
    (sliceSet φ F t : Set V) ⊆ convexHull ℝ (F : Set V) := by
  intro p hp
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hp0 | hp1
  · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hp0).1)
  · rcases Finset.mem_image.mp hp1 with ⟨⟨x, y⟩, hxy, rfl⟩
    have hx := Finset.mem_filter.mp (Finset.mem_product.mp hxy).1
    have hy := Finset.mem_filter.mp (Finset.mem_product.mp hxy).2
    exact segPt_mem_convexHull hx.1 hy.1 hx.2 hy.2

/-- Exact slice identity: `convexHull ℝ F ∩ {z | φ z = t} = convexHull ℝ (sliceSet φ F t)`. -/
lemma convexHull_sliceSet_eq (φ : V →ₗ[ℝ] ℝ) (F : Finset V) (t : ℝ) :
    convexHull ℝ (sliceSet φ F t : Set V) = convexHull ℝ (F : Set V) ∩ {z : V | φ z = t} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · intro p hp
      exact ⟨sliceSet_subset_convexHull hp, sliceSet_phi_eq (Finset.mem_coe.mp hp)⟩
    · refine (convex_convexHull ℝ (F : Set V)).inter ?_
      intro x hx y hy a b _ _ hab
      change φ (a • x + b • y) = t
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy]
      calc a * t + b * t = (a + b) * t := by ring
        _ = t := by rw [hab, one_mul]
  · rintro p ⟨hp_hull, hp_phi⟩
    change φ p = t at hp_phi
    rcases mem_convexHull_iff_sum.mp hp_hull with ⟨w, hw, hsum, rfl⟩
    set Feq := F.filter (fun v => φ v = t)
    set Fgt := F.filter (fun v => t < φ v)
    set Flt := F.filter (fun v => φ v < t)
    have hF_part : F = Feq ∪ (Fgt ∪ Flt) := by
      ext v
      simp only [Feq, Fgt, Flt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hv
        rcases lt_trichotomy (φ v) t with hlt | heq | hgt
        · exact Or.inr (Or.inr ⟨hv, hlt⟩)
        · exact Or.inl ⟨hv, heq⟩
        · exact Or.inr (Or.inl ⟨hv, hgt⟩)
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hd1 : Disjoint Feq (Fgt ∪ Flt) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := (Finset.mem_filter.mp hv1).2
      rcases Finset.mem_union.mp hv2 with h2 | h3
      · linarith [(Finset.mem_filter.mp h2).2]
      · linarith [(Finset.mem_filter.mp h3).2]
    have hd2 : Disjoint Fgt Flt := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      linarith [(Finset.mem_filter.mp hv1).2, (Finset.mem_filter.mp hv2).2]
    have hpart_real : ∀ (g : V → ℝ),
        ∑ v ∈ F, g v = ∑ v ∈ Feq, g v + ∑ x ∈ Fgt, g x + ∑ y ∈ Flt, g y := by
      intro g
      conv_lhs => rw [hF_part]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
    have hpart_vec : ∀ (g : V → V),
        ∑ v ∈ F, g v = ∑ v ∈ Feq, g v + ∑ x ∈ Fgt, g x + ∑ y ∈ Flt, g y := by
      intro g
      conv_lhs => rw [hF_part]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
    set Dgt := ∑ x ∈ Fgt, w x * (φ x - t)
    set Dlt := ∑ y ∈ Flt, w y * (t - φ y)
    have hD_eq : Dgt = Dlt := by
      have h0 : ∑ v ∈ F, w v * (φ v - t) = 0 := by
        have hlin : ∑ v ∈ F, w v * φ v = t := by
          have := hp_phi
          rw [map_sum] at this
          simpa [map_smul, smul_eq_mul] using this
        calc ∑ v ∈ F, w v * (φ v - t)
            = ∑ v ∈ F, (w v * φ v - w v * t) := Finset.sum_congr rfl fun v _ => by ring
          _ = (∑ v ∈ F, w v * φ v) - (∑ v ∈ F, w v) * t := by
              rw [Finset.sum_sub_distrib, Finset.sum_mul]
          _ = t - 1 * t := by rw [hlin, hsum]
          _ = 0 := by ring
      rw [hpart_real] at h0
      have hFeq0 : ∑ v ∈ Feq, w v * (φ v - t) = 0 :=
        Finset.sum_eq_zero fun v hv => by rw [(Finset.mem_filter.mp hv).2, sub_self, mul_zero]
      have hFlt_neg : ∑ y ∈ Flt, w y * (φ y - t) = -Dlt := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hFeq0, zero_add, hFlt_neg] at h0
      linarith
    have hDgt_nn : 0 ≤ Dgt := Finset.sum_nonneg fun x hx =>
      mul_nonneg (hw x (Finset.mem_filter.mp hx).1) (by linarith [(Finset.mem_filter.mp hx).2])
    by_cases hD0 : Dgt = 0
    · have hw_gt : ∀ x ∈ Fgt, w x = 0 := by
        intro x hx
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun u hu =>
          mul_nonneg (hw u (Finset.mem_filter.mp hu).1)
            (by linarith [(Finset.mem_filter.mp hu).2]))).mp hD0 x hx
        have hpos : φ x - t ≠ 0 := by linarith [(Finset.mem_filter.mp hx).2]
        exact (mul_eq_zero.mp hterm).resolve_right hpos
      have hw_lt : ∀ y ∈ Flt, w y = 0 := by
        intro y hy
        have hDlt0 : Dlt = 0 := hD_eq.symm.trans hD0
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun u hu =>
          mul_nonneg (hw u (Finset.mem_filter.mp hu).1)
            (by linarith [(Finset.mem_filter.mp hu).2]))).mp hDlt0 y hy
        have hpos : t - φ y ≠ 0 := by linarith [(Finset.mem_filter.mp hy).2]
        exact (mul_eq_zero.mp hterm).resolve_right hpos
      have hsum_eq : ∑ v ∈ Feq, w v = 1 := by
        rw [hpart_real] at hsum
        rw [Finset.sum_eq_zero hw_gt, Finset.sum_eq_zero hw_lt, add_zero, add_zero] at hsum
        exact hsum
      have hp_eq : ∑ v ∈ F, w v • v = ∑ v ∈ Feq, w v • v := by
        rw [hpart_vec]
        have h1 : ∑ x ∈ Fgt, w x • x = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [hw_gt x hx, zero_smul]
        have h2 : ∑ y ∈ Flt, w y • y = 0 :=
          Finset.sum_eq_zero fun y hy => by rw [hw_lt y hy, zero_smul]
        rw [h1, h2, add_zero, add_zero]
      rw [hp_eq]
      exact (convex_convexHull ℝ (sliceSet φ F t : Set V)).sum_mem
        (fun v hv => hw v (Finset.mem_filter.mp hv).1) hsum_eq
        (fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ hv)))
    · have hDpos : 0 < Dgt := lt_of_le_of_ne hDgt_nn (Ne.symm hD0)
      -- Index set `Finset.disjSum Feq (Fgt ×ˢ Flt)` via `Sum V (V × V)`
      let idx : Finset (Sum V (V × V)) := Feq.disjSum (Fgt ×ˢ Flt)
      let wt : Sum V (V × V) → ℝ := fun
        | Sum.inl v => w v
        | Sum.inr xy => w xy.1 * w xy.2 * (φ xy.1 - φ xy.2) / Dgt
      let pt : Sum V (V × V) → V := fun
        | Sum.inl v => v
        | Sum.inr xy => segPt φ t xy.1 xy.2
      have hwt_nn : ∀ i ∈ idx, 0 ≤ wt i := by
        intro i hi
        rcases i with v | ⟨x, y⟩
        · have hv : v ∈ Feq := Finset.inl_mem_disjSum.mp hi
          exact hw v (Finset.mem_filter.mp hv).1
        · have hxy : (x, y) ∈ Fgt ×ˢ Flt := Finset.inr_mem_disjSum.mp hi
          have hx := Finset.mem_filter.mp (Finset.mem_product.mp hxy).1
          have hy := Finset.mem_filter.mp (Finset.mem_product.mp hxy).2
          exact div_nonneg
            (mul_nonneg (mul_nonneg (hw x hx.1) (hw y hy.1)) (by linarith [hx.2, hy.2]))
            (le_of_lt hDpos)
      have hwt_sum : ∑ i ∈ idx, wt i = 1 := by
        rw [Finset.sum_disjSum]
        have hpair : ∑ xy ∈ Fgt ×ˢ Flt, wt (Sum.inr xy) =
            (∑ x ∈ Fgt, w x) + (∑ y ∈ Flt, w y) := by
          rw [Finset.sum_product]
          have hstep : ∀ x ∈ Fgt,
              ∑ y ∈ Flt, w x * w y * (φ x - φ y) / Dgt =
                w x * (φ x - t) / Dgt * (∑ y ∈ Flt, w y) + w x * (Dlt / Dgt) := by
            intro x _
            calc ∑ y ∈ Flt, w x * w y * (φ x - φ y) / Dgt
                = ∑ y ∈ Flt, (w x * (φ x - t) / Dgt * w y + w x / Dgt * (w y * (t - φ y))) :=
                  Finset.sum_congr rfl fun y _ => by ring
              _ = w x * (φ x - t) / Dgt * (∑ y ∈ Flt, w y) + w x / Dgt * Dlt := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              _ = w x * (φ x - t) / Dgt * (∑ y ∈ Flt, w y) + w x * (Dlt / Dgt) := by ring
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.sum_mul, ← Finset.sum_div, ← hD_eq]
          change (Dgt / Dgt) * (∑ y ∈ Flt, w y) + (∑ x ∈ Fgt, w x) * (Dgt / Dgt) =
            (∑ x ∈ Fgt, w x) + (∑ y ∈ Flt, w y)
          rw [div_self (ne_of_gt hDpos), one_mul, mul_one, add_comm]
        rw [hpair, ← add_assoc]
        change (∑ x ∈ Feq, w x) + (∑ x ∈ Fgt, w x) + (∑ y ∈ Flt, w y) = 1
        rw [← hpart_real w]
        exact hsum
      have hpt_sum : ∑ i ∈ idx, wt i • pt i = ∑ v ∈ F, w v • v := by
        rw [Finset.sum_disjSum, hpart_vec (fun v => w v • v)]
        have hpair : ∑ xy ∈ Fgt ×ˢ Flt, wt (Sum.inr xy) • pt (Sum.inr xy) =
            (∑ x ∈ Fgt, w x • x) + (∑ y ∈ Flt, w y • y) := by
          rw [Finset.sum_product]
          have hterm : ∀ x ∈ Fgt, ∀ y ∈ Flt,
              wt (Sum.inr (x, y)) • pt (Sum.inr (x, y)) =
                ((w x * (w y * (t - φ y)) / Dgt) • x) + ((w y * (w x * (φ x - t)) / Dgt) • y) := by
            intro x hx y hy
            have hne : φ x - φ y ≠ 0 := by
              linarith [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
            simp only [wt, pt, segPt, smul_add, smul_smul]
            congr 1
            · congr 1; field_simp
            · congr 1; field_simp
          calc ∑ x ∈ Fgt, ∑ y ∈ Flt, wt (Sum.inr (x, y)) • pt (Sum.inr (x, y))
              = ∑ x ∈ Fgt, ∑ y ∈ Flt,
                  (((w x * (w y * (t - φ y)) / Dgt) • x) + ((w y * (w x * (φ x - t)) / Dgt) • y)) :=
                Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy
            _ = (∑ x ∈ Fgt, ∑ y ∈ Flt, (w x * (w y * (t - φ y)) / Dgt) • x) +
                (∑ x ∈ Fgt, ∑ y ∈ Flt, (w y * (w x * (φ x - t)) / Dgt) • y) := by
                simp only [Finset.sum_add_distrib]
            _ = (∑ x ∈ Fgt, w x • x) + (∑ y ∈ Flt, w y • y) := by
                congr 1
                · refine Finset.sum_congr rfl fun x _ => ?_
                  rw [← Finset.sum_smul]
                  congr 1
                  calc ∑ y ∈ Flt, w x * (w y * (t - φ y)) / Dgt
                      = w x * Dlt / Dgt := by rw [← Finset.sum_div, ← Finset.mul_sum]
                    _ = w x := by rw [← hD_eq, mul_div_cancel_right₀ _ (ne_of_gt hDpos)]
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  rw [← Finset.sum_smul]
                  congr 1
                  calc ∑ x ∈ Fgt, w y * (w x * (φ x - t)) / Dgt
                      = w y * Dgt / Dgt := by rw [← Finset.sum_div, ← Finset.mul_sum]
                    _ = w y := mul_div_cancel_right₀ _ (ne_of_gt hDpos)
        rw [hpair, add_assoc]
      have hpt_mem : ∀ i ∈ idx, pt i ∈ convexHull ℝ (sliceSet φ F t : Set V) := by
        intro i hi
        rcases i with v | ⟨x, y⟩
        · have hv : v ∈ Feq := Finset.inl_mem_disjSum.mp hi
          exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ hv))
        · have hxy : (x, y) ∈ Fgt ×ˢ Flt := Finset.inr_mem_disjSum.mp hi
          exact subset_convexHull ℝ _
            (Finset.mem_coe.mpr (Finset.mem_union_right _ (mem_image_of_mem _ hxy)))
      rw [← hpt_sum]
      exact (convex_convexHull ℝ (sliceSet φ F t : Set V)).sum_mem hwt_nn hwt_sum hpt_mem

lemma sliceSet_face_filter {φ : V →ₗ[ℝ] ℝ} {S₀ F : Finset V} {t : ℝ}
    {ℓ : V →ₗ[ℝ] ℝ} {c : ℝ} (hℓ : ∀ v ∈ S₀, ℓ v ≤ c) (hFeq : F = S₀.filter (fun v => ℓ v = c)) :
    (∀ p ∈ sliceSet φ S₀ t, ℓ p ≤ c) ∧
    sliceSet φ F t = (sliceSet φ S₀ t).filter (fun p => ℓ p = c) := by
  have hle : ∀ p ∈ sliceSet φ S₀ t, ℓ p ≤ c := fun p hp =>
    linearMap_le_on_convexHull hℓ (sliceSet_subset_convexHull (Finset.mem_coe.mpr hp))
  refine ⟨hle, ?_⟩
  ext p
  simp only [Finset.mem_filter]
  constructor
  · intro hp
    have hFsub : F ⊆ S₀ := hFeq ▸ filter_subset _ _
    have hpS : p ∈ sliceSet φ S₀ t := by
      rcases Finset.mem_union.mp hp with h0 | h1
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hFsub (Finset.mem_filter.mp h0).1, (Finset.mem_filter.mp h0).2⟩)
      · rcases Finset.mem_image.mp h1 with ⟨⟨x, y⟩, hxy, rfl⟩
        have hx := Finset.mem_filter.mp (Finset.mem_product.mp hxy).1
        have hy := Finset.mem_filter.mp (Finset.mem_product.mp hxy).2
        exact Finset.mem_union_right _ (mem_image_of_mem _ (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hFsub hx.1, hx.2⟩, Finset.mem_filter.mpr ⟨hFsub hy.1, hy.2⟩⟩))
    have hp_hull : p ∈ convexHull ℝ (F : Set V) := sliceSet_subset_convexHull (Finset.mem_coe.mpr hp)
    have hℓF : ∀ v ∈ F, ℓ v = c := by
      intro v hv
      have hv' : v ∈ S₀.filter (fun u => ℓ u = c) := hFeq ▸ hv
      exact (Finset.mem_filter.mp hv').2
    exact ⟨hpS, linearMap_eq_on_convexHull hℓF hp_hull⟩
  · rintro ⟨hpS, hpc⟩
    rcases Finset.mem_union.mp hpS with h0 | h1
    · have hp' := Finset.mem_filter.mp h0
      exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hFeq ▸ Finset.mem_filter.mpr ⟨hp'.1, hpc⟩, hp'.2⟩)
    · rcases Finset.mem_image.mp h1 with ⟨⟨x, y⟩, hxy, rfl⟩
      have hx := Finset.mem_filter.mp (Finset.mem_product.mp hxy).1
      have hy := Finset.mem_filter.mp (Finset.mem_product.mp hxy).2
      have hdiff : 0 < φ x - φ y := by linarith [hx.2, hy.2]
      have ha : 0 < (t - φ y) / (φ x - φ y) := div_pos (by linarith [hy.2]) hdiff
      have hb : 0 < (φ x - t) / (φ x - φ y) := div_pos (by linarith [hx.2]) hdiff
      have hab : (t - φ y) / (φ x - φ y) + (φ x - t) / (φ x - φ y) = 1 := by field_simp; ring
      simp only [segPt, map_add, map_smul, smul_eq_mul] at hpc
      have hℓx := hℓ x hx.1
      have hℓy := hℓ y hy.1
      have hzero_comb :
          (t - φ y) / (φ x - φ y) * (c - ℓ x) + (φ x - t) / (φ x - φ y) * (c - ℓ y) = 0 := by
        linear_combination -hpc + c * hab
      have hx_eq : ℓ x = c := by nlinarith
      have hy_eq : ℓ y = c := by nlinarith
      exact Finset.mem_union_right _ (mem_image_of_mem _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hFeq ▸ Finset.mem_filter.mpr ⟨hx.1, hx_eq⟩, hx.2⟩,
         Finset.mem_filter.mpr ⟨hFeq ▸ Finset.mem_filter.mpr ⟨hy.1, hy_eq⟩, hy.2⟩⟩))

lemma strict_interior_witness {φ : V →ₗ[ℝ] ℝ} {F : Finset V} {t : ℝ}
    (hgt : ∃ x ∈ F, t < φ x) (hlt : ∃ y ∈ F, φ y < t) :
    ∃ w : V → ℝ, (∀ v ∈ F, 0 < w v) ∧ ∑ v ∈ F, w v = 1 ∧ φ (∑ v ∈ F, w v • v) = t := by
  rcases hgt with ⟨x, hxF, hxt⟩
  rcases hlt with ⟨y, hyF, hyt⟩
  have hcard_pos : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hxF⟩
  set a : V := ∑ v ∈ F, (F.card : ℝ)⁻¹ • v
  rcases lt_trichotomy (φ a) t with hlt_a | heq_a | hgt_a
  · set lam := (t - φ a) / (φ x - φ a)
    have hden : 0 < φ x - φ a := by linarith
    have hlam0 : 0 < lam := div_pos (by linarith) hden
    have hlam1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
    let w : V → ℝ := fun v => (1 - lam) * (F.card : ℝ)⁻¹ + if v = x then lam else 0
    refine ⟨w, ?_, ?_, ?_⟩
    · intro v _
      dsimp [w]
      have h1 : 0 < (1 - lam) * (F.card : ℝ)⁻¹ := mul_pos (by linarith) (inv_pos.mpr hcard_pos)
      split_ifs <;> linarith
    · simp only [w, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq', hxF, ↓reduceIte]
      have hne : (F.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
      field_simp; ring
    · have hsum_v : ∑ v ∈ F, w v • v = (1 - lam) • a + lam • x := by
        simp only [w, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq', hxF, ↓reduceIte, a, Finset.smul_sum, smul_smul]
      rw [hsum_v, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp [lam]
      field_simp; ring
  · refine ⟨fun _ => (F.card : ℝ)⁻¹, fun _ _ => inv_pos.mpr hcard_pos, ?_, heq_a⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hcard_pos)]
  · set lam := (φ a - t) / (φ a - φ y)
    have hden : 0 < φ a - φ y := by linarith
    have hlam0 : 0 < lam := div_pos (by linarith) hden
    have hlam1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
    let w : V → ℝ := fun v => (1 - lam) * (F.card : ℝ)⁻¹ + if v = y then lam else 0
    refine ⟨w, ?_, ?_, ?_⟩
    · intro v _
      dsimp [w]
      have h1 : 0 < (1 - lam) * (F.card : ℝ)⁻¹ := mul_pos (by linarith) (inv_pos.mpr hcard_pos)
      split_ifs <;> linarith
    · simp only [w, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq', hyF, ↓reduceIte]
      have hne : (F.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
      field_simp; ring
    · have hsum_v : ∑ v ∈ F, w v • v = (1 - lam) • a + lam • y := by
        simp only [w, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq', hyF, ↓reduceIte, a, Finset.smul_sum, smul_smul]
      rw [hsum_v, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp [lam]
      field_simp; ring

lemma mem_vectorSpan_finset_iff {F : Finset V} (hF : F.Nonempty) {u : V} :
    u ∈ vectorSpan ℝ (F : Set V) ↔ ∃ β : V → ℝ, ∑ v ∈ F, β v = 0 ∧ ∑ v ∈ F, β v • v = u := by
  rcases hF with ⟨x₀, hx₀⟩
  constructor
  · intro hu
    have hspan : vectorSpan ℝ (F : Set V) = Submodule.span ℝ ((· -ᵥ x₀) '' (F : Set V)) :=
      vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr hx₀)
    rw [hspan] at hu
    revert hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      have hv' : v ∈ F := Finset.mem_coe.mp hv
      refine ⟨fun z => (if z = v then 1 else 0) - (if z = x₀ then 1 else 0), ?_, ?_⟩
      · simp [Finset.sum_sub_distrib, hv', hx₀]
      · simp [sub_smul, Finset.sum_sub_distrib, hv', hx₀]
    · exact ⟨0, by simp, by simp⟩
    · rintro _ _ _ _ ⟨β₁, h1, hu1⟩ ⟨β₂, h2, hu2⟩
      exact ⟨fun z => β₁ z + β₂ z, by simp [Finset.sum_add_distrib, h1, h2],
        by simp [add_smul, Finset.sum_add_distrib, hu1, hu2]⟩
    · rintro r _ _ ⟨β, h1, hu1⟩
      exact ⟨fun z => r * β z, by simp [← Finset.mul_sum, h1],
        by simp [mul_smul, ← Finset.smul_sum, hu1]⟩
  · rintro ⟨β, hsum, rfl⟩
    have hEq : ∑ v ∈ F, β v • v = ∑ v ∈ F, β v • (v - x₀) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, zero_smul, sub_zero]
    rw [hEq]
    exact Submodule.sum_mem _ fun v hv =>
      Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hx₀))

lemma sliceSet_faceDim [FiniteDimensional ℝ V] {φ : V →ₗ[ℝ] ℝ} {F : Finset V} {t : ℝ}
    (hgt : ∃ x ∈ F, t < φ x) (hlt : ∃ y ∈ F, φ y < t) :
    faceDim (sliceSet φ F t) + 1 = faceDim F := by
  obtain ⟨w, hw_pos, hw_sum, hw_phi⟩ := strict_interior_witness hgt hlt
  set p₀ : V := ∑ v ∈ F, w v • v
  have hp₀_hull : p₀ ∈ convexHull ℝ (F : Set V) :=
    mem_convexHull_iff_sum.mpr ⟨w, fun v hv => le_of_lt (hw_pos v hv), hw_sum, rfl⟩
  have hp₀_slice : p₀ ∈ convexHull ℝ (sliceSet φ F t : Set V) := by
    rw [convexHull_sliceSet_eq]
    exact ⟨hp₀_hull, hw_phi⟩
  have hFne : F.Nonempty := by rcases hgt with ⟨x, hx, _⟩; exact ⟨x, hx⟩
  have hspan_eq : vectorSpan ℝ (sliceSet φ F t : Set V) =
      vectorSpan ℝ (F : Set V) ⊓ LinearMap.ker φ := by
    apply le_antisymm
    · refine le_inf ?_ ?_
      · calc vectorSpan ℝ (sliceSet φ F t : Set V)
            ≤ vectorSpan ℝ (convexHull ℝ (F : Set V)) := vectorSpan_mono ℝ sliceSet_subset_convexHull
          _ = vectorSpan ℝ (F : Set V) := vectorSpan_convexHull_eq _
      · rw [vectorSpan_le_ker_iff]
        intro a ha b hb
        rw [sliceSet_phi_eq (Finset.mem_coe.mp ha), sliceSet_phi_eq (Finset.mem_coe.mp hb)]
    · intro u hu
      have huF : u ∈ vectorSpan ℝ (F : Set V) := hu.1
      have huφ : φ u = 0 := hu.2
      rcases (mem_vectorSpan_finset_iff hFne).mp huF with ⟨β, hβsum, rfl⟩
      set m := F.inf' hFne w
      have hm : 0 < m := (lt_inf'_iff hFne).mpr hw_pos
      set B := 1 + ∑ v ∈ F, |β v|
      have hB : 0 < B := by
        have : 0 ≤ ∑ v ∈ F, |β v| := Finset.sum_nonneg fun v _ => abs_nonneg _
        linarith
      set ε := m / B
      have hε : 0 < ε := div_pos hm hB
      have hcomb_nn : ∀ v ∈ F, 0 ≤ w v + ε * β v := by
        intro v hv
        have hmv : m ≤ w v := inf'_le w hv
        have habs : |β v| ≤ ∑ z ∈ F, |β z| :=
          Finset.single_le_sum (fun z _ => abs_nonneg (β z)) hv
        have hstep : ε * |β v| ≤ m := by
          have : ε * |β v| ≤ ε * B := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε)
          have hεB : ε * B = m := by dsimp [ε]; field_simp
          linarith
        have hneg : -(ε * |β v|) ≤ ε * β v := by
          have := neg_abs_le (β v)
          nlinarith
        linarith
      have hcomb_sum : ∑ v ∈ F, (w v + ε * β v) = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hβsum, mul_zero, add_zero]
      have hcomb_pt : ∑ v ∈ F, (w v + ε * β v) • v = p₀ + ε • ∑ v ∈ F, β v • v := by
        simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, p₀]
      have hpt_hull : p₀ + ε • ∑ v ∈ F, β v • v ∈ convexHull ℝ (F : Set V) :=
        mem_convexHull_iff_sum.mpr ⟨fun v => w v + ε * β v, hcomb_nn, hcomb_sum, hcomb_pt⟩
      have hpt_slice : p₀ + ε • ∑ v ∈ F, β v • v ∈ convexHull ℝ (sliceSet φ F t : Set V) := by
        rw [convexHull_sliceSet_eq]
        refine ⟨hpt_hull, ?_⟩
        change φ (p₀ + ε • ∑ v ∈ F, β v • v) = t
        rw [map_add, map_smul, smul_eq_mul, hw_phi, huφ, mul_zero, add_zero]
      have hdiff : ε • ∑ v ∈ F, β v • v ∈ vectorSpan ℝ (convexHull ℝ (sliceSet φ F t : Set V)) := by
        have := vsub_mem_vectorSpan ℝ hpt_slice hp₀_slice
        simpa using this
      rw [vectorSpan_convexHull_eq] at hdiff
      have hinv := Submodule.smul_mem _ ε⁻¹ hdiff
      rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hε), one_smul] at hinv
  -- Apply rank-nullity to `φ.domRestrict (vectorSpan ℝ F)`
  set W : Submodule ℝ V := vectorSpan ℝ (F : Set V)
  have hrange_top : LinearMap.range (φ.domRestrict W) = ⊤ := by
    rw [Submodule.eq_top_iff']
    rcases hgt with ⟨x, hxF, hxt⟩
    rcases hlt with ⟨y, hyF, hyt⟩
    have hxyW : x - y ∈ W := vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hxF) (Finset.mem_coe.mpr hyF)
    have hne : φ (x - y) ≠ 0 := by rw [map_sub]; linarith
    intro r
    refine ⟨⟨(r / φ (x - y)) • (x - y), Submodule.smul_mem W _ hxyW⟩, ?_⟩
    change φ ((r / φ (x - y)) • (x - y)) = r
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hne]
  have hrn := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict W)
  have hker_eq : Module.finrank ℝ (LinearMap.ker (φ.domRestrict W)) =
      Module.finrank ℝ (W ⊓ LinearMap.ker φ : Submodule ℝ V) := by
    have heq : (LinearMap.ker (φ.domRestrict W)).map W.subtype = W ⊓ LinearMap.ker φ := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        Submodule.coe_subtype, Submodule.mem_inf]
      constructor
      · rintro ⟨⟨y, hyW⟩, hy0, rfl⟩; exact ⟨hyW, hy0⟩
      · rintro ⟨hxW, hx0⟩; exact ⟨⟨x, hxW⟩, hx0, rfl⟩
    rw [← heq]
    exact (Submodule.finrank_map_subtype_eq W _).symm
  rw [hrange_top, finrank_top, Module.finrank_self, hker_eq] at hrn
  unfold faceDim
  rw [hspan_eq]
  change Module.finrank ℝ (W ⊓ LinearMap.ker φ : Submodule ℝ V) + 1 = Module.finrank ℝ W
  omega

/-- Unified slice bijection for `S₀` (all elements are vertex faces, `φ` injective on `S₀`,
`t` strictly between `min φ` and `max φ`). -/
lemma slice_faces_sum [FiniteDimensional ℝ V] {φ : V →ₗ[ℝ] ℝ} {S₀ : Finset V} {t : ℝ}
    (hvert : ∀ v ∈ S₀, IsFace S₀ {v})
    (hinj : Set.InjOn φ (S₀ : Set V))
    (hSgt : (S₀.filter (fun x => t < φ x)).Nonempty)
    (hSlt : (S₀.filter (fun y => φ y < t)).Nonempty) :
    let S_t := sliceSet φ S₀ t
    let crossFaces := (facesFinset S₀).filter (fun F =>
      (∃ x ∈ F, t < φ x) ∧ (∃ y ∈ F, φ y < t))
    let eqVerts := (facesFinset S_t).filter (fun G => G.Nonempty ∧ G ⊆ S₀.filter (fun v => φ v = t))
    ∑ G ∈ (facesFinset S_t).erase ∅, (-1 : ℤ) ^ faceDim G =
      (∑ G ∈ eqVerts, (-1 : ℤ) ^ faceDim G) -
        ∑ F ∈ crossFaces, (-1 : ℤ) ^ faceDim F := by
  intro S_t crossFaces eqVerts
  -- Split `(facesFinset S_t).erase ∅` into `eqVerts` and `nonEqFaces`
  set nonEqFaces := ((facesFinset S_t).erase ∅).filter (fun G => ¬ G ⊆ S₀.filter (fun v => φ v = t))
  have hsplit : (facesFinset S_t).erase ∅ = eqVerts ∪ nonEqFaces := by
    ext G
    simp only [eqVerts, nonEqFaces, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hGne, hGmem⟩
      by_cases hsub : G ⊆ S₀.filter (fun v => φ v = t)
      · exact Or.inl ⟨hGmem, nonempty_iff_ne_empty.mpr hGne, hsub⟩
      · exact Or.inr ⟨⟨hGne, hGmem⟩, hsub⟩
    · rintro (⟨hGmem, hGne, _⟩ | ⟨⟨hGne, hGmem⟩, _⟩)
      · exact ⟨hGne.ne_empty, hGmem⟩
      · exact ⟨hGne, hGmem⟩
  have hdisj : Disjoint eqVerts nonEqFaces := by
    rw [Finset.disjoint_left]
    intro G h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.2
  rw [hsplit, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  -- Bijection `F ↦ sliceSet φ F t` from `crossFaces` to `nonEqFaces`
  refine (Finset.sum_nbij (fun F => sliceSet φ F t) ?_ ?_ ?_ ?_).symm
  · -- Maps `crossFaces` into `nonEqFaces`
    intro F hF
    have hFmem := Finset.mem_filter.mp hF
    have hFS : IsFace S₀ F := mem_facesFinset.mp hFmem.1
    rcases hFmem.2 with ⟨⟨x, hxF, hxt⟩, ⟨y, hyF, hyt⟩⟩
    have hFne : F ≠ ∅ := nonempty_iff_ne_empty.mp ⟨x, hxF⟩
    rcases hFS with hcontra | ⟨ℓ, c, hℓ, hFeq⟩
    · exact absurd hcontra hFne
    have hflt := sliceSet_face_filter (φ := φ) (t := t) hℓ hFeq
    have hG_face : IsFace S_t (sliceSet φ F t) := Or.inr ⟨ℓ, c, hflt.1, hflt.2⟩
    have hG_ne : (sliceSet φ F t).Nonempty :=
      ⟨segPt φ t x y, segPt_mem_sliceSet hxF hyF hxt hyt⟩
    have hnot_sub : ¬ sliceSet φ F t ⊆ S₀.filter (fun v => φ v = t) := by
      intro hsub
      obtain ⟨w, hw_pos, hw_sum, hw_phi⟩ := strict_interior_witness ⟨x, hxF, hxt⟩ ⟨y, hyF, hyt⟩
      set p₀ := ∑ v ∈ F, w v • v
      have hp₀_slice : p₀ ∈ convexHull ℝ (sliceSet φ F t : Set V) := by
        rw [convexHull_sliceSet_eq]
        exact ⟨mem_convexHull_iff_sum.mpr ⟨w, fun v hv => le_of_lt (hw_pos v hv), hw_sum, rfl⟩,
          hw_phi⟩
      rcases hG_ne with ⟨v₀, hv₀⟩
      have hv₀_eq := Finset.mem_filter.mp (hsub hv₀)
      have hsing : sliceSet φ F t = {v₀} := by
        ext z
        simp only [Finset.mem_singleton]
        constructor
        · intro hz
          have hz_eq := Finset.mem_filter.mp (hsub hz)
          exact hinj hz_eq.1 hv₀_eq.1 (hz_eq.2.trans hv₀_eq.2.symm)
        · rintro rfl; exact hv₀
      rw [hsing, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hp₀_slice
      rcases hvert v₀ hv₀_eq.1 with hcontra | ⟨ℓv, cv, hℓv, hv_eq⟩
      · exact absurd hcontra (Finset.singleton_ne_empty v₀)
      have hv₀_f : v₀ ∈ S₀.filter (fun v => ℓv v = cv) := hv_eq ▸ Finset.mem_singleton_self v₀
      have hℓv₀ : ℓv v₀ = cv := (Finset.mem_filter.mp hv₀_f).2
      have hFsub : F ⊆ S₀ := hFeq ▸ filter_subset _ _
      have hsum0 : ∑ v ∈ F, w v * (cv - ℓv v) = 0 := by
        have h1 : ℓv p₀ = cv := by rw [hp₀_slice, hℓv₀]
        have h2 : ∑ v ∈ F, w v * ℓv v = cv := by
          rw [map_sum] at h1
          simpa [map_smul, smul_eq_mul] using h1
        calc ∑ v ∈ F, w v * (cv - ℓv v)
            = (∑ v ∈ F, w v) * cv - ∑ v ∈ F, w v * ℓv v := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun v _ => by ring
          _ = 1 * cv - cv := by rw [hw_sum, h2]
          _ = 0 := by ring
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun v hv =>
        mul_nonneg (le_of_lt (hw_pos v hv)) (sub_nonneg.mpr (hℓv v (hFsub hv))))).mp hsum0
      have hxv : ℓv x = cv := by
        have hx0 := hzero x hxF
        rcases mul_eq_zero.mp hx0 with hw0 | hsub0
        · linarith [hw_pos x hxF]
        · linarith
      have hx_in : x ∈ ({v₀} : Finset V) := hv_eq ▸ Finset.mem_filter.mpr ⟨hFsub hxF, hxv⟩
      rw [Finset.mem_singleton] at hx_in
      linarith [hx_in ▸ hv₀_eq.2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hG_ne.ne_empty, mem_facesFinset.mpr hG_face⟩,
      hnot_sub⟩
  · -- Injectivity on `crossFaces`
    intro F₁ hF₁ F₂ hF₂ heq
    have hsub : ∀ A B, A ∈ crossFaces → B ∈ crossFaces → sliceSet φ A t = sliceSet φ B t → A ⊆ B := by
      intro A B hA hB hAB
      have hAm := Finset.mem_filter.mp hA
      have hBm := Finset.mem_filter.mp hB
      have hAS : IsFace S₀ A := mem_facesFinset.mp hAm.1
      have hBS : IsFace S₀ B := mem_facesFinset.mp hBm.1
      rcases hBm.2 with ⟨⟨xb, hxb, _⟩, _⟩
      rcases hBS with hcontra | ⟨ℓ, c, hℓ, hBeq⟩
      · exact absurd (hcontra ▸ hxb) (notMem_empty _)
      obtain ⟨w, hw_pos, hw_sum, hw_phi⟩ := strict_interior_witness hAm.2.1 hAm.2.2
      set p₀ := ∑ v ∈ A, w v • v
      have hp₀_B : p₀ ∈ convexHull ℝ (B : Set V) := by
        have h1 : p₀ ∈ convexHull ℝ (sliceSet φ A t : Set V) := by
          rw [convexHull_sliceSet_eq]
          exact ⟨mem_convexHull_iff_sum.mpr ⟨w, fun v hv => le_of_lt (hw_pos v hv), hw_sum, rfl⟩,
            hw_phi⟩
        rw [hAB, convexHull_sliceSet_eq] at h1
        exact h1.1
      have hℓp₀ : ℓ p₀ = c := linearMap_eq_on_convexHull
        (fun v hv => by
          have hv' : v ∈ S₀.filter (fun u => ℓ u = c) := hBeq ▸ hv
          exact (Finset.mem_filter.mp hv').2) hp₀_B
      have hAsub : A ⊆ S₀ := isFace_subset hAS
      have hsum0 : ∑ v ∈ A, w v * (c - ℓ v) = 0 := by
        have h2 : ∑ v ∈ A, w v * ℓ v = c := by
          rw [map_sum] at hℓp₀
          simpa [map_smul, smul_eq_mul] using hℓp₀
        calc ∑ v ∈ A, w v * (c - ℓ v)
            = (∑ v ∈ A, w v) * c - ∑ v ∈ A, w v * ℓ v := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun v _ => by ring
          _ = 1 * c - c := by rw [hw_sum, h2]
          _ = 0 := by ring
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun v hv =>
        mul_nonneg (le_of_lt (hw_pos v hv)) (sub_nonneg.mpr (hℓ v (hAsub hv))))).mp hsum0
      intro v hvA
      have hv0 := hzero v hvA
      have hvc : ℓ v = c := by
        rcases mul_eq_zero.mp hv0 with hw0 | hsub0
        · linarith [hw_pos v hvA]
        · linarith
      exact hBeq ▸ Finset.mem_filter.mpr ⟨hAsub hvA, hvc⟩
    exact Finset.Subset.antisymm (hsub F₁ F₂ hF₁ hF₂ heq) (hsub F₂ F₁ hF₂ hF₁ heq.symm)
  · -- Surjectivity onto `nonEqFaces`
    intro G hG
    rw [Finset.mem_coe] at hG
    have hGm := Finset.mem_filter.mp hG
    have hGe := Finset.mem_erase.mp hGm.1
    have hGS : IsFace S_t G := mem_facesFinset.mp hGe.2
    have hnot_sub : ¬ G ⊆ S₀.filter (fun v => φ v = t) := hGm.2
    rcases hGS with hcontra | ⟨ℓ, c, hℓ, hGeq⟩
    · exact absurd hcontra hGe.1
    set Sgt := S₀.filter (fun x => t < φ x)
    set Slt := S₀.filter (fun y => φ y < t)
    set L := Slt.sup' hSlt (fun y => (ℓ y - c) / (t - φ y))
    set U := Sgt.inf' hSgt (fun x => (c - ℓ x) / (φ x - t))
    have hLU : L ≤ U := by
      rw [Finset.sup'_le_iff]
      intro y hy
      rw [Finset.le_inf'_iff]
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hseg : segPt φ t x y ∈ S_t :=
        segPt_mem_sliceSet hx'.1 hy'.1 hx'.2 hy'.2
      have hle := hℓ _ hseg
      simp only [segPt, map_add, map_smul, smul_eq_mul] at hle
      have hdx : 0 < φ x - t := by linarith [hx'.2]
      have hdy : 0 < t - φ y := by linarith [hy'.2]
      have hdxy : 0 < φ x - φ y := by linarith
      have h1 : (t - φ y) * ℓ x + (φ x - t) * ℓ y ≤ c * (φ x - φ y) := by
        have := mul_le_mul_of_nonneg_right hle (le_of_lt hdxy)
        have hcalc : ((t - φ y) / (φ x - φ y) * ℓ x + (φ x - t) / (φ x - φ y) * ℓ y) *
            (φ x - φ y) = (t - φ y) * ℓ x + (φ x - t) * ℓ y := by field_simp
        linarith
      rw [div_le_div_iff₀ hdy hdx]
      nlinarith
    have hLU_eq : L = U := by
      refine le_antisymm hLU ?_
      by_contra hlt_LU
      push Not at hlt_LU
      set lam := (L + U) / 2
      have hLlam : L < lam := by dsimp [lam]; linarith
      have hlamU : lam < U := by dsimp [lam]; linarith
      apply hnot_sub
      intro p hpG
      have hp' := Finset.mem_filter.mp (hGeq ▸ hpG)
      rcases Finset.mem_union.mp hp'.1 with h0 | h1
      · exact h0
      · exfalso
        rcases Finset.mem_image.mp h1 with ⟨⟨x, y⟩, hxy, rfl⟩
        have hx := Finset.mem_product.mp hxy |>.1
        have hy := Finset.mem_product.mp hxy |>.2
        have hx' := Finset.mem_filter.mp hx
        have hy' := Finset.mem_filter.mp hy
        have hdx : 0 < φ x - t := by linarith [hx'.2]
        have hdy : 0 < t - φ y := by linarith [hy'.2]
        have hdxy : 0 < φ x - φ y := by linarith
        have hy_lt : (ℓ y - c) / (t - φ y) < lam :=
          lt_of_le_of_lt (le_sup' (f := fun z => (ℓ z - c) / (t - φ z)) hy) hLlam
        have hx_lt : lam < (c - ℓ x) / (φ x - t) :=
          lt_of_lt_of_le hlamU (inf'_le (f := fun z => (c - ℓ z) / (φ z - t)) hx)
        have h1 : ℓ y + lam * (φ y - t) < c := by
          have := (div_lt_iff₀ hdy).mp hy_lt
          linarith
        have h2 : ℓ x + lam * (φ x - t) < c := by
          have := (lt_div_iff₀ hdx).mp hx_lt
          linarith
        have hseg_eq : ℓ (segPt φ t x y) = c := hp'.2
        have hseg_phi : φ (segPt φ t x y) = t := segPt_phi (by linarith)
        have ha : 0 < (t - φ y) / (φ x - φ y) := div_pos hdy hdxy
        have hb : 0 < (φ x - t) / (φ x - φ y) := div_pos hdx hdxy
        have hab : (t - φ y) / (φ x - φ y) + (φ x - t) / (φ x - φ y) = 1 := by field_simp; ring
        have hcomb : (ℓ + lam • φ) (segPt φ t x y) - lam * t =
            ((t - φ y) / (φ x - φ y)) * (ℓ x + lam * (φ x - t)) +
            ((φ x - t) / (φ x - φ y)) * (ℓ y + lam * (φ y - t)) := by
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, segPt,
            map_add, map_smul]
          have hne : φ x - φ y ≠ 0 := ne_of_gt hdxy
          field_simp
          ring
        have hval : (ℓ + lam • φ) (segPt φ t x y) - lam * t = c := by
          simp [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hseg_eq, hseg_phi]
        have hstrict :
            ((t - φ y) / (φ x - φ y)) * (ℓ x + lam * (φ x - t)) +
            ((φ x - t) / (φ x - φ y)) * (ℓ y + lam * (φ y - t)) <
            ((t - φ y) / (φ x - φ y)) * c + ((φ x - t) / (φ x - φ y)) * c :=
          add_lt_add (mul_lt_mul_of_pos_left h2 ha) (mul_lt_mul_of_pos_left h1 hb)
        have hcrhs : ((t - φ y) / (φ x - φ y)) * c + ((φ x - t) / (φ x - φ y)) * c = c := by
          linear_combination c * hab
        linarith
    set lam := L
    set ℓ' : V →ₗ[ℝ] ℝ := ℓ + lam • φ
    set c' : ℝ := c + lam * t
    have hℓ'_le : ∀ v ∈ S₀, ℓ' v ≤ c' := by
      intro v hv
      simp only [ℓ', c', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases lt_trichotomy (φ v) t with hlt | heq | hgt
      · have hvlt : v ∈ Slt := Finset.mem_filter.mpr ⟨hv, hlt⟩
        have hle := le_sup' (f := fun y => (ℓ y - c) / (t - φ y)) hvlt
        have := (div_le_iff₀ (by linarith : 0 < t - φ v)).mp hle
        linarith
      · have hvSt : v ∈ S_t := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, heq⟩)
        have hle := hℓ v hvSt
        rw [heq]; linarith
      · have hvgt : v ∈ Sgt := Finset.mem_filter.mpr ⟨hv, hgt⟩
        have hle : lam ≤ (c - ℓ v) / (φ v - t) := hLU_eq ▸ inf'_le _ hvgt
        have := (le_div_iff₀ (by linarith : 0 < φ v - t)).mp hle
        linarith
    set F := S₀.filter (fun v => ℓ' v = c')
    have hFS : IsFace S₀ F := Or.inr ⟨ℓ', c', hℓ'_le, rfl⟩
    obtain ⟨ystar, hystar, hL_eq⟩ := exists_mem_eq_sup' hSlt (fun y => (ℓ y - c) / (t - φ y))
    obtain ⟨xstar, hxstar, hU_eq⟩ := exists_mem_eq_inf' hSgt (fun x => (c - ℓ x) / (φ x - t))
    have hystarF : ystar ∈ F := by
      have hy' := Finset.mem_filter.mp hystar
      refine Finset.mem_filter.mpr ⟨hy'.1, ?_⟩
      simp only [ℓ', c', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have hdy : 0 < t - φ ystar := by linarith [hy'.2]
      have : ℓ ystar - c = lam * (t - φ ystar) := (div_eq_iff (ne_of_gt hdy)).mp hL_eq.symm
      linarith
    have hxstarF : xstar ∈ F := by
      have hx' := Finset.mem_filter.mp hxstar
      refine Finset.mem_filter.mpr ⟨hx'.1, ?_⟩
      simp only [ℓ', c', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have hdx : 0 < φ xstar - t := by linarith [hx'.2]
      have : c - ℓ xstar = lam * (φ xstar - t) :=
        (div_eq_iff (ne_of_gt hdx)).mp (hU_eq.symm.trans hLU_eq.symm)
      linarith
    have hF_cross : F ∈ crossFaces :=
      Finset.mem_filter.mpr ⟨mem_facesFinset.mpr hFS,
        ⟨xstar, hxstarF, (Finset.mem_filter.mp hxstar).2⟩,
        ⟨ystar, hystarF, (Finset.mem_filter.mp hystar).2⟩⟩
    refine ⟨F, Finset.mem_coe.mpr hF_cross, ?_⟩
    dsimp only
    rw [(sliceSet_face_filter (φ := φ) (t := t) hℓ'_le rfl).2, hGeq]
    ext p
    simp only [Finset.mem_filter, ℓ', c', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨hpS, heq⟩
      have hphi := sliceSet_phi_eq hpS
      rw [hphi] at heq
      exact ⟨hpS, by linarith⟩
    · rintro ⟨hpS, heq⟩
      have hphi := sliceSet_phi_eq hpS
      exact ⟨hpS, by rw [hphi, heq]⟩
  · -- Dimension shift `(-1) ^ (faceDim F - 1) = - (-1) ^ (faceDim F)`
    intro F hF
    have hFm := (Finset.mem_filter.mp hF).2
    have hdim := sliceSet_faceDim hFm.1 hFm.2
    rw [← hdim, pow_succ]
    ring

end Slice

/-- Euler–Poincaré formula for nonempty finite point sets in `Fin n → ℝ`. -/
lemma euler_faces_fin {n : ℕ} :
    ∀ d : ℕ, ∀ S : Finset (Fin n → ℝ), S.Nonempty → faceDim S = d →
      ∑ F ∈ (facesFinset S).erase ∅, (-1 : ℤ) ^ faceDim F = 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro S hSne hd
    by_cases hd0 : d = 0
    · -- Base case `faceDim S = 0`: `S` is a singleton `{x₀}`
      rcases hSne with ⟨x₀, hx₀⟩
      have hS_sing : S = {x₀} := by
        ext v
        simp only [Finset.mem_singleton]
        constructor
        · intro hv
          have hbot : vectorSpan ℝ (S : Set (Fin n → ℝ)) = ⊥ := by
            rw [← Submodule.finrank_eq_zero (R := ℝ)]
            simpa [faceDim, hd0] using hd
          have hvx : v - x₀ ∈ vectorSpan ℝ (S : Set (Fin n → ℝ)) :=
            vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hx₀)
          rw [hbot, Submodule.mem_bot, sub_eq_zero] at hvx
          exact hvx
        · rintro rfl; exact hx₀
      have herase : (facesFinset S).erase ∅ = {{x₀}} := by
        ext F
        simp only [Finset.mem_erase, mem_facesFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hFne, hFS⟩
          have hsub : F ⊆ {x₀} := hS_sing ▸ isFace_subset hFS
          rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
          · exact absurd rfl hFne
          · rfl
        · rintro rfl
          exact ⟨Finset.singleton_ne_empty x₀, hS_sing ▸ isFace_self _⟩
      rw [herase, Finset.sum_singleton, faceDim_singleton]
      norm_num
    · -- Inductive step `d ≥ 1`
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      -- Step 1: vertex reduction
      set S₀ := S.filter (fun v => IsFace S {v})
      obtain ⟨hvert, hdimS₀, hred_sum⟩ := vertex_reduction_euler S
      rw [hred_sum]
      have hdim0 : faceDim S₀ = d := hdimS₀.trans hd
      -- Step 2: generic functional `φ` injective on `S₀`
      obtain ⟨φ, hinj⟩ := exists_inj_functional S₀
      set vals := S₀.image φ
      have hcard_vals : vals.card = S₀.card := Finset.card_image_of_injOn hinj
      have hS₀_card_ge2 : 2 ≤ S₀.card := by
        by_contra hlt
        have hle1 : S₀.card ≤ 1 := by omega
        rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨x, hx⟩
        have hbot : vectorSpan ℝ (S₀ : Set (Fin n → ℝ)) = ⊥ := by
          apply le_bot_iff.mp
          calc vectorSpan ℝ (S₀ : Set (Fin n → ℝ))
              ≤ vectorSpan ℝ ({x} : Set (Fin n → ℝ)) :=
                vectorSpan_mono ℝ (by simpa using Finset.coe_subset.mpr hx)
            _ = ⊥ := by simp
        have : faceDim S₀ = 0 := by simp [faceDim, hbot]
        omega
      set m : ℕ := vals.card - 1
      have hm_pos : 0 < m := by omega
      have hcard_eq : vals.card = m + 1 := by omega
      set tEmb : Fin (m + 1) ↪o ℝ := vals.orderEmbOfFin hcard_eq
      -- Unique vertex `vOf k ∈ S₀` for each `k : Fin (m + 1)` with `φ (vOf k) = tEmb k`
      have hvOf_ex : ∀ k : Fin (m + 1), ∃ v ∈ S₀, φ v = tEmb k := fun k =>
        Finset.mem_image.mp (Finset.orderEmbOfFin_mem vals hcard_eq k)
      choose vOf hvOf_mem hvOf_phi using hvOf_ex
      have hv_idx : ∀ v ∈ S₀, ∃ k : Fin (m + 1), v = vOf k := by
        intro v hv
        have hmem : φ v ∈ Set.range tEmb := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr (mem_image_of_mem φ hv)
        rcases hmem with ⟨k, hk⟩
        exact ⟨k, hinj hv (hvOf_mem k) (hk.symm.trans (hvOf_phi k).symm)⟩
      -- Helper: applying IH to any slice `t ∈ (tEmb 0, tEmb last)`
      have hslice_IH : ∀ t : ℝ, tEmb ⟨0, by omega⟩ < t → t < tEmb ⟨m, by omega⟩ →
          ∑ G ∈ (facesFinset (sliceSet φ S₀ t)).erase ∅, (-1 : ℤ) ^ faceDim G = 1 := by
        intro t ht0 htm
        have hSgt_ne : (S₀.filter (fun x => t < φ x)).Nonempty :=
          ⟨vOf ⟨m, by omega⟩, Finset.mem_filter.mpr ⟨hvOf_mem _, by rw [hvOf_phi]; exact htm⟩⟩
        have hSlt_ne : (S₀.filter (fun y => φ y < t)).Nonempty :=
          ⟨vOf ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨hvOf_mem _, by rw [hvOf_phi]; exact ht0⟩⟩
        have hSt_ne : (sliceSet φ S₀ t).Nonempty := by
          rcases hSgt_ne with ⟨x, hx⟩
          rcases hSlt_ne with ⟨y, hy⟩
          have hx' := Finset.mem_filter.mp hx
          have hy' := Finset.mem_filter.mp hy
          exact ⟨segPt φ t x y, segPt_mem_sliceSet hx'.1 hy'.1 hx'.2 hy'.2⟩
        have hSt_dim : faceDim (sliceSet φ S₀ t) < d := by
          have hsub : vectorSpan ℝ (sliceSet φ S₀ t : Set (Fin n → ℝ)) <
              vectorSpan ℝ (S₀ : Set (Fin n → ℝ)) := by
            have hle : vectorSpan ℝ (sliceSet φ S₀ t : Set (Fin n → ℝ)) ≤
                vectorSpan ℝ (S₀ : Set (Fin n → ℝ)) := by
              calc vectorSpan ℝ (sliceSet φ S₀ t : Set (Fin n → ℝ))
                  ≤ vectorSpan ℝ (convexHull ℝ (S₀ : Set (Fin n → ℝ))) :=
                    vectorSpan_mono ℝ sliceSet_subset_convexHull
                _ = vectorSpan ℝ (S₀ : Set (Fin n → ℝ)) := vectorSpan_convexHull_eq _
            refine lt_of_le_of_ne hle ?_
            intro heq
            have hker : vectorSpan ℝ (sliceSet φ S₀ t : Set (Fin n → ℝ)) ≤ LinearMap.ker φ := by
              rw [vectorSpan_le_ker_iff]
              intro a ha b hb
              rw [sliceSet_phi_eq (Finset.mem_coe.mp ha), sliceSet_phi_eq (Finset.mem_coe.mp hb)]
            rw [heq] at hker
            have hv0m : vOf ⟨m, by omega⟩ - vOf ⟨0, by omega⟩ ∈
                vectorSpan ℝ (S₀ : Set (Fin n → ℝ)) :=
              vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr (hvOf_mem _))
                (Finset.mem_coe.mpr (hvOf_mem _))
            have h0 : φ (vOf ⟨m, by omega⟩ - vOf ⟨0, by omega⟩) = 0 := hker hv0m
            rw [map_sub, hvOf_phi, hvOf_phi] at h0
            linarith
          have hlt := Submodule.finrank_lt_finrank_of_lt hsub
          change faceDim (sliceSet φ S₀ t) < faceDim S₀ at hlt
          omega
        exact ih (faceDim (sliceSet φ S₀ t)) hSt_dim (sliceSet φ S₀ t) hSt_ne rfl
      -- Midpoints `s i` for `i : Fin m`
      let s : Fin m → ℝ := fun i => (tEmb i.castSucc + tEmb i.succ) / 2
      have hmid_sum : ∀ i : Fin m,
          ∑ F ∈ (facesFinset S₀).filter (fun F =>
            (∃ x ∈ F, s i < φ x) ∧ (∃ y ∈ F, φ y < s i)), (-1 : ℤ) ^ faceDim F = -1 := by
        intro i
        have hlt_i : tEmb i.castSucc < tEmb i.succ := tEmb.strictMono i.castSucc_lt_succ
        have hs_gt : tEmb i.castSucc < s i := by dsimp [s]; linarith
        have hs_lt : s i < tEmb i.succ := by dsimp [s]; linarith
        have hs0 : tEmb ⟨0, by omega⟩ < s i :=
          lt_of_le_of_lt (tEmb.monotone (Fin.zero_le _)) hs_gt
        have hsm : s i < tEmb ⟨m, by omega⟩ :=
          lt_of_lt_of_le hs_lt (tEmb.monotone (by change i.val + 1 ≤ m; omega))
        have hSgt_ne : (S₀.filter (fun x => s i < φ x)).Nonempty :=
          ⟨vOf ⟨m, by omega⟩, Finset.mem_filter.mpr ⟨hvOf_mem _, by rw [hvOf_phi]; exact hsm⟩⟩
        have hSlt_ne : (S₀.filter (fun y => φ y < s i)).Nonempty :=
          ⟨vOf ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨hvOf_mem _, by rw [hvOf_phi]; exact hs0⟩⟩
        have heq_empty : S₀.filter (fun v => φ v = s i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v hv hphi
          rcases hv_idx v hv with ⟨k, rfl⟩
          rw [hvOf_phi] at hphi
          by_cases hk : k.val ≤ i.val
          · have hle : tEmb k ≤ tEmb i.castSucc := tEmb.monotone hk
            linarith
          · have hle : tEmb i.succ ≤ tEmb k := tEmb.monotone (by change i.val + 1 ≤ k.val; omega)
            linarith
        have hsum_eq := slice_faces_sum hvert hinj hSgt_ne hSlt_ne
        dsimp only at hsum_eq
        have hIH := hslice_IH (s i) hs0 hsm
        rw [hIH, heq_empty] at hsum_eq
        have heqVerts_empty :
            (facesFinset (sliceSet φ S₀ (s i))).filter (fun G => G.Nonempty ∧ G ⊆ ∅) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro G _ ⟨hGne, hsub⟩
          exact hGne.ne_empty (Finset.subset_empty.mp hsub)
        rw [heqVerts_empty, Finset.sum_empty, zero_sub] at hsum_eq
        linarith
      -- Interior vertices `tEmb j` for `j : Fin (m + 1)` with `0 < j.val ∧ j.val < m`
      set intIdx : Finset (Fin (m + 1)) := Finset.univ.filter (fun j => 0 < j.val ∧ j.val < m)
      have hint_sum : ∀ j ∈ intIdx,
          ∑ F ∈ (facesFinset S₀).filter (fun F =>
            (∃ x ∈ F, tEmb j < φ x) ∧ (∃ y ∈ F, φ y < tEmb j)), (-1 : ℤ) ^ faceDim F = 0 := by
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        have ht0 : tEmb ⟨0, by omega⟩ < tEmb j := tEmb.strictMono hj'.1
        have htm : tEmb j < tEmb ⟨m, by omega⟩ := tEmb.strictMono hj'.2
        have hSgt_ne : (S₀.filter (fun x => tEmb j < φ x)).Nonempty :=
          ⟨vOf ⟨m, by omega⟩, Finset.mem_filter.mpr ⟨hvOf_mem _, by rw [hvOf_phi]; exact htm⟩⟩
        have hSlt_ne : (S₀.filter (fun y => φ y < tEmb j)).Nonempty :=
          ⟨vOf ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨hvOf_mem _, by rw [hvOf_phi]; exact ht0⟩⟩
        have heq_sing : S₀.filter (fun v => φ v = tEmb j) = {vOf j} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, hphi⟩
            exact hinj hv (hvOf_mem j) (hphi.trans (hvOf_phi j).symm)
          · rintro rfl
            exact ⟨hvOf_mem j, hvOf_phi j⟩
        have hvj_face_St : IsFace (sliceSet φ S₀ (tEmb j)) {vOf j} := by
          rcases hvert (vOf j) (hvOf_mem j) with hcontra | ⟨ℓ, c, hℓ, hveq⟩
          · exact absurd hcontra (Finset.singleton_ne_empty _)
          have hflt := sliceSet_face_filter (φ := φ) (t := tEmb j) hℓ hveq
          have hslice_sing : sliceSet φ {vOf j} (tEmb j) = {vOf j} := by
            ext p
            simp only [sliceSet, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
              Finset.mem_product, Finset.mem_singleton]
            constructor
            · rintro (⟨rfl, _⟩ | ⟨⟨x, y⟩, ⟨⟨rfl, hxgt⟩, ⟨rfl, _⟩⟩, _⟩)
              · rfl
              · linarith [hvOf_phi j]
            · rintro rfl
              exact Or.inl ⟨rfl, hvOf_phi j⟩
          rw [hslice_sing] at hflt
          exact Or.inr ⟨ℓ, c, hflt.1, hflt.2⟩
        have heqVerts_sing :
            (facesFinset (sliceSet φ S₀ (tEmb j))).filter
              (fun G => G.Nonempty ∧ G ⊆ S₀.filter (fun v => φ v = tEmb j)) = {{vOf j}} := by
          rw [heq_sing]
          ext G
          simp only [Finset.mem_filter, mem_facesFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hGne, hsub⟩
            rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
            · exact absurd rfl hGne.ne_empty
            · rfl
          · rintro rfl
            exact ⟨hvj_face_St, Finset.singleton_nonempty _, Subset.rfl⟩
        have hsum_eq := slice_faces_sum hvert hinj hSgt_ne hSlt_ne
        dsimp only at hsum_eq
        have hIH := hslice_IH (tEmb j) ht0 htm
        rw [hIH, heqVerts_sing, Finset.sum_singleton, faceDim_singleton] at hsum_eq
        norm_num at hsum_eq
        linarith
      -- Telescoping sum: `(∑_i midpoints) - (∑_j interior) = -m`
      have htele_lhs :
          (∑ i : Fin m, ∑ F ∈ (facesFinset S₀).filter (fun F =>
              (∃ x ∈ F, s i < φ x) ∧ (∃ y ∈ F, φ y < s i)), (-1 : ℤ) ^ faceDim F) -
          (∑ j ∈ intIdx, ∑ F ∈ (facesFinset S₀).filter (fun F =>
              (∃ x ∈ F, tEmb j < φ x) ∧ (∃ y ∈ F, φ y < tEmb j)), (-1 : ℤ) ^ faceDim F) = -(m : ℤ) := by
        rw [Finset.sum_congr rfl (fun i _ => hmid_sum i),
            Finset.sum_congr rfl (fun j hj => hint_sum j hj)]
        simp
      -- Rewrite LHS by swapping sums over `F ∈ (facesFinset S₀).erase ∅`
      set neFaces := (facesFinset S₀).erase ∅
      have hswap_mid :
          ∑ i : Fin m, ∑ F ∈ (facesFinset S₀).filter (fun F =>
              (∃ x ∈ F, s i < φ x) ∧ (∃ y ∈ F, φ y < s i)), (-1 : ℤ) ^ faceDim F =
          ∑ F ∈ neFaces, ((Finset.univ.filter (fun i : Fin m =>
              (∃ x ∈ F, s i < φ x) ∧ (∃ y ∈ F, φ y < s i))).card : ℤ) * (-1 : ℤ) ^ faceDim F := by
        have h1 : ∀ i : Fin m,
            ∑ F ∈ (facesFinset S₀).filter (fun F =>
              (∃ x ∈ F, s i < φ x) ∧ (∃ y ∈ F, φ y < s i)), (-1 : ℤ) ^ faceDim F =
            ∑ F ∈ neFaces, if (∃ x ∈ F, s i < φ x) ∧ (∃ y ∈ F, φ y < s i)
              then (-1 : ℤ) ^ faceDim F else 0 := by
          intro i
          rw [← Finset.sum_filter]
          congr 1
          ext F
          simp only [neFaces, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hF, h1, h2⟩
            rcases h1 with ⟨x, hx, _⟩
            exact ⟨⟨nonempty_iff_ne_empty.mp ⟨x, hx⟩, hF⟩, ⟨x, hx, by tauto⟩, h2⟩
          · rintro ⟨⟨_, hF⟩, h1, h2⟩
            exact ⟨hF, h1, h2⟩
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun F _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hswap_int :
          ∑ j ∈ intIdx, ∑ F ∈ (facesFinset S₀).filter (fun F =>
              (∃ x ∈ F, tEmb j < φ x) ∧ (∃ y ∈ F, φ y < tEmb j)), (-1 : ℤ) ^ faceDim F =
          ∑ F ∈ neFaces, ((intIdx.filter (fun j : Fin (m + 1) =>
              (∃ x ∈ F, tEmb j < φ x) ∧ (∃ y ∈ F, φ y < tEmb j))).card : ℤ) *
                (-1 : ℤ) ^ faceDim F := by
        have h1 : ∀ j ∈ intIdx,
            ∑ F ∈ (facesFinset S₀).filter (fun F =>
              (∃ x ∈ F, tEmb j < φ x) ∧ (∃ y ∈ F, φ y < tEmb j)), (-1 : ℤ) ^ faceDim F =
            ∑ F ∈ neFaces, if (∃ x ∈ F, tEmb j < φ x) ∧ (∃ y ∈ F, φ y < tEmb j)
              then (-1 : ℤ) ^ faceDim F else 0 := by
          intro j _
          rw [← Finset.sum_filter]
          congr 1
          ext F
          simp only [neFaces, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hF, h1, h2⟩
            rcases h1 with ⟨x, hx, _⟩
            exact ⟨⟨nonempty_iff_ne_empty.mp ⟨x, hx⟩, hF⟩, ⟨x, hx, by tauto⟩, h2⟩
          · rintro ⟨⟨_, hF⟩, h1, h2⟩
            exact ⟨hF, h1, h2⟩
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun F _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap_mid, hswap_int, ← Finset.sum_sub_distrib] at htele_lhs
      -- Evaluate each face's telescoping coefficient
      set vertFaces := neFaces.filter (fun F => F.card = 1)
      set nonVertFaces := neFaces.filter (fun F => F.card ≠ 1)
      have hcoeff : ∀ F ∈ neFaces,
          ((Finset.univ.filter (fun i : Fin m =>
              (∃ x ∈ F, s i < φ x) ∧ (∃ y ∈ F, φ y < s i))).card : ℤ) * (-1 : ℤ) ^ faceDim F -
          ((intIdx.filter (fun j : Fin (m + 1) =>
              (∃ x ∈ F, tEmb j < φ x) ∧ (∃ y ∈ F, φ y < tEmb j))).card : ℤ) * (-1 : ℤ) ^ faceDim F =
          if F.card = 1 then 0 else (-1 : ℤ) ^ faceDim F := by
        intro F hF
        have hFe := Finset.mem_erase.mp hF
        have hFne : F.Nonempty := nonempty_iff_ne_empty.mpr hFe.1
        have hFsub : F ⊆ S₀ := isFace_subset (mem_facesFinset.mp hFe.2)
        -- Find min and max `Fin (m + 1)` indices of elements in `F`
        set idxs := Finset.univ.filter (fun k : Fin (m + 1) => vOf k ∈ F)
        have hidxs_ne : idxs.Nonempty := by
          rcases hFne with ⟨v, hv⟩
          rcases hv_idx v (hFsub hv) with ⟨k, rfl⟩
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hv⟩⟩
        set a := idxs.min' hidxs_ne
        set b := idxs.max' hidxs_ne
        have ha_mem : vOf a ∈ F := (Finset.mem_filter.mp (Finset.min'_mem idxs hidxs_ne)).2
        have hb_mem : vOf b ∈ F := (Finset.mem_filter.mp (Finset.max'_mem idxs hidxs_ne)).2
        have hab_le : a ≤ b := Finset.min'_le idxs b (Finset.max'_mem idxs hidxs_ne)
        have hbound : ∀ v ∈ F, tEmb a ≤ φ v ∧ φ v ≤ tEmb b := by
          intro v hv
          rcases hv_idx v (hFsub hv) with ⟨k, rfl⟩
          have hk : k ∈ idxs := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hv⟩
          rw [hvOf_phi]
          exact ⟨tEmb.monotone (Finset.min'_le idxs k hk),
                 tEmb.monotone (Finset.le_max' idxs k hk)⟩
        have hmid_iff : ∀ i : Fin m,
            ((∃ x ∈ F, s i < φ x) ∧ (∃ y ∈ F, φ y < s i)) ↔ a.val ≤ i.val ∧ i.val < b.val := by
          intro i
          have hlt_i : tEmb i.castSucc < tEmb i.succ := tEmb.strictMono i.castSucc_lt_succ
          have hs_gt : tEmb i.castSucc < s i := by dsimp [s]; linarith
          have hs_lt : s i < tEmb i.succ := by dsimp [s]; linarith
          constructor
          · rintro ⟨⟨x, hx, hxs⟩, ⟨y, hy, hys⟩⟩
            have hxb := (hbound x hx).2
            have hya := (hbound y hy).1
            constructor
            · by_contra hgt
              have hle : tEmb i.succ ≤ tEmb a := tEmb.monotone (by change i.val + 1 ≤ a.val; omega)
              linarith
            · by_contra hge
              have hle : tEmb b ≤ tEmb i.castSucc := tEmb.monotone (by change b.val ≤ i.val; omega)
              linarith
          · rintro ⟨h1, h2⟩
            refine ⟨⟨vOf b, hb_mem, ?_⟩, ⟨vOf a, ha_mem, ?_⟩⟩
            · rw [hvOf_phi]
              have hle : tEmb i.succ ≤ tEmb b := tEmb.monotone (by change i.val + 1 ≤ b.val; omega)
              linarith
            · rw [hvOf_phi]
              have hle : tEmb a ≤ tEmb i.castSucc := tEmb.monotone (by change a.val ≤ i.val; omega)
              linarith
        have hint_iff : ∀ j : Fin (m + 1),
            (j ∈ intIdx ∧ (∃ x ∈ F, tEmb j < φ x) ∧ (∃ y ∈ F, φ y < tEmb j)) ↔
              a.val < j.val ∧ j.val < b.val := by
          intro j
          constructor
          · rintro ⟨_, ⟨x, hx, hxj⟩, ⟨y, hy, hyj⟩⟩
            have hxb := (hbound x hx).2
            have hya := (hbound y hy).1
            exact ⟨tEmb.lt_iff_lt.mp (lt_of_le_of_lt hya hyj),
                   tEmb.lt_iff_lt.mp (lt_of_lt_of_le hxj hxb)⟩
          · rintro ⟨h1, h2⟩
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega, by omega⟩,
              ⟨vOf b, hb_mem, by rw [hvOf_phi]; exact tEmb.strictMono h2⟩,
              ⟨vOf a, ha_mem, by rw [hvOf_phi]; exact tEmb.strictMono h1⟩⟩
        have hcard_mid :
            (Finset.univ.filter (fun i : Fin m =>
              (∃ x ∈ F, s i < φ x) ∧ (∃ y ∈ F, φ y < s i))).card = b.val - a.val := by
          have hbij : (Finset.univ.filter (fun i : Fin m =>
              (∃ x ∈ F, s i < φ x) ∧ (∃ y ∈ F, φ y < s i))).card =
              (Finset.Ico a.val b.val).card := by
            refine Finset.card_nbij (fun i : Fin m => i.val) ?_ ?_ ?_
            · intro i hi
              rw [Finset.mem_coe, Finset.mem_Ico]
              exact (hmid_iff i).mp (Finset.mem_filter.mp hi).2
            · intro i₁ _ i₂ _ h; exact Fin.ext h
            · intro k hk
              rw [Finset.mem_coe, Finset.mem_Ico] at hk
              have hkm : k < m := by omega
              exact ⟨⟨k, hkm⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (hmid_iff ⟨k, hkm⟩).mpr hk⟩), rfl⟩
          rw [hbij, Nat.card_Ico]
        have hcard_int :
            (intIdx.filter (fun j : Fin (m + 1) =>
              (∃ x ∈ F, tEmb j < φ x) ∧ (∃ y ∈ F, φ y < tEmb j))).card = b.val - a.val - 1 := by
          have hbij : (intIdx.filter (fun j : Fin (m + 1) =>
              (∃ x ∈ F, tEmb j < φ x) ∧ (∃ y ∈ F, φ y < tEmb j))).card =
              (Finset.Ioo a.val b.val).card := by
            refine Finset.card_nbij (fun j : Fin (m + 1) => j.val) ?_ ?_ ?_
            · intro j hj
              rw [Finset.mem_coe, Finset.mem_Ioo]
              have hjm := Finset.mem_filter.mp hj
              exact (hint_iff j).mp ⟨hjm.1, hjm.2⟩
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro k hk
              rw [Finset.mem_coe, Finset.mem_Ioo] at hk
              have hkm : k < m + 1 := by omega
              have hcond := (hint_iff ⟨k, hkm⟩).mpr hk
              exact ⟨⟨k, hkm⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hcond.1, hcond.2⟩), rfl⟩
          rw [hbij, Nat.card_Ioo]
        rw [hcard_mid, hcard_int]
        by_cases hcard1 : F.card = 1
        · rw [if_pos hcard1]
          have hab_eq : a = b := by
            have hveq : vOf a = vOf b :=
              Finset.card_le_one.mp (le_of_eq hcard1) (vOf a) ha_mem (vOf b) hb_mem
            exact tEmb.injective (by rw [← hvOf_phi a, ← hvOf_phi b, hveq])
          simp [hab_eq]
        · rw [if_neg hcard1]
          have hab_lt : a.val < b.val := by
            refine lt_of_le_of_ne hab_le ?_
            intro heq
            have hab_eq : a = b := Fin.ext heq
            have hsing : F = {vOf a} := by
              ext v
              simp only [Finset.mem_singleton]
              constructor
              · intro hv
                have hb' := hbound v hv
                rw [← hab_eq] at hb'
                have hphi : φ v = φ (vOf a) := by
                  rw [hvOf_phi]; exact le_antisymm hb'.2 hb'.1
                exact hinj (hFsub hv) (hvOf_mem a) hphi
              · rintro rfl; exact ha_mem
            exact hcard1 (by rw [hsing, Finset.card_singleton])
          have hsub_one : ((b.val - a.val : ℕ) : ℤ) - ((b.val - a.val - 1 : ℕ) : ℤ) = 1 := by
            omega
          calc ((b.val - a.val : ℕ) : ℤ) * (-1 : ℤ) ^ faceDim F -
                ((b.val - a.val - 1 : ℕ) : ℤ) * (-1 : ℤ) ^ faceDim F
              = (((b.val - a.val : ℕ) : ℤ) - ((b.val - a.val - 1 : ℕ) : ℤ)) *
                  (-1 : ℤ) ^ faceDim F := by ring
            _ = (-1 : ℤ) ^ faceDim F := by rw [hsub_one, one_mul]
      rw [Finset.sum_congr rfl hcoeff] at htele_lhs
      -- Count `vertFaces`: bijection with `S₀` (size `m + 1`)
      have hvert_sum : ∑ F ∈ vertFaces, (-1 : ℤ) ^ faceDim F = (m + 1 : ℤ) := by
        have hterm : ∀ F ∈ vertFaces, (-1 : ℤ) ^ faceDim F = 1 := by
          intro F hF
          rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hF).2 with ⟨v, rfl⟩
          rw [faceDim_singleton]; norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard_vf : vertFaces.card = S₀.card := by
          refine Finset.card_nbij (fun v => ({v} : Finset (Fin n → ℝ))) ?_ ?_ ?_ |>.symm
          · intro v hv
            rw [Finset.mem_coe]
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty v,
                mem_facesFinset.mpr (hvert v hv)⟩, Finset.card_singleton v⟩
          · intro v₁ _ v₂ _ h
            exact Finset.singleton_injective h
          · intro F hF
            rw [Finset.mem_coe] at hF
            have hFm := Finset.mem_filter.mp hF
            rcases Finset.card_eq_one.mp hFm.2 with ⟨v, rfl⟩
            have hvS₀ : v ∈ S₀ :=
              isFace_subset (mem_facesFinset.mp (Finset.mem_erase.mp hFm.1).2)
                (Finset.mem_singleton_self v)
            exact ⟨v, Finset.mem_coe.mpr hvS₀, rfl⟩
        rw [hcard_vf]
        omega
      -- Combine `vertFaces` and `nonVertFaces`
      have htotal : ∑ F ∈ neFaces, (-1 : ℤ) ^ faceDim F =
          (∑ F ∈ vertFaces, (-1 : ℤ) ^ faceDim F) +
          (∑ F ∈ neFaces, if F.card = 1 then 0 else (-1 : ℤ) ^ faceDim F) := by
        rw [← Finset.sum_filter_add_sum_filter_not neFaces (fun F => F.card = 1)]
        congr 1
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      rw [htotal, hvert_sum, htele_lhs]
      ring

/-- Euler–Poincaré formula for any nonempty finite point set in any finite-dimensional real
vector space. -/
lemma euler_faces {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    [FiniteDimensional ℝ V]
    (S : Finset V) (hS : S.Nonempty) :
    ∑ F ∈ (facesFinset S).erase ∅, (-1 : ℤ) ^ faceDim F = 1 := by
  let b := Module.finBasis ℝ V
  let e : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := b.equivFun
  have hSe : (S.image e).Nonempty := hS.image e
  have hfin := euler_faces_fin (faceDim (S.image e)) (S.image e) hSe rfl
  trans (∑ F ∈ (facesFinset (S.image e)).erase ∅, (-1 : ℤ) ^ faceDim F)
  swap
  · exact hfin
  refine Finset.sum_nbij (fun F => F.image e) ?_ ?_ ?_ ?_
  · intro F hF
    rw [Finset.mem_erase, mem_facesFinset] at hF ⊢
    exact ⟨by simp [hF.1], (linearMap_image_faces e S F).mp hF.2⟩
  · intro F₁ _ F₂ _ heq
    dsimp only at heq
    ext v
    have hmem : e v ∈ F₁.image e ↔ e v ∈ F₂.image e := by rw [heq]
    simpa [e.injective.eq_iff] using hmem
  · intro G hG
    rw [Finset.mem_coe, Finset.mem_erase, mem_facesFinset] at hG
    set F := G.image e.symm
    have hFe : F.image e = G := by
      ext w
      simp [F, Finset.mem_image]
    have hFS : IsFace S F := (linearMap_image_faces e S F).mpr (by rw [hFe]; exact hG.2)
    have hFne : F ≠ ∅ := by
      intro h0
      rw [h0, Finset.image_empty] at hFe
      exact hG.1 hFe.symm
    exact ⟨F, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hFne, mem_facesFinset.mpr hFS⟩), hFe⟩
  · intro F _
    rw [faceDim_image_equiv e F]

/-- Signed rank sum over all faces of a nonempty finite point set is `0`. -/
lemma sum_faceRank_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    [FiniteDimensional ℝ V]
    (S : Finset V) (hS : S.Nonempty) :
    ∑ F : Faces S, (-1 : ℤ) ^ faceRank F.1 = 0 := by
  have h1 : ∑ F : Faces S, (-1 : ℤ) ^ faceRank F.1 =
      ∑ F ∈ facesFinset S, (-1 : ℤ) ^ faceRank F := by
    refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
    · intro F _; exact mem_facesFinset.mpr F.2
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro F hF
      rw [Finset.mem_coe, mem_facesFinset] at hF
      exact ⟨⟨F, hF⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro _ _; rfl
  rw [h1]
  have h0_mem : (∅ : Finset V) ∈ facesFinset S := mem_facesFinset.mpr (isFace_empty S)
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have h0_rank : (-1 : ℤ) ^ faceRank (∅ : Finset V) = 1 := by simp [faceRank]
  rw [h0_rank]
  have hne : ∑ F ∈ (facesFinset S).erase ∅, (-1 : ℤ) ^ faceRank F =
      - ∑ F ∈ (facesFinset S).erase ∅, (-1 : ℤ) ^ faceDim F := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun F hF => ?_
    have hFne : F ≠ ∅ := (Finset.mem_erase.mp hF).1
    simp only [faceRank, hFne, ↓reduceIte, pow_succ]
    ring
  rw [hne, euler_faces S hS]
  ring

/-- The face lattice `Faces S` of any finite point set `S` in a finite-dimensional real vector
space is Eulerian. -/
theorem eulerian_faces {V : Type} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    [FiniteDimensional ℝ V]
    (S : Finset V) : OMA.S_mo_385134.Eulerian (Faces S) := by
  refine ⟨fun F => faceRank F.1, fun A B hcov => graded_faces hcov, ?_⟩
  intro A B hAB
  -- Show signed rank sum over `[A, B]` is `0`
  have hsum0 : ∑ F ∈ Finset.Icc A B, (-1 : ℤ) ^ faceRank F.1 = 0 := by
    by_cases hA : A.1 = ∅
    · -- `[∅, B] ≃ Faces B.1`
      have hBne : B.1.Nonempty := by
        obtain ⟨v, hvB, _⟩ := Finset.exists_of_ssubset hAB
        exact ⟨v, hvB⟩
      have heq : ∑ F ∈ Finset.Icc A B, (-1 : ℤ) ^ faceRank F.1 =
          ∑ G : Faces B.1, (-1 : ℤ) ^ faceRank G.1 := by
        let mapFn : Faces S → Faces B.1 := fun F =>
          if h : F ≤ B then ⟨F.1, isFace_of_subset F.2 h (isFace_subset B.2)⟩
          else ⟨B.1, isFace_self B.1⟩
        refine Finset.sum_nbij mapFn ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro F₁ h₁ F₂ h₂ heq'
          have h1 : F₁ ≤ B := (Finset.mem_Icc.mp (Finset.mem_coe.mp h₁)).2
          have h2 : F₂ ≤ B := (Finset.mem_Icc.mp (Finset.mem_coe.mp h₂)).2
          have hval : (mapFn F₁).1 = (mapFn F₂).1 := congr_arg Subtype.val heq'
          simp only [mapFn, dif_pos h1, dif_pos h2] at hval
          exact Subtype.ext hval
        · intro G _
          have hGS : IsFace S G.1 := isFace_trans B.2 G.2
          let F : Faces S := ⟨G.1, hGS⟩
          have hAF : A ≤ F := by change A.1 ⊆ G.1; rw [hA]; exact empty_subset _
          have hFB : F ≤ B := isFace_subset G.2
          refine ⟨F, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hAF, hFB⟩), ?_⟩
          apply Subtype.ext
          simp only [mapFn, dif_pos hFB, F]
        · intro F hF
          have hFB : F ≤ B := (Finset.mem_Icc.mp hF).2
          simp only [mapFn, dif_pos hFB]
      rw [heq]
      exact sum_faceRank_eq_zero B.1 hBne
    · -- Nonempty `A < B`: use quotient interval equivalence
      obtain ⟨W, _, _, _, _, S', hS'ne, e, hrank⟩ :=
        interval_equiv_faces_nonempty (nonempty_iff_ne_empty.mpr hA) hAB
      have h1 : ∑ F ∈ Finset.Icc A B, (-1 : ℤ) ^ faceRank F.1 =
          ∑ F : {F : Faces S // A ≤ F ∧ F ≤ B}, (-1 : ℤ) ^ faceRank F.1.1 := by
        refine (Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_).symm
        · intro F _; exact Finset.mem_Icc.mpr F.2
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro F hF
          rw [Finset.mem_coe, Finset.mem_Icc] at hF
          exact ⟨⟨F, hF⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro _ _; rfl
      rw [h1]
      have h2 : ∑ F : {F : Faces S // A ≤ F ∧ F ≤ B}, (-1 : ℤ) ^ faceRank F.1.1 =
          (-1 : ℤ) ^ faceRank A.1 * ∑ G : Faces S', (-1 : ℤ) ^ faceRank G.1 := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv e _ _ fun F => ?_
        rw [hrank F, pow_add]
      rw [h2, sum_faceRank_eq_zero S' hS'ne, mul_zero]
  -- Convert `∑_{x ∈ Icc A B} (-1)^{ρ x} = 0` to `ncard` equality
  set ev := (Finset.Icc A B).filter (fun x => Even (faceRank x.1))
  set od := (Finset.Icc A B).filter (fun x => Odd (faceRank x.1))
  have hsum_split : ∑ x ∈ Finset.Icc A B, (-1 : ℤ) ^ faceRank x.1 =
      (ev.card : ℤ) - (od.card : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc A B) (fun x => Even (faceRank x.1))]
    have hnot : (Finset.Icc A B).filter (fun x => ¬ Even (faceRank x.1)) = od := by
      ext x
      simp only [od, Finset.mem_filter, Nat.not_even_iff_odd]
    rw [hnot]
    have hev : ∑ x ∈ ev, (-1 : ℤ) ^ faceRank x.1 = (ev.card : ℤ) := by
      have : ∀ x ∈ ev, (-1 : ℤ) ^ faceRank x.1 = 1 := fun x hx =>
        Even.neg_one_pow (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hod : ∑ x ∈ od, (-1 : ℤ) ^ faceRank x.1 = -(od.card : ℤ) := by
      have : ∀ x ∈ od, (-1 : ℤ) ^ faceRank x.1 = -1 := fun x hx =>
        Odd.neg_one_pow (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [hev, hod]; ring
  have hcard_eq : ev.card = od.card := by omega
  have hev_set : {x : Faces S | A ≤ x ∧ x ≤ B ∧ Even (faceRank x.1)} = (ev : Set (Faces S)) := by
    ext x
    simp only [ev, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq, and_assoc]
  have hod_set : {x : Faces S | A ≤ x ∧ x ≤ B ∧ Odd (faceRank x.1)} = (od : Set (Faces S)) := by
    ext x
    simp only [od, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq, and_assoc]
  rw [hev_set, hod_set, Set.ncard_coe_finset, Set.ncard_coe_finset, hcard_eq]

end EulerPoincare

/-! ### Part 4: Embedding any finite lattice into `Faces S` -/

section Embedding

variable {L : Type} [Lattice L] [Fintype L]

private noncomputable def cardDown (z : L) : ℕ :=
  (Finset.univ.filter (· ≤ z)).card

private lemma cardDown_lt_of_lt {y z : L} (hyz : y < z) : cardDown y < cardDown z := by
  unfold cardDown
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact le_trans hx (le_of_lt hyz)
  · intro heq
    have hz : z ∈ Finset.univ.filter (· ≤ z) := by simp
    rw [← heq] at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact not_le_of_gt hyz hz

private noncomputable def topL (hL : Nonempty L) : L :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hL) id

private lemma le_topL (hL : Nonempty L) (x : L) : x ≤ topL hL :=
  Finset.le_sup' id (Finset.mem_univ x)

private noncomputable def basePt (hL : Nonempty L) (x : L) : {m : L // m ≠ topL hL} → ℝ :=
  fun m => if x ≤ m.1 then 0 else 1

private noncomputable def pairsOf (z : L) : Finset (L × L) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun xy => xy.1 ⊔ xy.2 = z ∧ xy.1 ≠ z ∧ xy.2 ≠ z)

private noncomputable def vertsAtStep (hL : Nonempty L) (z : L)
    (prev : Finset ({m : L // m ≠ topL hL} → ℝ)) :
    Finset ({m : L // m ≠ topL hL} → ℝ) :=
  let Vcur := insert (basePt hL z) prev
  let A : {m : L // m ≠ topL hL} → ℝ := ((Vcur.card : ℝ)⁻¹) • ∑ u ∈ Vcur, u
  let C : ℝ := 1 + ∑ u ∈ Vcur, ∑ m : {m : L // m ≠ topL hL}, |u m|
  let ε : ℝ := (4 * C)⁻¹
  let w : L × L → ({m : L // m ≠ topL hL} → ℝ) := fun xy =>
    (1 - ε)⁻¹ • ((1 / 2 : ℝ) • basePt hL xy.1 + (1 / 2 : ℝ) • basePt hL xy.2 - ε • A)
  insert (basePt hL z) ((pairsOf z).image w)

private noncomputable def vertsAt (hL : Nonempty L) (z : L) :
    Finset ({m : L // m ≠ topL hL} → ℝ) :=
  let prev : Finset ({m : L // m ≠ topL hL} → ℝ) :=
    (Finset.univ.filter (· < z)).attach.biUnion (fun y =>
      have : cardDown y.1 < cardDown z := cardDown_lt_of_lt (Finset.mem_filter.mp y.2).2
      vertsAt hL y.1)
  vertsAtStep hL z prev
termination_by cardDown z

private lemma vertsAt_eq (hL : Nonempty L) (z : L) :
    vertsAt hL z = vertsAtStep hL z ((Finset.univ.filter (· < z)).biUnion (vertsAt hL)) := by
  rw [vertsAt]
  congr 1
  ext v
  simp

private lemma basePt_mem_vertsAt (hL : Nonempty L) (z : L) :
    basePt hL z ∈ vertsAt hL z := by
  rw [vertsAt_eq]
  exact Finset.mem_insert_self _ _

private lemma vertsAt_spec (hL : Nonempty L) (z : L) :
    ∀ v ∈ vertsAt hL z, ∀ m : {m : L // m ≠ topL hL},
      (z ≤ m.1 → v m = 0) ∧ (¬ z ≤ m.1 → 0 < v m) := by
  induction hcd : cardDown z using Nat.strong_induction_on generalizing z with
  | _ k ih =>
    have ih_lt : ∀ y < z, ∀ v ∈ vertsAt hL y, ∀ m : {m : L // m ≠ topL hL},
        (y ≤ m.1 → v m = 0) ∧ (¬ y ≤ m.1 → 0 < v m) := fun y hyz =>
      ih (cardDown y) (hcd ▸ cardDown_lt_of_lt hyz) y rfl
    rw [vertsAt_eq hL z]
    unfold vertsAtStep
    dsimp only
    set prev := (Finset.univ.filter (· < z)).biUnion (vertsAt hL)
    set Vcur := insert (basePt hL z) prev
    set A : {m : L // m ≠ topL hL} → ℝ := ((Vcur.card : ℝ)⁻¹) • ∑ u ∈ Vcur, u
    set C : ℝ := 1 + ∑ u ∈ Vcur, ∑ m : {m : L // m ≠ topL hL}, |u m|
    set ε : ℝ := (4 * C)⁻¹
    have hC_ge1 : 1 ≤ C := by
      dsimp [C]
      have : 0 ≤ ∑ u ∈ Vcur, ∑ m : {m : L // m ≠ topL hL}, |u m| :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      linarith
    have hε_pos : 0 < ε := inv_pos.mpr (by linarith)
    have hε_le : ε ≤ 1 / 4 := by
      dsimp [ε]
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h1mε_pos : 0 < 1 - ε := by linarith
    have hVcur_card : (1 : ℝ) ≤ Vcur.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨basePt hL z, Finset.mem_insert_self _ _⟩
    have hA_bound : ∀ m, |A m| ≤ C := by
      intro m
      have h1 : A m = (Vcur.card : ℝ)⁻¹ * ∑ u ∈ Vcur, u m := by
        simp [A, Finset.sum_apply]
      rw [h1, abs_mul, abs_inv, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Vcur.card)]
      have h2 : |∑ u ∈ Vcur, u m| ≤ ∑ u ∈ Vcur, |u m| := Finset.abs_sum_le_sum_abs _ _
      have h3 : ∑ u ∈ Vcur, |u m| ≤ ∑ u ∈ Vcur, ∑ m' : {m : L // m ≠ topL hL}, |u m'| :=
        Finset.sum_le_sum (fun u _ =>
          Finset.single_le_sum (fun m' _ => abs_nonneg (u m')) (Finset.mem_univ m))
      have h4 : (Vcur.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hVcur_card
      calc (Vcur.card : ℝ)⁻¹ * |∑ u ∈ Vcur, u m|
          ≤ 1 * ∑ u ∈ Vcur, |u m| :=
            mul_le_mul h4 h2 (abs_nonneg _) zero_le_one
        _ ≤ C := by dsimp [C]; linarith
    intro v hv m
    rcases Finset.mem_insert.mp hv with rfl | hmem
    · simp only [basePt]
      split_ifs with h
      · exact ⟨fun _ => rfl, fun hn => absurd h hn⟩
      · exact ⟨fun h' => absurd h' h, fun _ => zero_lt_one⟩
    · rcases Finset.mem_image.mp hmem with ⟨⟨x, y⟩, hxy, rfl⟩
      have hxy' := (Finset.mem_filter.mp hxy).2
      have hsup : x ⊔ y = z := hxy'.1
      have hxz : x ≤ z := hsup ▸ le_sup_left
      have hyz : y ≤ z := hsup ▸ le_sup_right
      constructor
      · intro hzm
        have hxm : x ≤ m.1 := le_trans hxz hzm
        have hym : y ≤ m.1 := le_trans hyz hzm
        have hpx : basePt hL x m = 0 := by simp [basePt, hxm]
        have hpy : basePt hL y m = 0 := by simp [basePt, hym]
        have hAm : A m = 0 := by
          have h1 : A m = (Vcur.card : ℝ)⁻¹ * ∑ u ∈ Vcur, u m := by
            simp [A, Finset.sum_apply]
          rw [h1]
          have hsum0 : ∑ u ∈ Vcur, u m = 0 := by
            refine Finset.sum_eq_zero fun u hu => ?_
            rcases Finset.mem_insert.mp hu with rfl | huprev
            · simp [basePt, hzm]
            · rcases Finset.mem_biUnion.mp huprev with ⟨y', hy', huy'⟩
              have hy'z : y' < z := (Finset.mem_filter.mp hy').2
              exact (ih_lt y' hy'z u huy' m).1 (le_trans (le_of_lt hy'z) hzm)
          rw [hsum0, mul_zero]
        change (1 - ε)⁻¹ * ((1 / 2 : ℝ) * basePt hL x m + (1 / 2 : ℝ) * basePt hL y m - ε * A m) = 0
        rw [hpx, hpy, hAm]
        ring
      · intro hzm
        have hor : ¬ x ≤ m.1 ∨ ¬ y ≤ m.1 := by
          by_contra hboth
          push Not at hboth
          exact hzm (hsup ▸ sup_le hboth.1 hboth.2)
        have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * basePt hL x m + (1 / 2 : ℝ) * basePt hL y m := by
          have hxnn : (0 : ℝ) ≤ basePt hL x m := by simp only [basePt]; split_ifs <;> norm_num
          have hynn : (0 : ℝ) ≤ basePt hL y m := by simp only [basePt]; split_ifs <;> norm_num
          rcases hor with hxnot | hynot
          · have : basePt hL x m = 1 := by simp [basePt, hxnot]
            linarith
          · have : basePt hL y m = 1 := by simp [basePt, hynot]
            linarith
        have hεA : ε * A m ≤ 1 / 4 := by
          have h1 : ε * A m ≤ ε * |A m| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε_pos)
          have h2 : ε * |A m| ≤ ε * C := mul_le_mul_of_nonneg_left (hA_bound m) (le_of_lt hε_pos)
          have h3 : ε * C = 1 / 4 := by
            dsimp [ε]; field_simp
          linarith
        change 0 < (1 - ε)⁻¹ * ((1 / 2 : ℝ) * basePt hL x m + (1 / 2 : ℝ) * basePt hL y m - ε * A m)
        exact mul_pos (inv_pos.mpr h1mε_pos) (by linarith)

/-- Every nonempty finite lattice `L` embeds as a sublattice into `Faces S` for an explicit finite
point set `S` in a finite-dimensional real vector space. -/
theorem lattice_embed_faces (L : Type) [Lattice L] [Fintype L] (hL : Nonempty L) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : DecidableEq V)
      (_ : FiniteDimensional ℝ V)
      (S : Finset V) (f : LatticeHom L (Faces S)),
      Function.Injective f := by
  let M := {m : L // m ≠ topL hL}
  let V := M → ℝ
  let S : Finset V := Finset.univ.biUnion (vertsAt hL)
  have hS_nonneg : ∀ v ∈ S, ∀ m : M, 0 ≤ v m := by
    intro v hv m
    rcases Finset.mem_biUnion.mp hv with ⟨z, _, hvz⟩
    have hspec := vertsAt_spec hL z v hvz m
    by_cases h : z ≤ m.1
    · rw [hspec.1 h]
    · exact le_of_lt (hspec.2 h)
  let fSet : L → Finset V := fun x => S.filter (fun v => ∀ m : M, x ≤ m.1 → v m = 0)
  have hfSet_face : ∀ x : L, IsFace S (fSet x) := by
    intro x
    let ℓ : V →ₗ[ℝ] ℝ :=
      { toFun := fun v => - ∑ m ∈ Finset.univ.filter (fun m : M => x ≤ m.1), v m
        map_add' := fun u v => by
          change - ∑ m ∈ Finset.univ.filter (fun m : M => x ≤ m.1), (u m + v m) = _
          rw [Finset.sum_add_distrib, neg_add]
        map_smul' := fun r v => by
          change - ∑ m ∈ Finset.univ.filter (fun m : M => x ≤ m.1), (r * v m) =
            r * (- ∑ m ∈ Finset.univ.filter (fun m : M => x ≤ m.1), v m)
          rw [← Finset.mul_sum, mul_neg] }
    refine Or.inr ⟨ℓ, 0, ?_, ?_⟩
    · intro v hv
      change - ∑ m ∈ Finset.univ.filter (fun m : M => x ≤ m.1), v m ≤ 0
      have hnn : 0 ≤ ∑ m ∈ Finset.univ.filter (fun m : M => x ≤ m.1), v m :=
        Finset.sum_nonneg (fun m _ => hS_nonneg v hv m)
      linarith
    · ext v
      simp only [fSet, Finset.mem_filter]
      constructor
      · rintro ⟨hvS, hv0⟩
        refine ⟨hvS, ?_⟩
        change - ∑ m ∈ Finset.univ.filter (fun m : M => x ≤ m.1), v m = 0
        rw [neg_eq_zero]
        exact Finset.sum_eq_zero fun m hm => hv0 m (Finset.mem_filter.mp hm).2
      · rintro ⟨hvS, hℓ0⟩
        refine ⟨hvS, ?_⟩
        change - ∑ m ∈ Finset.univ.filter (fun m : M => x ≤ m.1), v m = 0 at hℓ0
        rw [neg_eq_zero] at hℓ0
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => hS_nonneg v hvS m)).mp hℓ0
        intro m hxm
        exact hzero m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hxm⟩)
  have hmem_fSet : ∀ (x z : L) (v : V), v ∈ vertsAt hL z → (v ∈ fSet x ↔ z ≤ x) := by
    intro x z v hvz
    have hvS : v ∈ S := Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z, hvz⟩
    simp only [fSet, Finset.mem_filter, hvS, true_and]
    constructor
    · intro h
      by_cases hx : x = topL hL
      · rw [hx]; exact le_topL hL z
      · have hv0 : v ⟨x, hx⟩ = 0 := h ⟨x, hx⟩ le_rfl
        by_contra hnz
        have hpos := (vertsAt_spec hL z v hvz ⟨x, hx⟩).2 hnz
        linarith
    · intro hzx m hxm
      exact (vertsAt_spec hL z v hvz m).1 (le_trans hzx hxm)
  let fFun : L → Faces S := fun x => ⟨fSet x, hfSet_face x⟩
  have hf_inf : ∀ x y : L, fFun (x ⊓ y) = fFun x ⊓ fFun y := by
    intro x y
    apply Subtype.ext
    change fSet (x ⊓ y) = fSet x ∩ fSet y
    ext v
    by_cases hvS : v ∈ S
    · rcases Finset.mem_biUnion.mp hvS with ⟨z, _, hvz⟩
      simp only [Finset.mem_inter, hmem_fSet _ z v hvz, le_inf_iff]
    · have h1 : v ∉ fSet (x ⊓ y) := fun h => hvS (filter_subset _ _ h)
      have h2 : v ∉ fSet x ∩ fSet y := fun h => hvS (filter_subset _ _ (Finset.mem_inter.mp h).1)
      simp [h1, h2]
  have hf_mono : Monotone fFun := by
    intro x y hxy
    rw [faces_le_iff]
    intro v hv
    have hvS : v ∈ S := filter_subset _ _ hv
    rcases Finset.mem_biUnion.mp hvS with ⟨z, _, hvz⟩
    exact (hmem_fSet y z v hvz).mpr (le_trans ((hmem_fSet x z v hvz).mp hv) hxy)
  have hf_sup : ∀ x y : L, fFun (x ⊔ y) = fFun x ⊔ fFun y := by
    intro x y
    apply le_antisymm
    · set G := fFun x ⊔ fFun y
      have hxG : fFun x ≤ G := le_sup_left
      have hyG : fFun y ≤ G := le_sup_right
      by_cases hxy : x ≤ y
      · rw [sup_eq_right.mpr hxy]; exact hyG
      by_cases hyx : y ≤ x
      · rw [sup_eq_left.mpr hyx]; exact hxG
      set z := x ⊔ y
      have hxz_ne : x ≠ z := fun h => hyx (h.symm ▸ le_sup_right)
      have hyz_ne : y ≠ z := fun h => hxy (h.symm ▸ le_sup_left)
      have hpair : (x, y) ∈ pairsOf z :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          rfl, hxz_ne, hyz_ne⟩
      have hpxG : basePt hL x ∈ G.1 :=
        hxG ((hmem_fSet x x _ (basePt_mem_vertsAt hL x)).mpr le_rfl)
      have hpyG : basePt hL y ∈ G.1 :=
        hyG ((hmem_fSet y y _ (basePt_mem_vertsAt hL y)).mpr le_rfl)
      rcases G.2 with hG0 | ⟨ℓ, c, hℓ, hGeq⟩
      · exact absurd (hG0 ▸ hpxG) (notMem_empty _)
      have hpxG' : basePt hL x ∈ S.filter (fun v => ℓ v = c) := hGeq ▸ hpxG
      have hpyG' : basePt hL y ∈ S.filter (fun v => ℓ v = c) := hGeq ▸ hpyG
      have hℓpx : ℓ (basePt hL x) = c := (Finset.mem_filter.mp hpxG').2
      have hℓpy : ℓ (basePt hL y) = c := (Finset.mem_filter.mp hpyG').2
      set prev := (Finset.univ.filter (· < z)).biUnion (vertsAt hL)
      set Vcur := insert (basePt hL z) prev
      set A : V := ((Vcur.card : ℝ)⁻¹) • ∑ u ∈ Vcur, u
      set C : ℝ := 1 + ∑ u ∈ Vcur, ∑ m : M, |u m|
      set ε : ℝ := (4 * C)⁻¹
      let w : L × L → V := fun xy =>
        (1 - ε)⁻¹ • ((1 / 2 : ℝ) • basePt hL xy.1 + (1 / 2 : ℝ) • basePt hL xy.2 - ε • A)
      have hverts_z : vertsAt hL z = insert (basePt hL z) ((pairsOf z).image w) :=
        vertsAt_eq hL z
      have hC_ge1 : 1 ≤ C := by
        dsimp [C]
        have hnn : 0 ≤ ∑ u ∈ Vcur, ∑ m : M, |u m| :=
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        linarith
      have hε_pos : 0 < ε := inv_pos.mpr (by linarith)
      have h1mε_pos : 0 < 1 - ε := by
        have : ε ≤ 1 / 4 := by
          dsimp [ε]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        linarith
      have hVcur_sub_S : Vcur ⊆ S := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huprev
        · exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z, basePt_mem_vertsAt hL z⟩
        · rcases Finset.mem_biUnion.mp huprev with ⟨y', _, huy'⟩
          exact Finset.mem_biUnion.mpr ⟨y', Finset.mem_univ y', huy'⟩
      have hw_rel : ∀ xy : L × L,
          (1 - ε) • w xy + ε • A = (1 / 2 : ℝ) • basePt hL xy.1 + (1 / 2 : ℝ) • basePt hL xy.2 := by
        intro xy
        dsimp [w]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt h1mε_pos), one_smul, sub_add_cancel]
      have hℓA_le : ℓ A ≤ c := by
        have hVpos : (0 : ℝ) < Vcur.card := by
          exact_mod_cast Finset.card_pos.mpr ⟨basePt hL z, Finset.mem_insert_self _ _⟩
        have h1 : ℓ A = (Vcur.card : ℝ)⁻¹ * ∑ u ∈ Vcur, ℓ u := by
          simp [A, map_smul, map_sum, smul_eq_mul]
        rw [h1]
        have hsum : ∑ u ∈ Vcur, ℓ u ≤ ∑ _u ∈ Vcur, c :=
          Finset.sum_le_sum (fun u hu => hℓ u (hVcur_sub_S hu))
        simp only [Finset.sum_const, nsmul_eq_mul] at hsum
        have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hVpos))
        rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hVpos), one_mul] at this
      have hwxy_S : w (x, y) ∈ S :=
        Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z,
          hverts_z ▸ Finset.mem_insert_of_mem (mem_image_of_mem w hpair)⟩
      have hℓwxy_le : ℓ (w (x, y)) ≤ c := hℓ _ hwxy_S
      have hcomb : (1 - ε) * ℓ (w (x, y)) + ε * ℓ A = c := by
        have h := congr_arg ℓ (hw_rel (x, y))
        simp only [map_add, map_smul, smul_eq_mul, hℓpx, hℓpy] at h
        linarith
      have hℓA_eq : ℓ A = c := by nlinarith
      have hVcur_eq : ∀ u ∈ Vcur, ℓ u = c := by
        have hVpos : (0 : ℝ) < Vcur.card := by
          exact_mod_cast Finset.card_pos.mpr ⟨basePt hL z, Finset.mem_insert_self _ _⟩
        have h1 : ℓ A = (Vcur.card : ℝ)⁻¹ * ∑ u ∈ Vcur, ℓ u := by
          simp [A, map_smul, map_sum, smul_eq_mul]
        rw [h1] at hℓA_eq
        have hsum_eq : ∑ u ∈ Vcur, ℓ u = Vcur.card * c := by
          have := congr_arg (fun t => (Vcur.card : ℝ) * t) hℓA_eq
          dsimp at this
          rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hVpos), one_mul] at this
        have hdiff0 : ∑ u ∈ Vcur, (c - ℓ u) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_eq, sub_self]
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg
          (fun u hu => sub_nonneg.mpr (hℓ u (hVcur_sub_S hu)))).mp hdiff0
        intro u hu
        linarith [hzero u hu]
      rw [faces_le_iff]
      intro v hv
      have hvS : v ∈ S := filter_subset _ _ hv
      rcases Finset.mem_biUnion.mp hvS with ⟨z', _, hvz'⟩
      have hz'le : z' ≤ z := (hmem_fSet z z' v hvz').mp hv
      rw [hGeq]
      refine Finset.mem_filter.mpr ⟨hvS, ?_⟩
      by_cases hz'eq : z' = z
      · subst hz'eq
        rw [hverts_z] at hvz'
        rcases Finset.mem_insert.mp hvz' with rfl | hmemw
        · exact hVcur_eq _ (Finset.mem_insert_self _ _)
        · rcases Finset.mem_image.mp hmemw with ⟨⟨x', y'⟩, hxy', rfl⟩
          have hxy'' := (Finset.mem_filter.mp hxy').2
          have hx'lt : x' < z := lt_of_le_of_ne (hxy''.1 ▸ le_sup_left) hxy''.2.1
          have hy'lt : y' < z := lt_of_le_of_ne (hxy''.1 ▸ le_sup_right) hxy''.2.2
          have hpx'_Vcur : basePt hL x' ∈ Vcur :=
            Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
              ⟨x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'lt⟩, basePt_mem_vertsAt hL x'⟩)
          have hpy'_Vcur : basePt hL y' ∈ Vcur :=
            Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
              ⟨y', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'lt⟩, basePt_mem_vertsAt hL y'⟩)
          have hℓx' := hVcur_eq _ hpx'_Vcur
          have hℓy' := hVcur_eq _ hpy'_Vcur
          have h := congr_arg ℓ (hw_rel (x', y'))
          simp only [map_add, map_smul, smul_eq_mul, hℓx', hℓy', hℓA_eq] at h
          nlinarith
      · have hz'lt : z' < z := lt_of_le_of_ne hz'le hz'eq
        have hvVcur : v ∈ Vcur :=
          Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨z', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'lt⟩, hvz'⟩)
        exact hVcur_eq v hvVcur
    · exact sup_le (hf_mono le_sup_left) (hf_mono le_sup_right)
  have hf_inj : Function.Injective fFun := by
    intro x y hxy
    have hfeq : fSet x = fSet y := congr_arg Subtype.val hxy
    have h1 : x ≤ y := by
      have hmem : basePt hL x ∈ fSet x :=
        (hmem_fSet x x _ (basePt_mem_vertsAt hL x)).mpr le_rfl
      have hmem' : basePt hL x ∈ fSet y := hfeq ▸ hmem
      exact (hmem_fSet y x _ (basePt_mem_vertsAt hL x)).mp hmem'
    have h2 : y ≤ x := by
      have hmem : basePt hL y ∈ fSet y :=
        (hmem_fSet y y _ (basePt_mem_vertsAt hL y)).mpr le_rfl
      have hmem' : basePt hL y ∈ fSet x := hfeq.symm ▸ hmem
      exact (hmem_fSet x y _ (basePt_mem_vertsAt hL y)).mp hmem'
    exact le_antisymm h1 h2
  exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, S,
    ⟨⟨fFun, hf_sup⟩, hf_inf⟩, hf_inj⟩

end Embedding

end OMA.P_mo_385134

theorem OMA.solution : type_of% @OMA.S_mo_385134.main := by
  intro L _ _
  by_cases hL : Nonempty L
  · obtain ⟨V, _, _, _, _, S, f, hinj⟩ := OMA.P_mo_385134.lattice_embed_faces L hL
    exact ⟨OMA.P_mo_385134.Faces S, inferInstance, inferInstance, f, hinj,
      OMA.P_mo_385134.eulerian_faces S⟩
  · have : IsEmpty L := not_nonempty_iff.mp hL
    refine ⟨Bool, inferInstance, inferInstance,
      ⟨⟨isEmptyElim, fun a => isEmptyElim a⟩, fun a => isEmptyElim a⟩,
      fun a => isEmptyElim a, ?_⟩
    refine ⟨fun b => if b then 1 else 0, ?_, ?_⟩
    · intro a b hcov
      cases a <;> cases b
      · exact absurd hcov.lt (lt_irrefl _)
      · rfl
      · exact absurd hcov.lt (by decide)
      · exact absurd hcov.lt (lt_irrefl _)
    · intro a b hlt
      cases a <;> cases b
      · exact absurd hlt (lt_irrefl _)
      · have h1 : {x : Bool | false ≤ x ∧ x ≤ true ∧ Even (if x then 1 else 0)} = {false} := by
          ext x; cases x <;> simp
        have h2 : {x : Bool | false ≤ x ∧ x ≤ true ∧ Odd (if x then 1 else 0)} = {true} := by
          ext x; cases x <;> simp
        rw [h1, h2, Set.ncard_singleton, Set.ncard_singleton]
      · exact absurd hlt (by decide)
      · exact absurd hlt (lt_irrefl _)
