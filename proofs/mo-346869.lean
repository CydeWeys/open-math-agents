import OMAStatements.S_mo_346869

/-!
Proof of MathOverflow 346869 (`OMA.S_mo_346869.main`).

Take `n = 3`, `d = 3`, and let `U ⊆ Forms 3 3` be the codimension-2 subspace of ternary cubics
whose first partial derivatives `∂F/∂x₁` and `∂F/∂x₂` vanish at `p = (1, 0, 0)`:
`U = ker Φ`, where `Φ(F) = ((∂F/∂x₁)(1, 0, 0), (∂F/∂x₂)(1, 0, 0))`.

1. `Φ` is surjective (hit by `X₀² X₁` and `X₀² X₂`), so `dim (Forms 3 3 / U) = 2 = d - 1`.
2. `U` is base-point free because `X₀³, X₁³, X₂³ ∈ U` never vanish simultaneously on `ℂ³ \ {0}`.
3. For any `L = (ℓ₀, ℓ₁)` with `aⱼ = ℓ₀(eⱼ)` and `bⱼ = ℓ₁(eⱼ)`, the pullback `Φ ∘ substitute L`
   factors as `M_L ∘ G_L`, where `M_L = [[a₁, b₁], [a₂, b₂]]` and `G_L(c) = (g_s(c), g_t(c))`
   gives the two partial derivatives of the binary cubic `g(s, t) = ∑ cᵢ s^{3-i} tⁱ` at
   `z = (a₀, b₀)`.
4. On the nonempty Zariski open set `{(a₁ b₂ - a₂ b₁) a₀ ≠ 0}`, both `M_L` and `G_L` are
   surjective, so `dim (U.comap (substitute L)) = 4 - 2 = 2`.
5. Conversely, whenever `dim (U.comap (substitute L)) = 2`, the composite `M_L ∘ G_L` must be
   surjective onto `ℂ²`; hence `M_L` is invertible and `(a₀, b₀) ≠ (0, 0)`. Thus every
   `c ∈ U.comap (substitute L)` satisfies `g_s(c) = g_t(c) = 0`, and Euler's identity
   `a₀ g_s(c) + b₀ g_t(c) = 3 · binaryValue c (a₀, b₀)` forces `binaryValue c (a₀, b₀) = 0`.
-/

namespace OMA.P_mo_346869

open OMA.S_mo_346869 MvPolynomial

/-- The point `(1, 0, 0) ∈ ℂ³`. -/
def pt0 : Fin 3 → ℂ := fun j => if j = 0 then 1 else 0

/-- Map `Fin 2` to the coordinate indices `1, 2 : Fin 3`. -/
def varIdx (k : Fin 2) : Fin 3 := if k = 0 then 1 else 2

/-- The linear functional `F ↦ (∂F/∂x₁ (1,0,0), ∂F/∂x₂ (1,0,0))` on ternary cubics. -/
noncomputable def phiLin : Forms 3 3 →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun F k := eval pt0 (pderiv (varIdx k) (F : MvPolynomial (Fin 3) ℂ))
  map_add' F G := by
    ext k
    simp [map_add]
  map_smul' a F := by
    ext k
    simp

/-- The codimension-2 subspace `U = ker phiLin ⊆ Forms 3 3`. -/
noncomputable def U : Submodule ℂ (Forms 3 3) := LinearMap.ker phiLin

lemma eval_pt0_X (j : Fin 3) : eval pt0 (X j : MvPolynomial (Fin 3) ℂ) = if j = 0 then 1 else 0 := by
  simp [pt0]

lemma eval_pt0_linForm (l : Fin 3 → ℂ) : eval pt0 (linForm l) = l 0 := by
  simp [linForm, Fin.sum_univ_three, pt0]

lemma pderiv_linForm (m : Fin 3) (l : Fin 3 → ℂ) :
    pderiv m (linForm l) = C (l m) := by
  simp only [linForm, map_sum, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul,
    mul_zero, add_zero]
  fin_cases m <;> simp [Fin.sum_univ_three]

lemma eval_pt0_pderiv_linForm (m : Fin 3) (l : Fin 3 → ℂ) :
    eval pt0 (pderiv m (linForm l)) = l m := by
  rw [pderiv_linForm, eval_C]

/-- Basis witness `X₀² X₁ ∈ Forms 3 3`. -/
noncomputable def witness1 : Forms 3 3 :=
  ⟨X 0 ^ 2 * X 1, by
    rw [mem_homogeneousSubmodule]
    have h0 : (X 0 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := isHomogeneous_X _ _
    have h1 : (X 1 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := isHomogeneous_X _ _
    simpa using (h0.pow 2).mul h1⟩

/-- Basis witness `X₀² X₂ ∈ Forms 3 3`. -/
noncomputable def witness2 : Forms 3 3 :=
  ⟨X 0 ^ 2 * X 2, by
    rw [mem_homogeneousSubmodule]
    have h0 : (X 0 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := isHomogeneous_X _ _
    have h2 : (X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := isHomogeneous_X _ _
    simpa using (h0.pow 2).mul h2⟩

lemma phiLin_witness1 : phiLin witness1 = fun k => if k = 0 then 1 else 0 := by
  ext k
  fin_cases k <;>
    simp [phiLin, witness1, varIdx, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pt0]

lemma phiLin_witness2 : phiLin witness2 = fun k => if k = 0 then 0 else 1 := by
  ext k
  fin_cases k <;>
    simp [phiLin, witness2, varIdx, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pt0]

lemma phiLin_surjective : Function.Surjective phiLin := by
  intro y
  refine ⟨y 0 • witness1 + y 1 • witness2, ?_⟩
  ext k
  fin_cases k <;> simp [map_add, map_smul, phiLin_witness1, phiLin_witness2]

lemma finrank_quot_U : Module.finrank ℂ (Forms 3 3 ⧸ U) = 2 := by
  have e := LinearMap.quotKerEquivOfSurjective phiLin phiLin_surjective
  rw [show U = LinearMap.ker phiLin from rfl, e.finrank_eq]
  simp

/-- Monomial cube `X_j^3 ∈ Forms 3 3`. -/
noncomputable def cubeForm (j : Fin 3) : Forms 3 3 :=
  ⟨X j ^ 3, by
    rw [mem_homogeneousSubmodule]
    have hj : (X j : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := isHomogeneous_X _ _
    simpa using hj.pow 3⟩

lemma cubeForm_mem_U (j : Fin 3) : cubeForm j ∈ U := by
  change phiLin (cubeForm j) = 0
  ext k
  fin_cases j <;> fin_cases k <;>
    simp [phiLin, cubeForm, varIdx, Derivation.leibniz_pow, pderiv_X, pt0]

lemma U_basepoint_free :
    ∀ x : Fin 3 → ℂ, x ≠ 0 → ∃ F ∈ U, eval x (F : MvPolynomial (Fin 3) ℂ) ≠ 0 := by
  intro x hx
  have ⟨j, hj⟩ : ∃ j : Fin 3, x j ≠ 0 := by
    by_contra hall
    exact hx (funext fun j => Classical.not_not.mp fun hne => hall ⟨j, hne⟩)
  refine ⟨cubeForm j, cubeForm_mem_U j, ?_⟩
  simp [cubeForm, pow_ne_zero 3 hj]

/-- The partial-derivative map `G_L(c) = (g_s(c)(a₀,b₀), g_t(c)(a₀,b₀))`. -/
def gradMap (L : Fin 2 → Fin 3 → ℂ) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun c k :=
    if k = 0 then
      3 * c 0 * L 0 0 ^ 2 + 2 * c 1 * L 0 0 * L 1 0 + c 2 * L 1 0 ^ 2
    else
      c 1 * L 0 0 ^ 2 + 2 * c 2 * L 0 0 * L 1 0 + 3 * c 3 * L 1 0 ^ 2
  map_add' c₁ c₂ := by
    ext k
    fin_cases k <;> dsimp <;> ring
  map_smul' a c := by
    ext k
    fin_cases k <;> dsimp <;> ring

/-- The `2 × 2` linear map `M_L = [[a₁, b₁], [a₂, b₂]]`. -/
def matMap (L : Fin 2 → Fin 3 → ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v k := L 0 (varIdx k) * v 0 + L 1 (varIdx k) * v 1
  map_add' u v := by
    ext k
    dsimp
    ring
  map_smul' a v := by
    ext k
    dsimp
    ring

lemma phiLin_comp_substitute (L : Fin 2 → Fin 3 → ℂ) :
    phiLin.comp (substitute L) = (matMap L).comp (gradMap L) := by
  apply LinearMap.ext
  intro c
  funext k
  simp only [LinearMap.comp_apply, substitute, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, map_sum, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have hsum :
      (∑ x : Fin (3 + 1), c x * phiLin (@substitutedTerm 3 3 L x) k) =
        c 0 * phiLin (@substitutedTerm 3 3 L 0) k +
        c 1 * phiLin (@substitutedTerm 3 3 L 1) k +
        c 2 * phiLin (@substitutedTerm 3 3 L 2) k +
        c 3 * phiLin (@substitutedTerm 3 3 L 3) k := by
    exact Fin.sum_univ_four _
  rw [hsum]
  have hterm (m : Fin 3) :
      eval pt0 (pderiv m (@substitutedTerm 3 3 L 0 : MvPolynomial (Fin 3) ℂ)) =
        3 * L 0 0 ^ 2 * L 0 m ∧
      eval pt0 (pderiv m (@substitutedTerm 3 3 L 1 : MvPolynomial (Fin 3) ℂ)) =
        2 * L 0 0 * L 1 0 * L 0 m + L 0 0 ^ 2 * L 1 m ∧
      eval pt0 (pderiv m (@substitutedTerm 3 3 L 2 : MvPolynomial (Fin 3) ℂ)) =
        L 1 0 ^ 2 * L 0 m + 2 * L 0 0 * L 1 0 * L 1 m ∧
      eval pt0 (pderiv m (@substitutedTerm 3 3 L 3 : MvPolynomial (Fin 3) ℂ)) =
        3 * L 1 0 ^ 2 * L 1 m := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [substitutedTerm, Derivation.leibniz_pow, eval_pt0_linForm, eval_pt0_pderiv_linForm]
      ring
    · simp [substitutedTerm, Derivation.leibniz, Derivation.leibniz_pow, eval_pt0_linForm,
        eval_pt0_pderiv_linForm]
      ring
    · simp [substitutedTerm, Derivation.leibniz, Derivation.leibniz_pow, eval_pt0_linForm,
        eval_pt0_pderiv_linForm]
      ring
    · simp [substitutedTerm, Derivation.leibniz_pow, eval_pt0_linForm, eval_pt0_pderiv_linForm]
      ring
  obtain ⟨h0, h1, h2, h3⟩ := hterm (varIdx k)
  change c 0 * eval pt0 (pderiv (varIdx k) (@substitutedTerm 3 3 L 0 : MvPolynomial (Fin 3) ℂ)) +
      c 1 * eval pt0 (pderiv (varIdx k) (@substitutedTerm 3 3 L 1 : MvPolynomial (Fin 3) ℂ)) +
      c 2 * eval pt0 (pderiv (varIdx k) (@substitutedTerm 3 3 L 2 : MvPolynomial (Fin 3) ℂ)) +
      c 3 * eval pt0 (pderiv (varIdx k) (@substitutedTerm 3 3 L 3 : MvPolynomial (Fin 3) ℂ)) =
    matMap L (gradMap L c) k
  rw [h0, h1, h2, h3]
  simp only [matMap, gradMap, LinearMap.coe_mk, AddHom.coe_mk]
  fin_cases k <;> simp <;> ring

lemma comap_U_eq_ker (L : Fin 2 → Fin 3 → ℂ) :
    U.comap (substitute L) = LinearMap.ker ((matMap L).comp (gradMap L)) := by
  rw [← phiLin_comp_substitute L]
  ext c
  simp [U]

lemma euler_identity (L : Fin 2 → Fin 3 → ℂ) (c : Fin 4 → ℂ) :
    L 0 0 * gradMap L c 0 + L 1 0 * gradMap L c 1 =
      3 * binaryValue c (fun i => L i 0) := by
  simp only [gradMap, LinearMap.coe_mk, AddHom.coe_mk, binaryValue]
  have hsum :
      (∑ i : Fin (3 + 1), c i * L 0 0 ^ (3 - i.val) * L 1 0 ^ i.val) =
        c 0 * L 0 0 ^ 3 * 1 + c 1 * L 0 0 ^ 2 * L 1 0 +
        c 2 * L 0 0 * L 1 0 ^ 2 + c 3 * 1 * L 1 0 ^ 3 := by
    rw [Fin.sum_univ_four]
    norm_num
  rw [hsum]
  norm_num
  ring

lemma gradMap_surjective_of_ne_zero (L : Fin 2 → Fin 3 → ℂ) (ha : L 0 0 ≠ 0) :
    Function.Surjective (gradMap L) := by
  intro w
  let c1 : ℂ := w 1 / L 0 0 ^ 2
  let c0 : ℂ := (w 0 - 2 * c1 * L 0 0 * L 1 0) / (3 * L 0 0 ^ 2)
  refine ⟨fun i => if i = 0 then c0 else if i = 1 then c1 else 0, ?_⟩
  ext k
  have hsq : L 0 0 ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have h3sq : 3 * L 0 0 ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hsq
  fin_cases k
  · simp only [Fin.zero_eta, gradMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, zero_mul, add_zero, c0]
    field_simp
    ring
  · simp only [Fin.mk_one, gradMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, mul_zero, zero_mul, add_zero, c1]
    field_simp

lemma matMap_surjective_of_det_ne_zero (L : Fin 2 → Fin 3 → ℂ)
    (hdet : L 0 1 * L 1 2 - L 0 2 * L 1 1 ≠ 0) :
    Function.Surjective (matMap L) := by
  intro w
  let det := L 0 1 * L 1 2 - L 0 2 * L 1 1
  refine ⟨fun i => if i = 0 then (L 1 2 * w 0 - L 1 1 * w 1) / det
                    else (-L 0 2 * w 0 + L 0 1 * w 1) / det, ?_⟩
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, matMap, varIdx, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue,
      ↓reduceIte, Fin.reduceEq]
    field_simp [det, hdet]
    ring
  · simp only [Fin.mk_one, matMap, varIdx, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue,
      ↓reduceIte, Fin.reduceEq]
    field_simp [det, hdet]
    ring

lemma generic_finrank_eq_two :
    Generic (fun L : Fin 2 → Fin 3 → ℂ => Module.finrank ℂ (U.comap (substitute L)) = 2) := by
  refine ⟨(X (0, 1) * X (1, 2) - X (0, 2) * X (1, 1)) * X (0, 0), ?_, ?_⟩
  · let L0 : Fin 2 → Fin 3 → ℂ := fun i j =>
      if i = 0 then (if j = 0 ∨ j = 1 then 1 else 0)
      else (if j = 2 then 1 else 0)
    refine ⟨L0, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : g 0 = 0 := by
        have := congrFun hg 0
        simpa [Fin.sum_univ_two, L0] using this
      have h2 : g 1 = 0 := by
        have := congrFun hg 2
        simpa [Fin.sum_univ_two, L0] using this
      fin_cases i
      · exact h0
      · exact h2
    · simp [L0, Function.uncurry]
  · intro L _ hq
    simp only [map_mul, map_sub, eval_X, Function.uncurry] at hq
    have hdet : L 0 1 * L 1 2 - L 0 2 * L 1 1 ≠ 0 := left_ne_zero_of_mul hq
    have ha0 : L 0 0 ≠ 0 := right_ne_zero_of_mul hq
    have hsurj : Function.Surjective ((matMap L).comp (gradMap L)) :=
      (matMap_surjective_of_det_ne_zero L hdet).comp (gradMap_surjective_of_ne_zero L ha0)
    have hker := LinearMap.finrank_range_add_finrank_ker ((matMap L).comp (gradMap L))
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← comap_U_eq_ker L] at hker
    have h2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := Module.finrank_fin_fun ℂ
    have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := Module.finrank_fin_fun ℂ
    rw [h2, h4] at hker
    exact Nat.add_left_cancel (hker.trans (by norm_num))

lemma always_common_zero (L : Fin 2 → Fin 3 → ℂ)
    (hdim : Module.finrank ℂ (U.comap (substitute L)) = 2) :
    ∃ z : Fin 2 → ℂ, z ≠ 0 ∧ ∀ c ∈ U.comap (substitute L), binaryValue c z = 0 := by
  have hker := LinearMap.finrank_range_add_finrank_ker ((matMap L).comp (gradMap L))
  rw [← comap_U_eq_ker L, hdim, Module.finrank_fin_fun] at hker
  have hrange_dim : Module.finrank ℂ (LinearMap.range ((matMap L).comp (gradMap L))) = 2 := by
    omega
  have htop : LinearMap.range ((matMap L).comp (gradMap L)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrange_dim, Module.finrank_fin_fun])
  have hmat_top : LinearMap.range (matMap L) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← htop]
    exact LinearMap.range_comp_le_range (gradMap L) (matMap L)
  have hmat_surj : Function.Surjective (matMap L) := LinearMap.range_eq_top.mp hmat_top
  have hmat_inj : Function.Injective (matMap L) :=
    LinearMap.injective_iff_surjective.mpr hmat_surj
  have hz : (fun i : Fin 2 => L i 0) ≠ 0 := by
    intro h0
    have ha : L 0 0 = 0 := congrFun h0 0
    have hb : L 1 0 = 0 := congrFun h0 1
    have hg0 : gradMap L = 0 := by
      ext c k
      fin_cases k <;> simp [gradMap, ha, hb]
    have hcomp0 : (matMap L).comp (gradMap L) = 0 := by
      rw [hg0, LinearMap.comp_zero]
    rw [hcomp0, LinearMap.range_zero, finrank_bot] at hrange_dim
    omega
  refine ⟨fun i => L i 0, hz, ?_⟩
  intro c hc
  rw [comap_U_eq_ker L, LinearMap.mem_ker, LinearMap.comp_apply] at hc
  have hg : gradMap L c = 0 := hmat_inj (by simpa using hc)
  have heul := euler_identity L c
  rw [hg] at heul
  simp only [Pi.zero_apply, mul_zero, add_zero] at heul
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp heul.symm).resolve_left h3

end OMA.P_mo_346869

open OMA.P_mo_346869 OMA.S_mo_346869 in
theorem OMA.solution : type_of% @OMA.S_mo_346869.main :=
  ⟨3, 3, by omega, by omega, U, finrank_quot_U, U_basepoint_free, generic_finrank_eq_two,
    fun L _ hdim => always_common_zero L hdim⟩
