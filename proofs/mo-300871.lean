import OMAStatements.S_mo_300871

open scoped Matrix Matrix.Norms.Elementwise

theorem OMA.solution : type_of% @OMA.S_mo_300871.main := by
  intro n m hnm E hE_inj
  have hker : LinearMap.ker (Matrix.toLin' E) = ⊥ := LinearMap.ker_eq_bot.mpr hE_inj
  obtain ⟨L_E, hLE⟩ := (Matrix.toLin' E).exists_leftInverse_of_injective hker
  let E_L : Matrix (Fin n) (Fin m) ℝ := LinearMap.toMatrix' L_E
  have hELE : E_L * E = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    simpa [E_L] using hLE
  have hEtELt : Eᵀ * E_Lᵀ = 1 := by
    have ht := congrArg Matrix.transpose hELE
    simpa [Matrix.transpose_mul] using ht
  have hEt_surj : Function.Surjective (Matrix.toLin' Eᵀ) := by
    intro y
    refine ⟨Matrix.toLin' E_Lᵀ y, ?_⟩
    change (Matrix.toLin' Eᵀ).comp (Matrix.toLin' E_Lᵀ) y = y
    rw [← Matrix.toLin'_mul, hEtELt, Matrix.toLin'_one]
    rfl
  have hrange : LinearMap.range (Matrix.toLin' Eᵀ) = ⊤ :=
    LinearMap.range_eq_top.mpr hEt_surj
  have hrk : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' Eᵀ)) = m - n := by
    have hsum := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' Eᵀ)
    rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_fin,
      Module.finrank_pi, Fintype.card_fin] at hsum
    omega
  have hfin_eq : Module.finrank ℝ (Fin (m - n) → ℝ) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' Eᵀ)) := by
    rw [Module.finrank_pi, Fintype.card_fin, hrk]
  let e_ker : (Fin (m - n) → ℝ) ≃ₗ[ℝ] LinearMap.ker (Matrix.toLin' Eᵀ) :=
    LinearEquiv.ofFinrankEq (Fin (m - n) → ℝ) (LinearMap.ker (Matrix.toLin' Eᵀ)) hfin_eq
  let π : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    LinearMap.id - (Matrix.toLin' E_Lᵀ).comp (Matrix.toLin' Eᵀ)
  have hπ_mem : ∀ v : Fin m → ℝ, π v ∈ LinearMap.ker (Matrix.toLin' Eᵀ) := by
    intro v
    rw [LinearMap.mem_ker]
    simp only [π, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    have hcomp : Matrix.toLin' Eᵀ (Matrix.toLin' E_Lᵀ (Matrix.toLin' Eᵀ v)) =
        Matrix.toLin' Eᵀ v := by
      change (Matrix.toLin' Eᵀ).comp (Matrix.toLin' E_Lᵀ) (Matrix.toLin' Eᵀ v) = _
      rw [← Matrix.toLin'_mul, hEtELt, Matrix.toLin'_one]
      rfl
    rw [hcomp, sub_self]
  let P : (Fin m → ℝ) →ₗ[ℝ] LinearMap.ker (Matrix.toLin' Eᵀ) :=
    π.codRestrict (LinearMap.ker (Matrix.toLin' Eᵀ)) hπ_mem
  have hP_id : ∀ v : LinearMap.ker (Matrix.toLin' Eᵀ), P (v : Fin m → ℝ) = v := by
    intro v
    ext j
    have hv : Matrix.toLin' Eᵀ (v : Fin m → ℝ) = 0 := LinearMap.mem_ker.mp v.2
    simp [P, π, hv]
  have hmul_ker : ∀ G : Matrix (Fin n) (Fin m) ℝ,
      G * E = 0 ↔ ∀ i : Fin n, G i ∈ LinearMap.ker (Matrix.toLin' Eᵀ) := by
    intro G
    constructor
    · intro hG i
      rw [LinearMap.mem_ker]
      ext j
      have hij := congrFun (congrFun hG i) j
      simp only [Matrix.mul_apply, Matrix.zero_apply] at hij
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply]
      simpa [mul_comm] using hij
    · intro hG
      ext i j
      have hi := congrFun (LinearMap.mem_ker.mp (hG i)) j
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply] at hi
      simp only [Matrix.mul_apply, Matrix.zero_apply]
      simpa [mul_comm] using hi
  let L_param : (Fin (n * (m - n)) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    { toFun := fun x i => (e_ker (fun k => x (finProdFinEquiv (i, k))) : Fin m → ℝ)
      map_add' := fun x y => by
        ext i j
        have h1 : (fun k => (x + y) (finProdFinEquiv (i, k))) =
            (fun k => x (finProdFinEquiv (i, k))) + (fun k => y (finProdFinEquiv (i, k))) := rfl
        rw [h1, map_add]
        rfl
      map_smul' := fun c x => by
        ext i j
        have h1 : (fun k => (c • x) (finProdFinEquiv (i, k))) =
            c • (fun k => x (finProdFinEquiv (i, k))) := rfl
        rw [h1, map_smul]
        rfl }
  let L_coord : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] (Fin (n * (m - n)) → ℝ) :=
    { toFun := fun G idx =>
        e_ker.symm (P (G (finProdFinEquiv.symm idx).1)) (finProdFinEquiv.symm idx).2
      map_add' := fun G H => by
        ext idx
        have h1 : (G + H) (finProdFinEquiv.symm idx).1 =
            G (finProdFinEquiv.symm idx).1 + H (finProdFinEquiv.symm idx).1 := rfl
        rw [h1, map_add, map_add]
        rfl
      map_smul' := fun c G => by
        ext idx
        have h1 : (c • G) (finProdFinEquiv.symm idx).1 =
            c • G (finProdFinEquiv.symm idx).1 := rfl
        rw [h1, map_smul, map_smul]
        rfl }
  have hL_param : ∀ x i j, L_param x i j =
      (e_ker (fun k => x (finProdFinEquiv (i, k))) : Fin m → ℝ) j := fun _ _ _ => rfl
  have hL_coord : ∀ G idx, L_coord G idx =
      e_ker.symm (P (G (finProdFinEquiv.symm idx).1)) (finProdFinEquiv.symm idx).2 := fun _ _ => rfl
  let param : (Fin (n * (m - n)) → ℝ) → Matrix (Fin n) (Fin m) ℝ :=
    fun x => E_L + L_param x
  let coord : Matrix (Fin n) (Fin m) ℝ → (Fin (n * (m - n)) → ℝ) :=
    fun F => L_coord (F - E_L)
  refine ⟨param, coord, ?_, ?_, ?_, ?_⟩
  · ext F
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      have hL0 : L_param x * E = 0 := by
        rw [hmul_ker]
        intro i
        exact (e_ker (fun k => x (finProdFinEquiv (i, k)))).2
      have hFE : param x * E = 1 := by
        simp only [param, Matrix.add_mul, hELE, hL0, add_zero]
      refine ⟨hFE, ?_⟩
      have hFEt : Eᵀ * (param x)ᵀ = 1 := by
        have ht := congrArg Matrix.transpose hFE
        simpa [Matrix.transpose_mul] using ht
      intro u v huv
      have hu := congrArg (Matrix.toLin' Eᵀ) huv
      change (Matrix.toLin' Eᵀ).comp (Matrix.toLin' (param x)ᵀ) u =
          (Matrix.toLin' Eᵀ).comp (Matrix.toLin' (param x)ᵀ) v at hu
      rw [← Matrix.toLin'_mul, hFEt, Matrix.toLin'_one] at hu
      exact hu
    · rintro ⟨hFE, _⟩
      have hsub0 : (F - E_L) * E = 0 := by
        rw [Matrix.sub_mul, hFE, hELE, sub_self]
      have hmem : ∀ i, (F - E_L) i ∈ LinearMap.ker (Matrix.toLin' Eᵀ) :=
        (hmul_ker (F - E_L)).mp hsub0
      refine ⟨coord F, ?_⟩
      ext i j
      simp only [param, coord, Matrix.add_apply, hL_param, hL_coord]
      have hrow : (fun k => e_ker.symm (P ((F - E_L) (finProdFinEquiv.symm (finProdFinEquiv (i, k))).1))
            (finProdFinEquiv.symm (finProdFinEquiv (i, k))).2) =
          e_ker.symm ⟨(F - E_L) i, hmem i⟩ := by
        ext k
        rw [finProdFinEquiv.symm_apply_apply]
        dsimp only
        rw [hP_id ⟨(F - E_L) i, hmem i⟩]
      rw [hrow, e_ker.apply_symm_apply]
      simp
  · intro x
    ext idx
    simp only [coord, param, add_sub_cancel_left, hL_coord]
    have hrow : L_param x (finProdFinEquiv.symm idx).1 =
        (e_ker (fun k => x (finProdFinEquiv ((finProdFinEquiv.symm idx).1, k))) : Fin m → ℝ) := rfl
    rw [hrow, hP_id, e_ker.symm_apply_apply]
    exact congrArg x (finProdFinEquiv.apply_symm_apply idx)
  · exact contDiff_const.add (L_param.toContinuousLinearMap.contDiff)
  · exact (L_coord.toContinuousLinearMap.contDiff).comp (contDiff_id.sub contDiff_const)
