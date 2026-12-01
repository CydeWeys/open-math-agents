import OMAStatements.S_mo_356787

open OMA.S_mo_356787
open MeasureTheory ProbabilityTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356787.main) := by
  intro h
  let A : Matrix (Fin 4) (Fin 2) ℝ := !![-1, 0; 3, -2; 2, 5; 4, -1]
  let ε : Fin 4 → ℝ := ![-1, -1, 1, 1]
  let η : Fin 4 → ℝ := ![-1, -1, -1, -1]
  have hAtA : A.transpose * A = (30 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_four] <;>
      norm_num
  have htwo : hasTwoEigenvalues (gram A) 30 0 := by
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
    · calc (gram A - (30 : ℝ) • 1) * (gram A - (0 : ℝ) • 1)
          = (A * A.transpose - (30 : ℝ) • 1) * (A * A.transpose) := by simp [gram]
        _ = (A * A.transpose) * (A * A.transpose) - ((30 : ℝ) • 1) * (A * A.transpose) := sub_mul _ _ _
        _ = A * ((A.transpose * A) * A.transpose) - (30 : ℝ) • (A * A.transpose) := by
            simp only [Matrix.mul_assoc, smul_mul_assoc, one_mul]
        _ = 0 := by
            rw [hAtA]
            simp
    · intro h1
      have h00 := congr_fun (congr_fun h1 0) 0
      simp [gram, A, Matrix.mul_apply, Fin.sum_univ_two] at h00
    · intro h1
      have h00 := congr_fun (congr_fun h1 0) 0
      simp [gram, A, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hε : isSign ε := by
    intro i
    fin_cases i <;> simp [ε]
  have hη : isSign η := by
    intro i
    fin_cases i <;> simp [η]
  have hscore : eigScore (gram A) ε < eigScore (gram A) η := by
    simp [eigScore, gram, A, ε, η, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    norm_num
  have hle := h 4 2 A 30 0 htwo ε η hε hη hscore
  have hη0 : orthantProbability A η = 0 := by
    refine le_antisymm ?_ bot_le
    have hsub : {z : Fin 2 → ℝ | ∀ i : Fin 4, 0 ≤ η i * (A.mulVec z) i} ⊆
        Set.pi Set.univ (fun i : Fin 2 => if i = 0 then ({0} : Set ℝ) else Set.univ) := by
      intro z hz
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
      intro j
      fin_cases j
      · have h0 := hz 0
        have h1 := hz 1
        have h2 := hz 2
        simp [η, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2
        change z 0 = 0
        linarith
      · simp
    have hat : gaussianReal 0 (1 : NNReal) ({0} : Set ℝ) = 0 :=
      gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0)
    calc orthantProbability A η
        ≤ normalProduct 2 (Set.pi Set.univ (fun i : Fin 2 => if i = 0 then ({0} : Set ℝ) else Set.univ)) :=
          measure_mono hsub
      _ = ∏ i : Fin 2, gaussianReal 0 1 (if i = 0 then ({0} : Set ℝ) else Set.univ) := by
          simp [normalProduct, Measure.pi_pi]
      _ = gaussianReal 0 (1 : NNReal) ({0} : Set ℝ) * gaussianReal 0 (1 : NNReal) Set.univ := by
          simp [Fin.prod_univ_two]
      _ = 0 := by simp [hat]
  have hεpos : 0 < orthantProbability A ε := by
    let box : Set (Fin 2 → ℝ) :=
      Set.pi Set.univ (fun i : Fin 2 => if i = 0 then Set.Ioo (2 : ℝ) 3 else Set.Ioo (5 : ℝ) 7)
    have hsub : box ⊆ {z : Fin 2 → ℝ | ∀ i : Fin 4, 0 ≤ ε i * (A.mulVec z) i} := by
      intro z hz
      simp only [box, Set.mem_pi, Set.mem_univ, forall_true_left] at hz
      have hz0 := hz 0
      have hz1 := hz 1
      simp only [↓reduceIte, Set.mem_Ioo] at hz0
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Set.mem_Ioo] at hz1
      intro i
      fin_cases i <;> simp [ε, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
    have hpi : normalProduct 2 box =
        gaussianReal 0 (1 : NNReal) (Set.Ioo (2 : ℝ) 3) *
        gaussianReal 0 (1 : NNReal) (Set.Ioo (5 : ℝ) 7) := by
      simp [normalProduct, box, Measure.pi_pi, Fin.prod_univ_two]
    have h1 : gaussianReal 0 (1 : NNReal) (Set.Ioo (2 : ℝ) 3) ≠ 0 := by
      intro h0
      have hv := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
      simp [Real.volume_Ioo] at hv
      norm_num at hv
    have h2 : gaussianReal 0 (1 : NNReal) (Set.Ioo (5 : ℝ) 7) ≠ 0 := by
      intro h0
      have hv := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
      simp [Real.volume_Ioo] at hv
      norm_num at hv
    have hmul : 0 < normalProduct 2 box := by
      rw [hpi]
      exact ENNReal.mul_pos h1 h2
    exact lt_of_lt_of_le hmul (measure_mono hsub)
  rw [hη0] at hle
  exact (not_le_of_gt hεpos) hle
