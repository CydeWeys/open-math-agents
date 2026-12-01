import OMAStatements.S_mo_186191

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Mo186191Proof

private lemma ae_eq_sum_indicator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset Ω) (Z : Ω → ℝ) (hsupp : ∀ᵐ ω ∂μ, Z ω ≠ 0 → ω ∈ s) (g : Ω → ℝ) :
    (fun ω => Z ω * g ω) =ᵐ[μ] fun ω => ∑ a ∈ s, ({a} : Set Ω).indicator (fun _ => Z a * g a) ω := by
  classical
  filter_upwards [hsupp] with ω hω
  by_cases hmem : ω ∈ s
  · symm
    rw [Finset.sum_eq_single ω]
    · simp
    · intro a _ hne
      simp [Set.indicator_of_notMem (show ω ∉ ({a} : Set Ω) by simp [hne.symm])]
    · intro hnot
      exact absurd hmem hnot
  · have hZ : Z ω = 0 := by
      by_contra hnz
      exact hmem (hω hnz)
    rw [hZ, zero_mul]
    symm
    refine Finset.sum_eq_zero fun a ha => ?_
    have hne : ω ≠ a := fun h => hmem (h ▸ ha)
    simp [Set.indicator_of_notMem (show ω ∉ ({a} : Set Ω) by simp [hne])]

private lemma memLp_sum_indicator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Finset Ω) (hmeas : ∀ a ∈ s, MeasurableSet ({a} : Set Ω))
    (c : Ω → ℝ) :
    MemLp (fun ω => ∑ a ∈ s, ({a} : Set Ω).indicator (fun _ => c a) ω) 2 μ := by
  classical
  have hmem : ∀ a ∈ s, MemLp (({a} : Set Ω).indicator (fun _ => c a)) 2 μ :=
    fun a ha => (memLp_const (c a)).indicator (hmeas a ha)
  clear hmeas
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun ω => ∑ b ∈ (∅ : Finset Ω), ({b} : Set Ω).indicator (fun _ => c b) ω) =
        fun _ => (0 : ℝ) := by
      ext
      simp
    rw [h0]
    exact memLp_const 0
  | @insert a s' hnot ih =>
    have h1 : MemLp (({a} : Set Ω).indicator (fun _ => c a)) 2 μ :=
      hmem a (Finset.mem_insert_self a s')
    have h2 : MemLp (fun ω => ∑ b ∈ s', ({b} : Set Ω).indicator (fun _ => c b) ω) 2 μ :=
      ih fun b hb => hmem b (Finset.mem_insert_of_mem hb)
    have hsum : (fun ω => ∑ b ∈ insert a s', ({b} : Set Ω).indicator (fun _ => c b) ω) =
        ({a} : Set Ω).indicator (fun _ => c a) +
        fun ω => ∑ b ∈ s', ({b} : Set Ω).indicator (fun _ => c b) ω := by
      ext ω
      simp [Finset.sum_insert hnot]
    rw [hsum]
    exact h1.add h2

private lemma integral_sum_indicator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Finset Ω) (hmeas : ∀ a ∈ s, MeasurableSet ({a} : Set Ω))
    (c : Ω → ℝ) :
    ∫ ω, ∑ a ∈ s, ({a} : Set Ω).indicator (fun _ => c a) ω ∂μ = ∑ a ∈ s, μ.real {a} * c a := by
  have hint : ∀ a ∈ s, Integrable (({a} : Set Ω).indicator (fun _ => c a)) μ :=
    fun a ha => (integrable_const (c a)).indicator (hmeas a ha)
  rw [integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [integral_indicator (hmeas a ha), setIntegral_const, smul_eq_mul]

end Mo186191Proof

theorem OMA.solution : type_of% @OMA.S_mo_186191.main := by
  intro Ω _ μ _ X Z s hmeas hsupp
  have hMemLp : ∀ i : ℕ, MemLp (fun ω => Z ω * X i ω) 2 μ := by
    intro i
    have hae := Mo186191Proof.ae_eq_sum_indicator μ s Z hsupp (fun ω => X i ω)
    exact (Mo186191Proof.memLp_sum_indicator μ s hmeas (fun a => Z a * X i a)).ae_eq hae.symm
  refine ⟨hMemLp, ?_⟩
  intro m
  classical
  let U : Matrix (Fin m) {a : Ω // a ∈ s} ℝ :=
    Matrix.of fun i a => Z a.1 * X i.val a.1
  let B : Matrix {a : Ω // a ∈ s} {a : Ω // a ∈ s} ℝ :=
    Matrix.of fun a b => (if a = b then μ.real {a.1} else 0) - μ.real {a.1} * μ.real {b.1}
  have hmat : Matrix.of (fun i j : Fin m =>
      covariance (fun ω => Z ω * X i.val ω) (fun ω => Z ω * X j.val ω) μ) = U * B * Uᵀ := by
    ext i j
    simp only [Matrix.of_apply]
    rw [ProbabilityTheory.covariance_eq_sub (hMemLp i.val) (hMemLp j.val)]
    have hi_int : ∫ ω, Z ω * X i.val ω ∂μ = ∑ a ∈ s, μ.real {a} * (Z a * X i.val a) := by
      rw [integral_congr_ae (Mo186191Proof.ae_eq_sum_indicator μ s Z hsupp (fun ω => X i.val ω))]
      exact Mo186191Proof.integral_sum_indicator μ s hmeas _
    have hj_int : ∫ ω, Z ω * X j.val ω ∂μ = ∑ a ∈ s, μ.real {a} * (Z a * X j.val a) := by
      rw [integral_congr_ae (Mo186191Proof.ae_eq_sum_indicator μ s Z hsupp (fun ω => X j.val ω))]
      exact Mo186191Proof.integral_sum_indicator μ s hmeas _
    have hij_ae : (fun ω => (Z ω * X i.val ω) * (Z ω * X j.val ω)) =ᵐ[μ]
        fun ω => ∑ a ∈ s, ({a} : Set Ω).indicator (fun _ => (Z a * X i.val a) * (Z a * X j.val a)) ω := by
      have h := Mo186191Proof.ae_eq_sum_indicator μ s Z hsupp (fun ω => X i.val ω * (Z ω * X j.val ω))
      refine h.mono fun ω hω => ?_
      simpa [mul_assoc] using hω
    have hij_int : ∫ ω, ((fun ω => Z ω * X i.val ω) * (fun ω => Z ω * X j.val ω)) ω ∂μ =
        ∑ a ∈ s, μ.real {a} * ((Z a * X i.val a) * (Z a * X j.val a)) := by
      simp only [Pi.mul_apply]
      rw [integral_congr_ae hij_ae]
      exact Mo186191Proof.integral_sum_indicator μ s hmeas _
    rw [hij_int, hi_int, hj_int]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, U, B]
    simp_rw [← Finset.sum_coe_sort s]
    have hsum1 : ∑ a : {a : Ω // a ∈ s}, μ.real {a.1} * ((Z a.1 * X i.val a.1) * (Z a.1 * X j.val a.1)) =
        ∑ a : {a : Ω // a ∈ s}, (∑ b : {a : Ω // a ∈ s},
          (Z b.1 * X i.val b.1) * (if b = a then μ.real {b.1} else 0)) * (Z a.1 * X j.val a.1) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp [mul_comm, mul_left_comm, mul_assoc]
      · intro b _ hne
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ a) hnot
    have hsum2 : (∑ b : {a : Ω // a ∈ s}, μ.real {b.1} * (Z b.1 * X i.val b.1)) *
          (∑ a : {a : Ω // a ∈ s}, μ.real {a.1} * (Z a.1 * X j.val a.1)) =
        ∑ a : {a : Ω // a ∈ s}, (∑ b : {a : Ω // a ∈ s},
          (Z b.1 * X i.val b.1) * (μ.real {b.1} * μ.real {a.1})) * (Z a.1 * X j.val a.1) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.sum_sub_distrib]
    rw [hsum1, hsum2]
  rw [hmat]
  calc (U * B * Uᵀ).rank
    _ ≤ (U * B).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card {a : Ω // a ∈ s} := Matrix.rank_le_card_width _
    _ = s.card := Fintype.card_coe s
