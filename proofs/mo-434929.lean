import OMAStatements.S_mo_434929

open OMA.S_mo_434929

private lemma no_inj_of_lt {n k m : ℕ} (hmn : m < n) (hmk : m < 2 * k)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (hinj : Set.InjOn M.mulVec {x : Fin n → ℝ | (Function.support x).ncard ≤ k}) :
    False := by
  let r := min n (2 * k)
  have hmr : m < r := lt_min hmn hmk
  have hrn : r ≤ n := min_le_left n (2 * k)
  have hrk : r ≤ 2 * k := min_le_right n (2 * k)
  let extend : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v j => if h : (j : ℕ) < r then v ⟨j, h⟩ else 0
      map_add' := fun u v => by ext j; by_cases h : (j : ℕ) < r <;> simp [h]
      map_smul' := fun c v => by ext j; by_cases h : (j : ℕ) < r <;> simp [h] }
  let L : (Fin r → ℝ) →ₗ[ℝ] (Fin m → ℝ) := M.mulVecLin.comp extend
  have hnot : ¬ Function.Injective L := by
    intro hL
    have hfin := LinearMap.finrank_le_finrank_of_injective hL
    simp only [Module.finrank_fin_fun] at hfin
    omega
  rw [Function.Injective] at hnot
  push Not at hnot
  rcases hnot with ⟨u, w, hLuw, huw⟩
  let v := u - w
  have hv0 : v ≠ 0 := sub_ne_zero.mpr huw
  have hLv : L v = 0 := by
    change L (u - w) = 0
    rw [map_sub, hLuw, sub_self]
  let z : Fin n → ℝ := extend v
  have hMz : M.mulVec z = 0 := hLv
  have hz0 : z ≠ 0 := by
    intro hz
    apply hv0
    ext i
    have hi : (i : ℕ) < n := lt_of_lt_of_le i.isLt hrn
    have := congr_fun hz ⟨i, hi⟩
    simpa [z, extend, i.isLt] using this
  let S : Finset (Fin n) := Finset.univ.filter (fun j => z j ≠ 0)
  have hS_sub : S ⊆ Finset.image (Fin.castLE hrn) Finset.univ := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hjr : (j : ℕ) < r := by
      by_contra h
      apply hj.2
      simp [z, extend, h]
    rw [Finset.mem_image]
    exact ⟨⟨j, hjr⟩, Finset.mem_univ _, by ext; rfl⟩
  have hScard : S.card ≤ 2 * k := by
    calc S.card ≤ (Finset.image (Fin.castLE hrn) Finset.univ).card := Finset.card_le_card hS_sub
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := Finset.card_fin r
      _ ≤ 2 * k := hrk
  let l := S.toList
  have hl_len : l.length ≤ 2 * k := by
    simpa [l, Finset.length_toList] using hScard
  let A : Finset (Fin n) := (l.take k).toFinset
  let B : Finset (Fin n) := (l.drop k).toFinset
  have hAcard : A.card ≤ k :=
    (List.toFinset_card_le _).trans (List.length_take_le k l)
  have hBcard : B.card ≤ k := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_drop]
    omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    rw [List.mem_toFinset] at hjA hjB
    have hnodup : (l.take k ++ l.drop k).Nodup := by
      rw [List.take_append_drop]
      exact S.nodup_toList
    exact (List.disjoint_of_nodup_append hnodup) hjA hjB
  have hcover : ∀ j, z j ≠ 0 → j ∈ A ∨ j ∈ B := by
    intro j hzj
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzj⟩
    have hjl : j ∈ l := Finset.mem_toList.mpr hjS
    rw [← List.take_append_drop k l, List.mem_append] at hjl
    simpa [A, B, List.mem_toFinset] using hjl
  let x : Fin n → ℝ := fun j => if j ∈ A then z j else 0
  let y : Fin n → ℝ := fun j => if j ∈ B then -z j else 0
  have hx_supp : (Function.support x).ncard ≤ k := by
    have hsub : Function.support x ⊆ (A : Set (Fin n)) := by
      intro j hj
      simp only [Function.mem_support, x, ne_eq] at hj
      by_contra h
      exact hj (if_neg h)
    calc (Function.support x).ncard ≤ (A : Set (Fin n)).ncard := Set.ncard_le_ncard hsub
      _ = A.card := Set.ncard_coe_finset A
      _ ≤ k := hAcard
  have hy_supp : (Function.support y).ncard ≤ k := by
    have hsub : Function.support y ⊆ (B : Set (Fin n)) := by
      intro j hj
      simp only [Function.mem_support, y, ne_eq] at hj
      by_contra h
      exact hj (if_neg h)
    calc (Function.support y).ncard ≤ (B : Set (Fin n)).ncard := Set.ncard_le_ncard hsub
      _ = B.card := Set.ncard_coe_finset B
      _ ≤ k := hBcard
  have hxy : x - y = z := by
    ext j
    simp only [Pi.sub_apply, x, y]
    by_cases hjA : j ∈ A
    · have hjB : j ∉ B := Finset.disjoint_left.mp hdisj hjA
      simp [hjA, hjB]
    · by_cases hjB : j ∈ B
      · simp [hjA, hjB]
      · have hzj : z j = 0 := by
          by_contra hne
          rcases hcover j hne with h | h <;> contradiction
        simp [hjA, hjB, hzj]
  have hMxy : M.mulVec x = M.mulVec y := by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub, hxy, hMz]
  have hxeq : x = y := hinj hx_supp hy_supp hMxy
  apply hz0
  rw [← hxy, hxeq, sub_self]

private lemma exists_inj_vandermonde {n k : ℕ} (hkn : 2 * k < n) :
    ∃ M : Matrix (Fin (2 * k)) (Fin n) ℝ,
      Set.InjOn M.mulVec {x : Fin n → ℝ | (Function.support x).ncard ≤ k} := by
  let M : Matrix (Fin (2 * k)) (Fin n) ℝ := Matrix.of (fun i j => (j : ℝ) ^ (i : ℕ))
  refine ⟨M, ?_⟩
  intro x hx y hy hMxy
  let d := x - y
  have hMd : M.mulVec d = 0 := by
    simp only [d, Matrix.mulVec_sub, hMxy, sub_self]
  have hsupp_d : (Function.support d).ncard ≤ 2 * k := by
    have hsub : Function.support d ⊆ Function.support x ∪ Function.support y := by
      intro j hj
      simp only [Function.mem_support, d, Pi.sub_apply, ne_eq, Set.mem_union] at hj ⊢
      by_contra h
      push Not at h
      exact hj (by simp [h.1, h.2])
    calc (Function.support d).ncard
        ≤ (Function.support x ∪ Function.support y).ncard := Set.ncard_le_ncard hsub
      _ ≤ (Function.support x).ncard + (Function.support y).ncard := Set.ncard_union_le _ _
      _ ≤ k + k := Nat.add_le_add hx hy
      _ = 2 * k := (two_mul k).symm
  let S₀ : Finset (Fin n) := Finset.univ.filter (fun j => d j ≠ 0)
  have hS₀_card : S₀.card ≤ 2 * k := by
    have hcoe : (S₀ : Set (Fin n)) = Function.support d := by
      ext j; simp [S₀]
    rw [← Set.ncard_coe_finset S₀, hcoe]
    exact hsupp_d
  have hkn_le : 2 * k ≤ Fintype.card (Fin n) := by
    simpa using hkn.le
  rcases Finset.exists_superset_card_eq hS₀_card hkn_le with ⟨S, hS₀S, hScard⟩
  let e : Fin (2 * k) ≃ S := (S.equivFin.trans (Fin.castOrderIso hScard).toEquiv).symm
  let v : Fin (2 * k) → ℝ := fun c => ((e c : Fin n) : ℝ)
  have hv_inj : Function.Injective v := by
    intro a b hab
    have h1 : ((e a : Fin n) : ℕ) = ((e b : Fin n) : ℕ) := Nat.cast_injective hab
    have h2 : (e a : Fin n) = (e b : Fin n) := Fin.ext h1
    exact e.injective (Subtype.ext h2)
  let V : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ := (Matrix.vandermonde v).transpose
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun h => absurd (hv_inj h) hj.ne')
  have hVmul : V.mulVec (fun c => d (e c)) = 0 := by
    ext i
    simp only [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hsum : ∑ c : Fin (2 * k), v c ^ (i : ℕ) * d (e c) =
        ∑ s : S, ((s : Fin n) : ℝ) ^ (i : ℕ) * d s := by
      exact Equiv.sum_comp e (fun s : S => ((s : Fin n) : ℝ) ^ (i : ℕ) * d s)
    rw [hsum, Finset.sum_coe_sort S (fun j => (j : ℝ) ^ (i : ℕ) * d j)]
    have hsum2 : ∑ j ∈ S, (j : ℝ) ^ (i : ℕ) * d j = ∑ j : Fin n, M i j * d j := by
      simp only [M, Matrix.of_apply]
      refine Finset.sum_subset (f := fun j : Fin n => (j : ℝ) ^ (i : ℕ) * d j)
        (Finset.subset_univ S) ?_
      intro j _ hjS
      have hj0 : d j = 0 := by
        by_contra hne
        exact hjS (hS₀S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      simp [hj0]
    rw [hsum2]
    simpa [Matrix.mulVec, dotProduct] using congr_fun hMd i
  have hVd0 : (fun c => d (e c)) = 0 := by
    have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hVdet
    have h1 := congr_arg (V⁻¹.mulVec) hVmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact h1
  have hd0 : d = 0 := by
    ext j
    by_cases hjS : j ∈ S
    · have := congr_fun hVd0 (e.symm ⟨j, hjS⟩)
      simpa using this
    · by_contra hne
      exact hjS (hS₀S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
  exact sub_eq_zero.mp hd0

theorem OMA.solution : type_of% @OMA.S_mo_434929.main := by
  intro n k dims
  split_ifs with hkn
  · refine ⟨⟨hkn, exists_inj_vandermonde hkn⟩, ?_⟩
    rintro m ⟨hmn, M, hinj⟩
    by_contra hlt
    push Not at hlt
    exact no_inj_of_lt hmn hlt M hinj
  · ext m
    simp only [Set.mem_empty_iff_false, iff_false, dims, Set.mem_ofPred_eq]
    rintro ⟨hmn, M, hinj⟩
    have hmk : m < 2 * k := lt_of_lt_of_le hmn (not_lt.mp hkn)
    exact no_inj_of_lt hmn hmk M hinj
