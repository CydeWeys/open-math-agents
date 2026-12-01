import OMAStatements.S_mo_134577

open OMA.S_mo_134577

section Helpers

private def enumParts : (m rem : ℕ) → List (Fin m → ℕ)
  | 0, rem => if rem = 0 then [fun i => Fin.elim0 i] else []
  | m + 1, rem =>
    (List.range (rem / (m + 1) + 1)).flatMap fun v =>
      (enumParts m (rem - (m + 1) * v)).map fun rest => Fin.snoc rest v

private lemma mem_enumParts {m rem : ℕ} {a : Fin m → ℕ} :
    a ∈ enumParts m rem ↔ ∑ i : Fin m, (i.val + 1) * a i = rem := by
  induction m generalizing rem with
  | zero =>
    simp only [enumParts, Finset.univ_eq_empty, Finset.sum_empty]
    split_ifs with h
    · subst h
      simp only [List.mem_singleton, iff_true]
      ext i
      exact Fin.elim0 i
    · simp only [List.not_mem_nil, false_iff]
      exact Ne.symm h
  | succ m ih =>
    simp only [enumParts, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨v, hv, rest, hrest, rfl⟩
      rw [ih] at hrest
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
      have hmul : (m + 1) * v ≤ rem := by
        rw [Nat.lt_succ_iff] at hv
        exact (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mp hv |> fun h => by rwa [mul_comm]
      omega
    · intro hsum
      rw [Fin.sum_univ_castSucc] at hsum
      simp only [Fin.val_castSucc, Fin.val_last] at hsum
      set v := a (Fin.last m)
      have hv_mul : (m + 1) * v ≤ rem := by omega
      have hv : v < rem / (m + 1) + 1 := by
        rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.succ_pos m)]
        linarith
      refine ⟨v, hv, Fin.init a, ?_, Fin.snoc_init_self a⟩
      rw [ih]
      simp only [Fin.init]
      omega

private lemma nodup_enumParts (m rem : ℕ) : (enumParts m rem).Nodup := by
  induction m generalizing rem with
  | zero =>
    simp only [enumParts]
    split_ifs
    · exact List.nodup_singleton _
    · exact List.nodup_nil
  | succ m ih =>
    simp only [enumParts]
    rw [List.nodup_flatMap]
    refine ⟨fun v _ => (ih _).map ?_, ?_⟩
    · intro r₁ r₂ h
      have := congrArg Fin.init h
      simpa using this
    · refine (List.nodup_range).pairwise_of_forall_ne fun v₁ _ v₂ _ hne => ?_
      intro x hx₁ hx₂
      simp only [List.mem_map] at hx₁ hx₂
      obtain ⟨r₁, _, rfl⟩ := hx₁
      obtain ⟨r₂, _, h⟩ := hx₂
      have hlast := congrArg (fun f => f (Fin.last m)) h
      simp only [Fin.snoc_last] at hlast
      exact hne hlast.symm

private lemma partitions_eq_toFinset (n : ℕ) :
    partitions n = (enumParts n n).toFinset := by
  ext a
  simp only [partitions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    List.mem_toFinset, mem_enumParts]
  constructor
  · exact fun ⟨_, h⟩ => h
  · intro h
    refine ⟨fun i => ?_, h⟩
    have hle : (i.val + 1) * a i ≤ ∑ j : Fin n, (j.val + 1) * a j :=
      Finset.single_le_sum (f := fun j : Fin n => (j.val + 1) * a j)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [h] at hle
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.succ_pos i.val)]
    linarith

private lemma filter_card_eq_list_length {n : ℕ} (p : (Fin n → ℕ) → Prop) [DecidablePred p] :
    ((partitions n).filter p).card =
      ((enumParts n n).filter fun a => decide (p a)).length := by
  rw [partitions_eq_toFinset]
  have hnodup : ((enumParts n n).filter fun a => decide (p a)).Nodup :=
    (nodup_enumParts n n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext a
  simp

private lemma evenParts_le {n : ℕ} {a : Fin n → ℕ} (ha : a ∈ partitions n) :
    evenParts a ≤ n := by
  rw [partitions_eq_toFinset, List.mem_toFinset, mem_enumParts] at ha
  calc evenParts a = ∑ i : Fin n, if Even (i.val + 1) then a i else 0 := rfl
    _ ≤ ∑ i : Fin n, (i.val + 1) * a i := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · exact Nat.le_mul_of_pos_left (a i) (Nat.succ_pos i.val)
        · exact Nat.zero_le _
    _ = n := ha

private lemma largestRepeated_le {n : ℕ} {a : Fin n → ℕ} (ha : a ∈ partitions n) :
    largestRepeated a ≤ n := by
  rw [partitions_eq_toFinset, List.mem_toFinset, mem_enumParts] at ha
  dsimp [largestRepeated]
  rw [Finset.sup_le_iff]
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hle : (i.val + 1) * a i ≤ ∑ j : Fin n, (j.val + 1) * a j :=
    Finset.single_le_sum (f := fun j : Fin n => (j.val + 1) * a j)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [ha] at hle
  have h1 : i.val + 1 ≤ (i.val + 1) * a i :=
    Nat.le_mul_of_pos_right (i.val + 1) (by omega)
  omega

private lemma halfMult_le {n : ℕ} {a : Fin n → ℕ} (ha : a ∈ partitions n) :
    halfMult a ≤ n := by
  rw [partitions_eq_toFinset, List.mem_toFinset, mem_enumParts] at ha
  calc halfMult a = ∑ i : Fin n, a i / 2 := rfl
    _ ≤ ∑ i : Fin n, (i.val + 1) * a i := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (Nat.div_le_self (a i) 2).trans (Nat.le_mul_of_pos_left (a i) (Nat.succ_pos i.val))
    _ = n := ha

private lemma check_bounded :
    ∀ n ∈ Finset.Iic 8, ∀ k ∈ Finset.Iic 8,
      ((enumParts n n).filter fun a => decide (evenParts a = k)).length =
          ((enumParts n n).filter fun a => decide (largestRepeated a = k)).length ∧
        ((enumParts n n).filter fun a => decide (evenParts a = k)).length =
          ((enumParts n n).filter fun a => decide (halfMult a = k)).length := by
  decide

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_134577.main := by
  intro n hn k
  by_cases hk : k ≤ 8
  · have h := check_bounded n (Finset.mem_Iic.mpr hn) k (Finset.mem_Iic.mpr hk)
    simpa [filter_card_eq_list_length] using h
  · have h1 : ((partitions n).filter fun a => evenParts a = k).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha
      have := evenParts_le ha
      omega
    have h2 : ((partitions n).filter fun a => largestRepeated a = k).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha
      have := largestRepeated_le ha
      omega
    have h3 : ((partitions n).filter fun a => halfMult a = k).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha
      have := halfMult_le ha
      omega
    omega
