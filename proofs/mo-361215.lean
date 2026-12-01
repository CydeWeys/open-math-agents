import OMAStatements.S_mo_361215

namespace OMA.P_mo_361215

open Finset

def newBlock (a b : ℕ) (B : Finset (Finset ℕ)) (A : Finset ℕ) : Finset ℕ :=
  let M := (A ∪ B.biUnion id).sup id + 1
  A ∪ (Finset.range (b - a)).image (fun i => M + i)

def step (a b : ℕ) (B : Finset (Finset ℕ)) (A : Finset ℕ) : Finset (Finset ℕ) :=
  if A.card = a ∧ ¬ ∃ Y ∈ B, A ⊆ Y then
    insert (newBlock a b B A) B
  else
    B

lemma subset_step (a b : ℕ) (B : Finset (Finset ℕ)) (A : Finset ℕ) :
    B ⊆ step a b B A := by
  unfold step
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Subset.rfl

lemma card_step {a b : ℕ} (hab : a < b) {B : Finset (Finset ℕ)}
    (hB : ∀ Y ∈ B, Y.card = b) (A : Finset ℕ) :
    ∀ Y ∈ step a b B A, Y.card = b := by
  unfold step
  split_ifs with h
  · intro Y hY
    rcases Finset.mem_insert.mp hY with rfl | hYB
    · unfold newBlock
      set M := (A ∪ B.biUnion id).sup id + 1
      have hdisj : Disjoint A ((Finset.range (b - a)).image (fun i => M + i)) := by
        rw [Finset.disjoint_left]
        intro x hxA hxZ
        rw [Finset.mem_image] at hxZ
        rcases hxZ with ⟨i, _, rfl⟩
        have hle : M + i ≤ (A ∪ B.biUnion id).sup id :=
          Finset.le_sup (f := id) (Finset.mem_union_left _ hxA)
        omega
      have hZcard : ((Finset.range (b - a)).image (fun i => M + i)).card = b - a := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),
          Finset.card_range]
      rw [Finset.card_union_of_disjoint hdisj, h.1, hZcard]
      omega
    · exact hB Y hYB
  · exact hB

lemma inter_card_step {a b : ℕ} {B : Finset (Finset ℕ)}
    (hB : ∀ Y₁ ∈ B, ∀ Y₂ ∈ B, Y₁ ≠ Y₂ → (Y₁ ∩ Y₂).card < a) (A : Finset ℕ) :
    ∀ Y₁ ∈ step a b B A, ∀ Y₂ ∈ step a b B A, Y₁ ≠ Y₂ → (Y₁ ∩ Y₂).card < a := by
  unfold step
  split_ifs with h
  · have hnew_inter : ∀ Y ∈ B, (newBlock a b B A ∩ Y).card < a := by
      intro Y hY
      have hsub : newBlock a b B A ∩ Y ⊆ A := by
        intro z hz
        unfold newBlock at hz
        rw [Finset.mem_inter, Finset.mem_union] at hz
        rcases hz with ⟨hzA | hzZ, hzY⟩
        · exact hzA
        · exfalso
          rw [Finset.mem_image] at hzZ
          rcases hzZ with ⟨i, _, rfl⟩
          have hmem : (A ∪ B.biUnion id).sup id + 1 + i ∈ B.biUnion id :=
            Finset.mem_biUnion.mpr ⟨Y, hY, hzY⟩
          have hle : (A ∪ B.biUnion id).sup id + 1 + i ≤ (A ∪ B.biUnion id).sup id :=
            Finset.le_sup (f := id) (Finset.mem_union_right _ hmem)
          omega
      have hssub : newBlock a b B A ∩ Y ⊂ A := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hsub, fun heq => h.2 ⟨Y, hY, ?_⟩⟩
        rw [← heq]
        exact Finset.inter_subset_right
      exact Finset.card_lt_card hssub |>.trans_eq h.1
    intro Y₁ hY₁ Y₂ hY₂ hne
    rcases Finset.mem_insert.mp hY₁ with rfl | hY₁B <;>
      rcases Finset.mem_insert.mp hY₂ with rfl | hY₂B
    · exact absurd rfl hne
    · exact hnew_inter Y₂ hY₂B
    · rw [Finset.inter_comm]
      exact hnew_inter Y₁ hY₁B
    · exact hB Y₁ hY₁B Y₂ hY₂B hne
  · exact hB

lemma mem_step_superset {a b : ℕ} (B : Finset (Finset ℕ)) {A : Finset ℕ} (hA : A.card = a) :
    ∃ Y ∈ step a b B A, A ⊆ Y := by
  unfold step
  split_ifs with h
  · exact ⟨newBlock a b B A, Finset.mem_insert_self _ _, Finset.subset_union_left⟩
  · push Not at h
    exact h hA

end OMA.P_mo_361215

theorem OMA.solution : type_of% @OMA.S_mo_361215.main := by
  intro a b _ha hab
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Finset ℕ)
  let Bseq : ℕ → Finset (Finset ℕ) :=
    Nat.rec ∅ (fun n acc => OMA.P_mo_361215.step a b acc (enum n))
  have hmono_succ : ∀ n, Bseq n ⊆ Bseq (n + 1) := fun n =>
    OMA.P_mo_361215.subset_step a b (Bseq n) (enum n)
  have hmono : ∀ m n, m ≤ n → Bseq m ⊆ Bseq n := by
    intro m n hmn
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp hmn
      exact Finset.Subset.rfl
    | succ n ih =>
      rcases Nat.le_succ_iff.mp hmn with h | rfl
      · exact (ih h).trans (hmono_succ n)
      · exact Finset.Subset.rfl
  have hcard : ∀ n, ∀ Y ∈ Bseq n, Y.card = b := by
    intro n
    induction n with
    | zero => intro Y hY; simp [Bseq] at hY
    | succ n ih => exact OMA.P_mo_361215.card_step hab ih (enum n)
  have hinter : ∀ n, ∀ Y₁ ∈ Bseq n, ∀ Y₂ ∈ Bseq n, Y₁ ≠ Y₂ → (Y₁ ∩ Y₂).card < a := by
    intro n
    induction n with
    | zero => intro Y₁ hY₁; simp [Bseq] at hY₁
    | succ n ih => exact OMA.P_mo_361215.inter_card_step ih (enum n)
  refine ⟨{Y : Finset ℕ | ∃ n, Y ∈ Bseq n}, ?_, ?_⟩
  · rintro Y ⟨n, hn⟩
    exact hcard n Y hn
  · intro A hA
    obtain ⟨n, hn⟩ := henum A
    obtain ⟨Y₀, hY₀_mem, hY₀_sub⟩ :=
      OMA.P_mo_361215.mem_step_superset (Bseq n) (a := a) (b := b) (A := enum n) (by rw [hn]; exact hA)
    rw [hn] at hY₀_sub
    change Y₀ ∈ Bseq (n + 1) at hY₀_mem
    refine ⟨Y₀, ⟨⟨n + 1, hY₀_mem⟩, hY₀_sub⟩, ?_⟩
    rintro Y₁ ⟨⟨n₁, hn₁⟩, hsub₁⟩
    by_contra hne
    have hY₀N : Y₀ ∈ Bseq (max (n + 1) n₁) := hmono (n + 1) _ (le_max_left _ _) hY₀_mem
    have hY₁N : Y₁ ∈ Bseq (max (n + 1) n₁) := hmono n₁ _ (le_max_right _ _) hn₁
    have hlt := hinter (max (n + 1) n₁) Y₁ hY₁N Y₀ hY₀N hne
    have hle : A.card ≤ (Y₁ ∩ Y₀).card := Finset.card_le_card (Finset.subset_inter hsub₁ hY₀_sub)
    omega
