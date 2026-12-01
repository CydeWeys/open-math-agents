import OMAStatements.S_mo_511095

namespace OMA.Proof_mo_511095

open FirstOrder FirstOrder.Language
open OMA.S_mo_511095

abbrev L_lt : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => Unit
    | _ => Empty

instance : L_lt.Structure ℤ where
  funMap f := Empty.elim f
  RelMap {k} r xs := match k, r, xs with
    | 2, _, xs => xs 0 < xs 1
    | 0, r, _ => Empty.elim r
    | 1, r, _ => Empty.elim r
    | _ + 3, r, _ => Empty.elim r

def Y_carrier : Set (ℕ → ℤ) :=
  {f | ∃ N : ℕ, ∀ i ≥ N, 0 ≤ f i}

def Y_sub : L_lt.Substructure (ℕ → ℤ) where
  carrier := Y_carrier
  fun_mem := fun f => Empty.elim f

def phi : L_lt.Formula Unit :=
  BoundedFormula.ex
    (Relations.boundedFormula (L := L_lt) (n := 2) (l := 1) (() : L_lt.Relations 2)
      ![Term.var (Sum.inr 0), Term.var (Sum.inl ())])

def shiftEquiv (n : ℕ) : (Fin n → ℤ) ≃[L_lt] (Fin n → ℤ) where
  toFun v j := v j + 1
  invFun v j := v j - 1
  left_inv v := by ext j; ring
  right_inv v := by ext j; ring
  map_fun' f := Empty.elim f
  map_rel' {k} r xs := by
    rcases k with _ | _ | _ | k
    · exact Empty.elim r
    · exact Empty.elim r
    · change (∀ i : Fin n, xs 0 i + 1 < xs 1 i + 1) ↔ (∀ i : Fin n, xs 0 i < xs 1 i)
      constructor <;> intro h i <;> have hi := h i <;> omega
    · exact Empty.elim r

end OMA.Proof_mo_511095

section
open FirstOrder FirstOrder.Language
open OMA.S_mo_511095 OMA.Proof_mo_511095

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511095.main) := by
  intro hall
  obtain ⟨φ', n, hmain⟩ := hall L_lt ℤ ℕ Y_sub (by
    intro F g
    refine ⟨fun i => if i ∈ F then g i else 0, ?_, ?_⟩
    · refine ⟨F.sup id + 1, fun i hi => ?_⟩
      have hnot : i ∉ F := by
        intro hmem
        have hle : i ≤ F.sup id := Finset.le_sup (f := id) hmem
        omega
      simp [hnot]
    · intro i hi
      simp [hi]) phi
  let y0 : Y_sub := ⟨fun _ => 0, ⟨0, fun _ _ => le_rfl⟩⟩
  let y1 : Y_sub := ⟨fun _ => 1, ⟨0, fun _ _ => by norm_num⟩⟩
  have hphi : ∀ y : Y_sub, phi.Realize (fun _ => y) ↔
      ∃ z : Y_sub, ∀ i : ℕ, (z : ℕ → ℤ) i < (y : ℕ → ℤ) i := by
    intro y
    change (BoundedFormula.ex (Relations.boundedFormula (L := L_lt) (n := 2) (l := 1) (() : L_lt.Relations 2)
      ![Term.var (Sum.inr 0), Term.var (Sum.inl ())])).Realize (fun _ => y) default ↔ _
    rw [BoundedFormula.realize_ex]
    refine exists_congr fun z => ?_
    rw [BoundedFormula.realize_rel]
    rfl
  have hy0_false : ¬ phi.Realize (fun _ => y0) := by
    rw [hphi]
    rintro ⟨z, hz⟩
    rcases z.2 with ⟨N, hN⟩
    have h0 : (z : ℕ → ℤ) N < 0 := hz N
    have h1 : 0 ≤ (z : ℕ → ℤ) N := hN N le_rfl
    omega
  have hy1_true : phi.Realize (fun _ => y1) := by
    rw [hphi]
    refine ⟨y0, fun i => ?_⟩
    show (0 : ℤ) < 1
    norm_num
  obtain ⟨idx0, h0⟩ := hmain y0
  obtain ⟨idx1, h1⟩ := hmain y1
  have hreal0 : ¬ φ'.Realize (M := Fin n → ℤ) (fun _ => fun _ => (0 : ℤ)) := by
    have : (fun _ : Unit => fun j : Fin n => (y0 : ℕ → ℤ) (idx0 j)) =
        (fun _ => fun _ => (0 : ℤ)) := rfl
    rw [this] at h0
    exact mt h0.mpr hy0_false
  have hreal1 : φ'.Realize (M := Fin n → ℤ) (fun _ => fun _ => (1 : ℤ)) := by
    have : (fun _ : Unit => fun j : Fin n => (y1 : ℕ → ℤ) (idx1 j)) =
        (fun _ => fun _ => (1 : ℤ)) := rfl
    rw [this] at h1
    exact h1.mp hy1_true
  have hequiv := StrongHomClass.realize_formula (shiftEquiv n) φ'
    (v := fun _ : Unit => fun _ : Fin n => (0 : ℤ))
  have hcomp : (⇑(shiftEquiv n) ∘ fun (_ : Unit) (_ : Fin n) => (0 : ℤ)) =
      (fun _ _ => (1 : ℤ)) := by
    ext _ j
    show (0 : ℤ) + 1 = 1
    norm_num
  rw [hcomp] at hequiv
  exact hreal0 (hequiv.mp hreal1)

end
