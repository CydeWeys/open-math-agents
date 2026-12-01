import OMAStatements.S_mo_260612

namespace OMA.P_mo_260612

open OMA.S_mo_260612

structure PosEndNat where
  toFun : ℕ → ℕ
  prop : toFun = id ∨ ∀ u, toFun u ≠ 0

lemma PosEndNat.ext {f g : PosEndNat} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

noncomputable instance : Monoid PosEndNat where
  one := ⟨id, Or.inl rfl⟩
  mul f g := ⟨fun u => g.toFun (f.toFun u), by
    rcases f.prop with hf | hf
    · rcases g.prop with hg | hg
      · left; funext u; simp [hf, hg]
      · right; intro u; exact hg _
    · rcases g.prop with hg | hg
      · right; intro u; simp [hg]; exact hf u
      · right; intro u; exact hg _⟩
  mul_assoc f g h := PosEndNat.ext rfl
  one_mul f := PosEndNat.ext rfl
  mul_one f := PosEndNat.ext rfl

lemma toFun_pow (f : PosEndNat) (n u : ℕ) :
    (f ^ n).toFun u = f.toFun^[n] u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Function.iterate_succ_apply']
    change (f.toFun ((f ^ n).toFun u)) = f.toFun (f.toFun^[n] u)
    rw [ih]

lemma posEndNat_generally_regular (f : PosEndNat) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ x : PosEndNat, f ^ n = f ^ n * x * f := by
  rcases f.prop with hf | hf
  · have hf1 : f = 1 := PosEndNat.ext hf
    subst hf1
    exact ⟨1, le_refl 1, 1, by simp⟩
  · classical
    refine ⟨2, by omega, ⟨fun v => if h : ∃ z, f.toFun (f.toFun z) = v
        then f.toFun (Classical.choose h) else 1, Or.inr fun v => by
      split_ifs
      · exact hf _
      · decide⟩, ?_⟩
    apply PosEndNat.ext
    funext u
    change f.toFun (f.toFun u) =
      f.toFun (if h : ∃ z, f.toFun (f.toFun z) = f.toFun (f.toFun u)
        then f.toFun (Classical.choose h) else 1)
    have hex : ∃ z, f.toFun (f.toFun z) = f.toFun (f.toFun u) := ⟨u, rfl⟩
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).symm

end OMA.P_mo_260612

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260612.main) := by
  intro H
  have hreg := H OMA.P_mo_260612.PosEndNat OMA.P_mo_260612.posEndNat_generally_regular
  let s : OMA.P_mo_260612.PosEndNat := ⟨fun u => u + 1, Or.inr fun _ => by omega⟩
  obtain ⟨m, hm, x, hx⟩ := hreg s
  have hval := congrArg (fun f : OMA.P_mo_260612.PosEndNat => f.toFun 0) hx
  have hpow : ∀ n u, (s ^ n).toFun u = u + n := by
    intro n u
    rw [OMA.P_mo_260612.toFun_pow]
    induction n generalizing u with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (s.toFun (s.toFun^[n] u)) = u + (n + 1)
      have := ih u
      dsimp [s] at this ⊢
      omega
  change (s ^ m).toFun 0 = (s ^ m).toFun (x.toFun ((s ^ m).toFun 0)) at hval
  rw [hpow m 0, Nat.zero_add, hpow m (x.toFun m)] at hval
  have hx0 : x.toFun m = 0 := by omega
  rcases x.prop with hxid | hxne
  · rw [hxid] at hx0; exact hm.not_gt (by simpa using hx0)
  · exact hxne m hx0
