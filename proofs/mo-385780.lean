import OMAStatements.S_mo_385780

namespace OMA_mo_385780

private structure F16 where
  val : Fin 16
  deriving DecidableEq

private instance : Fintype F16 :=
  Fintype.ofEquiv (Fin 16) (Equiv.mk F16.mk F16.val (fun _ => rfl) (fun _ => rfl))

private def fadd (a b : F16) : F16 :=
  ⟨⟨a.val.val ^^^ b.val.val, Nat.xor_lt_two_pow (n := 4) a.val.isLt b.val.isLt⟩⟩

private def fmulNat (a b : Nat) : Nat :=
  let r :=
    (if b &&& 1 != 0 then a else 0) ^^^
    (if b &&& 2 != 0 then a <<< 1 else 0) ^^^
    (if b &&& 4 != 0 then a <<< 2 else 0) ^^^
    (if b &&& 8 != 0 then a <<< 3 else 0)
  let r1 := if r &&& 64 != 0 then r ^^^ (0b10011 <<< 2) else r
  let r2 := if r1 &&& 32 != 0 then r1 ^^^ (0b10011 <<< 1) else r1
  let r3 := if r2 &&& 16 != 0 then r2 ^^^ 0b10011 else r2
  r3 % 16

private def fmul (a b : F16) : F16 :=
  ⟨⟨fmulNat a.val.val b.val.val, Nat.mod_lt _ (by decide)⟩⟩

private def fzero : F16 := ⟨0⟩
private def fone : F16 := ⟨1⟩
private def ftwo : F16 := ⟨2⟩
private def fdconst : F16 := ⟨8⟩

private def sig (a : F16) : F16 := fmul a a
private def sig2 (a : F16) : F16 := sig (sig a)
private def sig3 (a : F16) : F16 := sig (sig2 a)

private theorem fadd_assoc : ∀ a b c : F16, fadd (fadd a b) c = fadd a (fadd b c) := by decide
private theorem fzero_add : ∀ a : F16, fadd fzero a = a := by decide
private theorem fadd_zero : ∀ a : F16, fadd a fzero = a := by decide
private theorem fadd_self : ∀ a : F16, fadd a a = fzero := by decide
private theorem fadd_comm : ∀ a b : F16, fadd a b = fadd b a := by decide
private theorem fmul_assoc : ∀ a b c : F16, fmul (fmul a b) c = fmul a (fmul b c) := by decide
private theorem fone_mul : ∀ a : F16, fmul fone a = a := by decide
private theorem fmul_one : ∀ a : F16, fmul a fone = a := by decide
private theorem fzero_mul : ∀ a : F16, fmul fzero a = fzero := by decide
private theorem fmul_zero : ∀ a : F16, fmul a fzero = fzero := by decide
private theorem fmul_comm : ∀ a b : F16, fmul a b = fmul b a := by decide
private theorem fleft_distrib : ∀ a b c : F16, fmul a (fadd b c) = fadd (fmul a b) (fmul a c) := by decide
private theorem fright_distrib : ∀ a b c : F16, fmul (fadd a b) c = fadd (fmul a c) (fmul b c) := by decide

private def fnsmul (n : ℕ) (x : F16) : F16 := if n % 2 = 0 then fzero else x
private def fzsmul (n : ℤ) (x : F16) : F16 := fnsmul n.natAbs x
private def fnpow : ℕ → F16 → F16
  | 0, _ => fone
  | n + 1, x => fmul (fnpow n x) x

private theorem fnsmul_succ (n : ℕ) (x : F16) :
    fnsmul (n + 1) x = fadd (fnsmul n x) x := by
  dsimp [fnsmul]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h1 : (n + 1) % 2 = 1 := by omega
    simp [h, h1, fzero_add]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1, fadd_self]

private theorem fzsmul_succ' (n : ℕ) (x : F16) :
    fzsmul (Int.ofNat n.succ) x = fadd (fzsmul (Int.ofNat n) x) x :=
  fnsmul_succ n x

private theorem fzsmul_neg' (n : ℕ) (x : F16) :
    fzsmul (Int.negSucc n) x = fzsmul (Int.ofNat n.succ) x := rfl

private instance : CommRing F16 where
  add := fadd
  add_assoc := fadd_assoc
  zero := fzero
  zero_add := fzero_add
  add_zero := fadd_zero
  nsmul := fnsmul
  nsmul_zero _ := rfl
  nsmul_succ := fnsmul_succ
  neg := id
  zsmul := fzsmul
  zsmul_zero' _ := rfl
  zsmul_succ' := fzsmul_succ'
  zsmul_neg' := fzsmul_neg'
  neg_add_cancel := fadd_self
  add_comm := fadd_comm
  mul := fmul
  mul_assoc := fmul_assoc
  one := fone
  one_mul := fone_mul
  mul_one := fmul_one
  zero_mul := fzero_mul
  mul_zero := fmul_zero
  npow := fnpow
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  left_distrib := fleft_distrib
  right_distrib := fright_distrib
  mul_comm := fmul_comm

private theorem sig_add : ∀ a b : F16, sig (a + b) = sig a + sig b := by decide
private theorem sig_mul : ∀ a b : F16, sig (a * b) = sig a * sig b := by decide
private theorem sig_zero : sig 0 = 0 := by decide
private theorem sig_one : sig 1 = 1 := by decide
private theorem sig_sig3 : ∀ a : F16, sig (sig3 a) = a := by decide
private theorem sig3_sig : ∀ a : F16, sig3 (sig a) = a := by decide
private theorem sig2_sig2 : ∀ a : F16, sig2 (sig2 a) = a := by decide
private theorem sig2_add (a b : F16) : sig2 (a + b) = sig2 a + sig2 b := by
  simp only [sig2, sig_add]
private theorem sig2_mul (a b : F16) : sig2 (a * b) = sig2 a * sig2 b := by
  simp only [sig2, sig_mul]
private theorem sig3_add (a b : F16) : sig3 (a + b) = sig3 a + sig3 b := by
  simp only [sig3, sig_add, sig2_add]
private theorem sig3_mul (a b : F16) : sig3 (a * b) = sig3 a * sig3 b := by
  simp only [sig3, sig_mul, sig2_mul]
private theorem sig3_zero : sig3 0 = 0 := by simp [sig3, sig2, sig_zero]
private theorem sig2_zero : sig2 0 = 0 := by simp [sig2, sig_zero]

private theorem sig3_sig2 (a : F16) : sig3 (sig2 a) = sig a := by
  rw [sig3, sig2_sig2]
private theorem sig2_sig (a : F16) : sig2 (sig a) = sig3 a := rfl
private def sigTab : Fin 16 → Fin 16 :=
  ![0, 1, 4, 5, 3, 2, 7, 6, 12, 13, 8, 9, 15, 14, 11, 10]
private theorem sig_eq_tab (a : F16) : sig a = ⟨sigTab a.val⟩ := by
  rcases a with ⟨v⟩; fin_cases v <;> decide
private theorem sig_sig2 (a : F16) : sig (sig2 a) = sig3 a := rfl
private theorem sig_sig (a : F16) : sig (sig a) = sig2 a := rfl
private theorem sig3_sig3 : ∀ a : F16, sig3 (sig3 a) = sig2 a := by
  intro a; simp only [sig3, sig2, sig_eq_tab]; rcases a with ⟨v⟩; fin_cases v <;> decide
private theorem no_b1_id : ∀ b : F16, ftwo * b = b * sig (sig ftwo) → b = 0 := by decide
private theorem no_c2_id : ∀ c : F16, ftwo * c = c * sig2 ftwo → c = 0 := by decide
private theorem no_c2_s2 : ∀ c : F16, sig2 ftwo * c = c * ftwo → c = 0 := by
  intro c; simp only [sig2, sig_eq_tab]; rcases c with ⟨v⟩; fin_cases v <;> decide
private theorem no_b1_s2 : ∀ b : F16, sig2 ftwo * b = b * sig (sig2 (sig ftwo)) → b = 0 := by
  intro b h; rw [sig_sig2, sig3_sig] at h; exact no_c2_s2 b h
private theorem sig3_mul_self_cases : ∀ c : F16,
    (sig c * sig2 c) * (c * sig3 c) = 0 ∨ (sig c * sig2 c) * (c * sig3 c) = 1 := by
  intro c; simp only [sig3, sig2, sig_eq_tab]; rcases c with ⟨v⟩; fin_cases v <;> decide
private theorem no_sol_id_aux : ∀ u : F16, (u = 0 ∨ u = 1) → u * (ftwo * sig2 ftwo) ≠ 1 := by decide
private theorem sig3_c_pow5 : ∀ c : F16,
    let w := (sig3 c * c) * (c * sig3 c)
    w * sig2 w = 0 ∨ w * sig2 w = 1 := by
  intro c; dsimp only; simp only [sig3, sig2, sig_eq_tab]; rcases c with ⟨v⟩; fin_cases v <;> decide
private theorem no_sol_s2_aux : ∀ w : F16, (w * sig2 w = 0 ∨ w * sig2 w = 1) →
    w * (ftwo * sig2 (sig2 ftwo)) ≠ 1 := by
  rw [sig2_sig2]
  decide
private theorem sig2_one : sig2 1 = 1 := by simp [sig2, sig_one]
private theorem sig3_one : sig3 1 = 1 := by simp [sig3, sig2_one, sig_one]

private theorem phi_const_rel : fdconst * sig fdconst = ftwo * sig3 ftwo := by decide
private theorem inv_d_exists : ∃ invd : F16, invd * fdconst = 1 := by decide
private theorem inv_t_exists : ∃ invt : F16, invt * ftwo = 1 := by decide

private structure R4 where
  a : F16
  b : F16
  c : F16
  e : F16
  deriving DecidableEq

private theorem R4.ext' {x y : R4} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (he : x.e = y.e) : x = y := by
  cases x; cases y; subst ha hb hc he; rfl

private def radd (x y : R4) : R4 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.e + y.e⟩

private def rmul (x y : R4) : R4 :=
  ⟨x.a * y.a,
   x.a * y.b + x.b * sig y.a,
   x.a * y.c + x.c * sig3 y.a,
   x.a * y.e + x.e * sig2 y.a + x.b * sig y.b + x.c * sig3 y.c * ftwo⟩

private def rzero : R4 := ⟨0, 0, 0, 0⟩
private def rone : R4 := ⟨1, 0, 0, 0⟩

private def rnsmul (n : ℕ) (x : R4) : R4 := if n % 2 = 0 then rzero else x
private def rzsmul (n : ℤ) (x : R4) : R4 := rnsmul n.natAbs x
private def rnpow : ℕ → R4 → R4
  | 0, _ => rone
  | n + 1, x => rmul (rnpow n x) x

private theorem rzero_add (x : R4) : radd rzero x = x := by
  apply R4.ext' <;> simp [radd, rzero]

private theorem radd_self (x : R4) : radd x x = rzero := by
  apply R4.ext' <;> simp [radd, rzero, show ∀ u : F16, u + u = 0 from fadd_self]

private theorem rnsmul_succ (n : ℕ) (x : R4) :
    rnsmul (n + 1) x = radd (rnsmul n x) x := by
  dsimp [rnsmul]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h1 : (n + 1) % 2 = 1 := by omega
    simp [h, h1, rzero_add]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1, radd_self]

private theorem rzsmul_succ' (n : ℕ) (x : R4) :
    rzsmul (Int.ofNat n.succ) x = radd (rzsmul (Int.ofNat n) x) x :=
  rnsmul_succ n x

private theorem rzsmul_neg' (n : ℕ) (x : R4) :
    rzsmul (Int.negSucc n) x = rzsmul (Int.ofNat n.succ) x := rfl

private theorem radd_assoc (x y z : R4) : radd (radd x y) z = radd x (radd y z) := by
  apply R4.ext' <;> simp [radd, add_assoc]

private theorem radd_zero (x : R4) : radd x rzero = x := by
  apply R4.ext' <;> simp [radd, rzero]

private theorem radd_comm (x y : R4) : radd x y = radd y x := by
  apply R4.ext' <;> simp [radd, add_comm]

private theorem rmul_assoc (x y z : R4) : rmul (rmul x y) z = rmul x (rmul y z) := by
  apply R4.ext' <;> simp [rmul, sig_add, sig_mul, sig2_add, sig2_mul, sig3_add, sig3_mul,
    sig_sig, sig2_sig2, sig3_sig3] <;> ring

private theorem rone_mul (x : R4) : rmul rone x = x := by
  apply R4.ext' <;> simp [rmul, rone]

private theorem rmul_one (x : R4) : rmul x rone = x := by
  apply R4.ext' <;> simp [rmul, rone, sig_one, sig2_one, sig3_one, sig_zero, sig3_zero]

private theorem rzero_mul (x : R4) : rmul rzero x = rzero := by
  apply R4.ext' <;> simp [rmul, rzero]

private theorem rmul_zero (x : R4) : rmul x rzero = rzero := by
  apply R4.ext' <;> simp [rmul, rzero, sig_zero, sig2_zero, sig3_zero]

private theorem rleft_distrib (x y z : R4) :
    rmul x (radd y z) = radd (rmul x y) (rmul x z) := by
  apply R4.ext' <;> simp [radd, rmul, sig_add, sig2_add, sig3_add] <;> ring

private theorem rright_distrib (x y z : R4) :
    rmul (radd x y) z = radd (rmul x z) (rmul y z) := by
  apply R4.ext' <;> simp [radd, rmul, sig_add, sig2_add, sig3_add] <;> ring

private instance instRingR4 : Ring R4 where
  add := radd
  add_assoc := radd_assoc
  zero := rzero
  zero_add := rzero_add
  add_zero := radd_zero
  nsmul := rnsmul
  nsmul_zero _ := rfl
  nsmul_succ := rnsmul_succ
  neg := id
  zsmul := rzsmul
  zsmul_zero' _ := rfl
  zsmul_succ' := rzsmul_succ'
  zsmul_neg' := rzsmul_neg'
  neg_add_cancel := radd_self
  add_comm := radd_comm
  mul := rmul
  mul_assoc := rmul_assoc
  one := rone
  one_mul := rone_mul
  mul_one := rmul_one
  zero_mul := rzero_mul
  mul_zero := rmul_zero
  npow := rnpow
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  left_distrib := rleft_distrib
  right_distrib := rright_distrib

@[local simp] private theorem R4_add_def (x y : R4) : x + y = radd x y := rfl
@[local simp] private theorem R4_mul_def (x y : R4) : x * y = rmul x y := rfl
@[local simp] private theorem R4_zero_def : (0 : R4) = rzero := rfl
@[local simp] private theorem R4_one_def : (1 : R4) = rone := rfl
@[local simp] private theorem R4_rzero_a : rzero.a = 0 := rfl
@[local simp] private theorem R4_rzero_b : rzero.b = 0 := rfl
@[local simp] private theorem R4_rzero_c : rzero.c = 0 := rfl
@[local simp] private theorem R4_rzero_e : rzero.e = 0 := rfl
@[local simp] private theorem R4_rone_a : rone.a = 1 := rfl
@[local simp] private theorem R4_rone_b : rone.b = 0 := rfl
@[local simp] private theorem R4_rone_c : rone.c = 0 := rfl
@[local simp] private theorem R4_rone_e : rone.e = 0 := rfl

private def phi (x : R4) : R4 :=
  ⟨sig x.a, fdconst * sig2 x.c, x.b, ftwo * sig3 x.e⟩

private noncomputable def phiEquiv : R4 ≃+* R4ᵐᵒᵖ where
  toFun x := MulOpposite.op (phi x)
  invFun y :=
    let invd := Classical.choose inv_d_exists
    let invt := Classical.choose inv_t_exists
    let z := y.unop
    ⟨sig3 z.a, z.c, sig2 (z.b * invd), sig (z.e * invt)⟩
  left_inv x := by
    have hd : Classical.choose inv_d_exists * fdconst = 1 := Classical.choose_spec inv_d_exists
    have ht : Classical.choose inv_t_exists * ftwo = 1 := Classical.choose_spec inv_t_exists
    apply R4.ext'
    · exact sig3_sig x.a
    · rfl
    · dsimp [phi]
      have h1 : fdconst * sig2 x.c * Classical.choose inv_d_exists = sig2 x.c := by
        calc fdconst * sig2 x.c * Classical.choose inv_d_exists
            = (Classical.choose inv_d_exists * fdconst) * sig2 x.c := by ring
          _ = 1 * sig2 x.c := by rw [hd]
          _ = sig2 x.c := one_mul _
      rw [h1, sig2_sig2]
    · dsimp [phi]
      have h2 : ftwo * sig3 x.e * Classical.choose inv_t_exists = sig3 x.e := by
        calc ftwo * sig3 x.e * Classical.choose inv_t_exists
            = (Classical.choose inv_t_exists * ftwo) * sig3 x.e := by ring
          _ = 1 * sig3 x.e := by rw [ht]
          _ = sig3 x.e := one_mul _
      rw [h2, sig_sig3]
  right_inv y := by
    have hd : Classical.choose inv_d_exists * fdconst = 1 := Classical.choose_spec inv_d_exists
    have ht : Classical.choose inv_t_exists * ftwo = 1 := Classical.choose_spec inv_t_exists
    apply MulOpposite.unop_injective
    apply R4.ext'
    · dsimp [phi]; exact sig_sig3 y.unop.a
    · dsimp [phi]
      rw [sig2_sig2]
      calc fdconst * (y.unop.b * Classical.choose inv_d_exists)
          = (Classical.choose inv_d_exists * fdconst) * y.unop.b := by ring
        _ = y.unop.b := by rw [hd, one_mul]
    · rfl
    · dsimp [phi]
      rw [sig3_sig]
      calc ftwo * (y.unop.e * Classical.choose inv_t_exists)
          = (Classical.choose inv_t_exists * ftwo) * y.unop.e := by ring
        _ = y.unop.e := by rw [ht, one_mul]
  map_mul' x y := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
    change phi (x * y) = phi y * phi x
    change phi (rmul x y) = rmul (phi y) (phi x)
    apply R4.ext'
    · simp [phi, rmul, sig_mul, mul_comm]
    · simp [phi, rmul, sig2_add, sig2_mul, sig2_sig2, sig_sig3]
      have hsc : sig2 (sig3 y.a) = sig y.a := by
        change sig (sig (sig3 y.a)) = sig y.a; rw [sig_sig3]
      have hss : sig (sig x.a) = sig2 x.a := rfl
      rw [hsc, hss]
      ring
    · simp [phi, rmul, sig3_sig]
      ring
    · simp only [phi, rmul, sig3_add, sig3_mul, sig2_mul, sig2_sig2, sig_sig3, sig3_sig,
        sig3_sig2, sig2_sig, sig_mul, sig3_sig3, sig_sig2]
      have hc : (fdconst * sig2 y.c) * (sig fdconst * sig3 x.c) =
          ftwo * (sig3 x.c * sig2 y.c * sig3 ftwo) := by
        calc (fdconst * sig2 y.c) * (sig fdconst * sig3 x.c)
            = (fdconst * sig fdconst) * (sig3 x.c * sig2 y.c) := by ring
          _ = (ftwo * sig3 ftwo) * (sig3 x.c * sig2 y.c) := by rw [phi_const_rel]
          _ = ftwo * (sig3 x.c * sig2 y.c * sig3 ftwo) := by ring
      linear_combination -hc
  map_add' x y := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_add, MulOpposite.unop_op]
    apply R4.ext' <;> simp [phi, radd, sig_add, sig2_add, sig3_add, mul_add]

private theorem cube_zero_iff (x : R4) : x * x * x = 0 ↔ x.a = 0 := by
  constructor
  · intro h
    have ha : x.a * x.a * x.a = 0 := by
      have := congrArg R4.a h
      simpa [rmul] using this
    have : ∀ u : F16, u * u * u = 0 → u = 0 := by decide
    exact this x.a ha
  · intro ha
    apply R4.ext' <;> simp [rmul, ha, sig_zero, sig2_zero, sig3_zero]

private def fpoly (b0 b1 b2 b3 : Bool) (u : F16) : F16 :=
  (if b0 then 1 else 0) + (if b1 then u else 0) + (if b2 then u * u else 0) +
    (if b3 then u * u * u else 0)

private theorem f16_decomp : ∀ a : F16,
    a = fpoly (a.val.val &&& 1 != 0) (a.val.val &&& 2 != 0)
      (a.val.val &&& 4 != 0) (a.val.val &&& 8 != 0) ftwo := by
  decide

private theorem f16_decomp_sig2 : ∀ a : F16,
    sig2 a = fpoly (a.val.val &&& 1 != 0) (a.val.val &&& 2 != 0)
      (a.val.val &&& 4 != 0) (a.val.val &&& 8 != 0) (sig2 ftwo) := by
  decide

private theorem no_involution :
    ¬ ∃ f : R4 ≃+* R4ᵐᵒᵖ,
      Function.Involutive (fun x : R4 => MulOpposite.unop (f x)) := by
  rintro ⟨f, hf⟩
  let g : R4 → R4 := fun x => MulOpposite.unop (f x)
  have hg_add : ∀ x y, g (x + y) = g x + g y := fun x y => by
    dsimp only [g]; rw [map_add]; rfl
  have hg_mul : ∀ x y, g (x * y) = g y * g x := fun x y => by
    dsimp only [g]; rw [map_mul]; rfl
  have hg_zero : g 0 = 0 := by dsimp only [g]; rw [map_zero]; rfl
  have hg_one : g 1 = 1 := by dsimp only [g]; rw [map_one]; rfl
  have hg_inv : ∀ x, g (g x) = x := hf
  have ga_zero_iff : ∀ x : R4, (g x).a = 0 ↔ x.a = 0 := by
    intro x
    rw [← cube_zero_iff (g x), ← cube_zero_iff x]
    have hcube : g x * g x * g x = g (x * x * x) := by
      rw [hg_mul, hg_mul, mul_assoc]
    rw [hcube]
    constructor
    · intro h
      have := congrArg g h
      rw [hg_inv, hg_zero] at this
      exact this
    · intro h; rw [h, hg_zero]
  let emb : F16 → R4 := fun u => ⟨u, 0, 0, 0⟩
  have hemb_add : ∀ u v, emb (u + v) = emb u + emb v := fun u v => by
    apply R4.ext' <;> simp [emb, radd]
  have hemb_mul : ∀ u v, emb (u * v) = emb u * emb v := fun u v => by
    apply R4.ext' <;> simp [emb, rmul, sig_zero, sig2_zero, sig3_zero]
  have hemb_zero : emb 0 = 0 := rfl
  have hemb_one : emb 1 = 1 := rfl
  let τ : F16 → F16 := fun u => (g (emb u)).a
  have hτ_add : ∀ u v, τ (u + v) = τ u + τ v := fun u v => by
    dsimp only [τ]; rw [hemb_add, hg_add]; rfl
  have hτ_mul : ∀ u v, τ (u * v) = τ u * τ v := fun u v => by
    dsimp only [τ]; rw [hemb_mul, hg_mul]; simp [rmul, mul_comm]
  have hτ_zero : τ 0 = 0 := by dsimp only [τ]; rw [hemb_zero, hg_zero]; rfl
  have hτ_one : τ 1 = 1 := by dsimp only [τ]; rw [hemb_one, hg_one]; rfl
  have hτ_inv : ∀ u, τ (τ u) = u := by
    intro u
    let j : R4 := ⟨0, (g (emb u)).b, (g (emb u)).c, (g (emb u)).e⟩
    have hj_eq : g (emb u) = emb (τ u) + j := by
      apply R4.ext' <;> simp [emb, j, τ, radd]
    have hj_zero : (g j).a = 0 := (ga_zero_iff j).mpr rfl
    have hgg := congrArg (fun x => (g x).a) hj_eq
    rw [hg_inv, hg_add] at hgg
    have hadd_a : (g (emb (τ u)) + g j).a = (g (emb (τ u))).a + (g j).a := rfl
    rw [hadd_a, hj_zero, add_zero] at hgg
    exact hgg.symm
  have hmin : ftwo * ftwo * ftwo * ftwo + ftwo + 1 = 0 := by decide
  have hτ_min : τ ftwo * τ ftwo * τ ftwo * τ ftwo + τ ftwo + 1 = 0 := by
    calc τ ftwo * τ ftwo * τ ftwo * τ ftwo + τ ftwo + 1
        = τ (ftwo * ftwo * ftwo * ftwo + ftwo + 1) := by
          simp [hτ_add, hτ_mul, hτ_one]
      _ = 0 := by rw [hmin, hτ_zero]
  have hroots : ∀ u : F16, u * u * u * u + u + 1 = 0 →
      u = ftwo ∨ u = sig ftwo ∨ u = sig2 ftwo ∨ u = sig3 ftwo := by
    decide
  have hτ2 : τ ftwo = ftwo ∨ τ ftwo = sig2 ftwo := by
    rcases hroots (τ ftwo) hτ_min with h | h | h | h
    · exact Or.inl h
    · exfalso
      have hs : sig ftwo = ftwo * ftwo := by decide
      have hne : sig2 ftwo ≠ ftwo := by decide
      have h1 : τ (sig ftwo) = sig2 ftwo := by
        rw [hs, hτ_mul, h]
        decide
      have h2 := hτ_inv ftwo
      rw [h, h1] at h2
      exact hne h2
    · exact Or.inr h
    · exfalso
      have hne : sig2 ftwo ≠ ftwo := by decide
      have h1 : τ (sig3 ftwo) = sig2 ftwo := by
        have hsig_tau : ∀ a, τ (sig a) = sig (τ a) := fun a => by
          have hs0 : sig a = a * a := rfl
          have hs1 : sig (τ a) = τ a * τ a := rfl
          rw [hs0, hτ_mul, ← hs1]
        have hs : τ (sig3 ftwo) = sig3 (sig3 ftwo) := by
          simp only [sig3, sig2, hsig_tau, h]
        rwa [sig3_sig3] at hs
      have h2 := hτ_inv ftwo
      rw [h, h1] at h2
      exact hne h2
  have hτ_poly : ∀ b0 b1 b2 b3,
      τ (fpoly b0 b1 b2 b3 ftwo) = fpoly b0 b1 b2 b3 (τ ftwo) := by
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [fpoly, hτ_add, hτ_mul, hτ_zero, hτ_one]
  have hτ_cases : (∀ u, τ u = u) ∨ (∀ u, τ u = sig2 u) := by
    rcases hτ2 with h2 | h2
    · left; intro u
      conv_lhs => rw [f16_decomp u]
      rw [hτ_poly, h2, ← f16_decomp u]
    · right; intro u
      conv_lhs => rw [f16_decomp u]
      rw [hτ_poly, h2, ← f16_decomp_sig2 u]
  let x1 : R4 := ⟨0, 1, 0, 0⟩
  let x2 : R4 := ⟨0, 0, 1, 0⟩
  let z0 : R4 := ⟨0, 0, 0, 1⟩
  have hx1a : (g x1).a = 0 := (ga_zero_iff x1).mpr rfl
  have hx2a : (g x2).a = 0 := (ga_zero_iff x2).mpr rfl
  have hrel1 : x1 * emb ftwo = emb (sig ftwo) * x1 := by
    apply R4.ext' <;> simp [x1, emb, rmul, sig_zero, sig2_zero, sig3_zero]
  have hb1 : (g x1).b = 0 := by
    have hgrel := congrArg (fun x => (g x).b) hrel1
    rw [hg_mul, hg_mul] at hgrel
    have hl : (g (emb ftwo) * g x1).b = τ ftwo * (g x1).b := by
      simp [rmul, τ, hx1a, sig_zero]
    have hr : (g x1 * g (emb (sig ftwo))).b = (g x1).b * sig (τ (sig ftwo)) := by
      simp [rmul, τ, hx1a, sig_zero]
    rw [hl, hr] at hgrel
    rcases hτ_cases with hτ_id | hτ_s2
    · rw [hτ_id, hτ_id] at hgrel
      exact no_b1_id _ hgrel
    · rw [hτ_s2, hτ_s2] at hgrel
      exact no_b1_s2 _ hgrel
  have hrel2 : x2 * emb ftwo = emb (sig3 ftwo) * x2 := by
    apply R4.ext' <;> simp [x2, emb, rmul, sig_zero, sig2_zero, sig3_zero]
  have hc2 : (g x2).c = 0 := by
    have hgrel := congrArg (fun x => (g x).c) hrel2
    rw [hg_mul, hg_mul] at hgrel
    have hl : (g (emb ftwo) * g x2).c = τ ftwo * (g x2).c := by
      simp [rmul, τ, hx2a, sig3_zero]
    have hr : (g x2 * g (emb (sig3 ftwo))).c = (g x2).c * sig3 (τ (sig3 ftwo)) := by
      simp [rmul, τ, hx2a, sig3_zero]
    rw [hl, hr] at hgrel
    rcases hτ_cases with hτ_id | hτ_s2
    · rw [hτ_id, hτ_id] at hgrel
      rw [sig3_sig3] at hgrel
      exact no_c2_id _ hgrel
    · rw [hτ_s2, hτ_s2] at hgrel
      rw [sig3_sig2, sig_sig3] at hgrel
      exact no_c2_s2 _ hgrel
  have hx1_sq : x1 * x1 = z0 := by
    apply R4.ext' <;> simp [x1, z0, rmul, sig_one, sig_zero, sig2_zero, sig3_zero]
  have hx2_sq : x2 * x2 = emb ftwo * z0 := by
    apply R4.ext' <;> simp [x2, z0, emb, rmul, sig3_one, sig_zero, sig2_zero, sig3_zero]
  have hgz : g z0 = ⟨0, 0, 0, (g x1).c * sig3 (g x1).c * ftwo⟩ := by
    rw [← hx1_sq, hg_mul]
    apply R4.ext' <;> simp [rmul, hx1a, hb1, sig_zero, sig2_zero, sig3_zero]
  have heq_e : (g x2).b * sig (g x2).b =
      (g x1).c * sig3 (g x1).c * ftwo * sig2 (τ ftwo) := by
    have h := congrArg (fun x => (g x).e) hx2_sq
    rw [hg_mul, hg_mul] at h
    have hl : (g x2 * g x2).e = (g x2).b * sig (g x2).b := by
      change (rmul (g x2) (g x2)).e = _
      simp [rmul, hx2a, hc2, sig_zero, sig2_zero, sig3_zero]
    have hr : (g z0 * g (emb ftwo)).e =
        (g x1).c * sig3 (g x1).c * ftwo * sig2 (τ ftwo) := by
      rw [hgz]
      change (rmul _ (g (emb ftwo))).e = _
      simp [rmul, τ, sig_zero, sig3_zero]
    rw [hl, hr] at h
    exact h
  have hgx1_split : g x1 = x2 * emb (sig (g x1).c) + z0 * emb (sig2 (g x1).e) := by
    apply R4.ext'
    · change (g x1).a = (radd (rmul x2 (emb (sig (g x1).c))) (rmul z0 (emb (sig2 (g x1).e)))).a
      simp [x2, z0, emb, radd, rmul, hx1a]
    · change (g x1).b = (radd (rmul x2 (emb (sig (g x1).c))) (rmul z0 (emb (sig2 (g x1).e)))).b
      simp [x2, z0, emb, radd, rmul, hb1]
    · change (g x1).c = (radd (rmul x2 (emb (sig (g x1).c))) (rmul z0 (emb (sig2 (g x1).e)))).c
      simp [x2, z0, emb, radd, rmul, sig3_sig]
    · change (g x1).e = (radd (rmul x2 (emb (sig (g x1).c))) (rmul z0 (emb (sig2 (g x1).e)))).e
      simp [x2, z0, emb, radd, rmul, sig2_sig2, sig_zero, sig2_zero, sig3_zero]
  have heq_b : τ (sig (g x1).c) * (g x2).b = 1 := by
    have h := congrArg (fun x => (g x).b) hgx1_split
    rw [hg_inv, hg_add, hg_mul, hg_mul] at h
    have hr1 : (g (emb (sig (g x1).c)) * g x2).b = τ (sig (g x1).c) * (g x2).b := by
      change (rmul (g (emb (sig (g x1).c))) (g x2)).b = _
      simp [rmul, τ, hx2a, sig_zero]
    have hr2 : (g (emb (sig2 (g x1).e)) * g z0).b = 0 := by
      rw [hgz]
      change (rmul (g (emb (sig2 (g x1).e))) _).b = 0
      simp [rmul, sig_zero]
    have hadd_b : ∀ p q : R4, (p + q).b = p.b + q.b := fun _ _ => rfl
    rw [hadd_b, hr1, hr2, add_zero] at h
    exact h.symm
  have hb_sq : (sig (τ (sig (g x1).c) * (g x2).b)) * (τ (sig (g x1).c) * (g x2).b) = 1 := by
    rw [heq_b, sig_one, one_mul]
  rcases hτ_cases with hτ_id | hτ_s2
  · rw [hτ_id] at heq_e hb_sq
    have heq_c : (sig (g x1).c * sig2 (g x1).c) *
        ((g x1).c * sig3 (g x1).c * ftwo * sig2 ftwo) = 1 := by
      calc (sig (g x1).c * sig2 (g x1).c) * ((g x1).c * sig3 (g x1).c * ftwo * sig2 ftwo)
          = (sig (g x1).c * sig2 (g x1).c) * ((g x2).b * sig (g x2).b) := by rw [heq_e]
        _ = (sig (sig (g x1).c) * sig (g x2).b) * (sig (g x1).c * (g x2).b) := by
            change (sig (g x1).c * sig (sig (g x1).c)) * ((g x2).b * sig (g x2).b) = _; ring
        _ = (sig (sig (g x1).c * (g x2).b)) * (sig (g x1).c * (g x2).b) := by rw [sig_mul]
        _ = 1 := hb_sq
    have heq_c' : ((sig (g x1).c * sig2 (g x1).c) * ((g x1).c * sig3 (g x1).c)) *
        (ftwo * sig2 ftwo) = 1 := by
      linear_combination heq_c
    exact no_sol_id_aux _ (sig3_mul_self_cases (g x1).c) heq_c'
  · rw [hτ_s2] at heq_e hb_sq
    have heq_c : (sig3 (g x1).c * (g x1).c) *
        ((g x1).c * sig3 (g x1).c * ftwo * sig2 (sig2 ftwo)) = 1 := by
      have hs3 : sig2 (sig (g x1).c) = sig3 (g x1).c := sig2_sig (g x1).c
      have hs4 : sig (sig3 (g x1).c) = (g x1).c := sig_sig3 (g x1).c
      calc (sig3 (g x1).c * (g x1).c) * ((g x1).c * sig3 (g x1).c * ftwo * sig2 (sig2 ftwo))
          = (sig3 (g x1).c * (g x1).c) * ((g x2).b * sig (g x2).b) := by rw [heq_e]
        _ = (sig (sig2 (sig (g x1).c)) * sig (g x2).b) * (sig2 (sig (g x1).c) * (g x2).b) := by
            rw [hs3, hs4]; ring
        _ = (sig (sig2 (sig (g x1).c) * (g x2).b)) * (sig2 (sig (g x1).c) * (g x2).b) := by
            rw [sig_mul]
        _ = 1 := hb_sq
    have heq_c' : ((sig3 (g x1).c * (g x1).c) * ((g x1).c * sig3 (g x1).c)) *
        (ftwo * sig2 (sig2 ftwo)) = 1 := by
      linear_combination heq_c
    exact no_sol_s2_aux _ (sig3_c_pow5 (g x1).c) heq_c'

end OMA_mo_385780

theorem OMA.solution : type_of% @OMA.S_mo_385780.main := by
  refine ⟨OMA_mo_385780.R4, OMA_mo_385780.instRingR4, ⟨{
    toFun := OMA_mo_385780.phiEquiv.toFun
    invFun := OMA_mo_385780.phiEquiv.invFun
    left_inv := OMA_mo_385780.phiEquiv.left_inv
    right_inv := OMA_mo_385780.phiEquiv.right_inv
    map_mul' := OMA_mo_385780.phiEquiv.map_mul'
    map_add' := OMA_mo_385780.phiEquiv.map_add'
  }⟩, ?_⟩
  rintro ⟨f, hf⟩
  exact OMA_mo_385780.no_involution ⟨{
    toFun := f.toFun
    invFun := f.invFun
    left_inv := f.left_inv
    right_inv := f.right_inv
    map_mul' := f.map_mul'
    map_add' := f.map_add'
  }, hf⟩

