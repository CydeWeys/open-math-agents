import OMAStatements.S_mo_338256

theorem OMA.solution : type_of% @OMA.S_mo_338256.main := by
  intro m n hn
  constructor
  · intro hin
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    have hcard : Fintype.card (Multiplicative (ZMod n)) = n := by
      rw [Fintype.card_multiplicative, ZMod.card]
    have h1 := hin (Multiplicative (ZMod n)) hcard (Multiplicative.ofAdd (1 : ZMod n))
    change Multiplicative.ofAdd (m • (1 : ZMod n)) = Multiplicative.ofAdd 0 at h1
    rw [nsmul_eq_mul, mul_one] at h1
    have hz : (m : ZMod n) = 0 := Multiplicative.ofAdd.injective h1
    exact (ZMod.natCast_eq_zero_iff m n).mp hz
  · rintro ⟨k, rfl⟩ G _ _ hcard g
    rw [pow_mul, ← hcard, pow_card_eq_one, one_pow]
