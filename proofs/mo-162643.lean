import OMAStatements.S_mo_162643

namespace OMA.S_mo_162643.Proof

private lemma main_proof : type_of% @OMA.S_mo_162643.main := by
  intro G _ _ H K _ hK _ ⟨φ, _⟩ hsimple
  have hcore_ne_top : K.normalCore ≠ ⊤ := by
    intro htop
    have : ⊤ ≤ K := htop ▸ K.normalCore_le
    exact hK.ne (top_unique this)
  have hcore_bot : K.normalCore = ⊥ :=
    (hsimple.eq_bot_or_eq_top_of_normal K.normalCore K.normalCore_normal).resolve_right
      hcore_ne_top
  have hG_card : Nat.card (G ⧸ K.normalCore) = Nat.card G := by
    rw [hcore_bot]
    exact Nat.card_congr (QuotientGroup.quotientBot.toEquiv)
  have hφ_card : Nat.card (K ⧸ (H.subgroupOf K).normalCore) = Nat.card G := by
    rw [← hG_card]
    exact Nat.card_congr φ.toEquiv
  have hquot_le : Nat.card (K ⧸ (H.subgroupOf K).normalCore) ≤ Nat.card K :=
    Nat.card_le_card_of_surjective _ QuotientGroup.mk_surjective
  have hK_lt : Nat.card K < Nat.card G := by
    have hmul : Nat.card K * K.index = Nat.card G := K.card_mul_index
    have hK_pos : 0 < Nat.card K := Nat.card_pos
    have hidx_ne : K.index ≠ 1 := fun h1 => hK.ne (Subgroup.index_eq_one.mp h1)
    have hidx_pos : 0 < K.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
    have hidx_two : 2 ≤ K.index := by omega
    nlinarith
  omega

end OMA.S_mo_162643.Proof

theorem OMA.solution : type_of% @OMA.S_mo_162643.main :=
  OMA.S_mo_162643.Proof.main_proof
