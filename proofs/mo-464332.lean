import OMAStatements.S_mo_464332

open OMA.S_mo_464332

theorem OMA.solution : type_of% @OMA.S_mo_464332.main := by
  intro G _ _ _ htrans
  have hcard_gt : 1 < Fintype.card G := Fintype.one_lt_card
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hcard_gt.ne'
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hdvd
  have hx_ne : x ≠ 1 := by
    intro hx1
    rw [hx1, orderOf_one] at hx
    exact hp.ne_one hx.symm
  have hpow : ∀ g : G, g ^ p = 1 := by
    intro g
    by_cases hg : g = 1
    · rw [hg, one_pow]
    · obtain ⟨φ, hφ⟩ := htrans x g hx_ne hg
      have hord : orderOf g = p := by
        rw [← hφ, MulEquiv.orderOf_eq, hx]
      rw [← hord, pow_orderOf_eq_one]
  have hpg : IsPGroup p G := fun g => ⟨1, by simpa using hpow g⟩
  have hcenter : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
  obtain ⟨⟨z, hz_mem⟩, hz_ne⟩ := exists_ne (1 : Subgroup.center G)
  have hz_ne1 : z ≠ 1 := fun h => hz_ne (Subtype.ext h)
  refine ⟨p, hp, hpow, fun a b => ?_⟩
  by_cases ha : a = 1
  · simp [ha]
  · obtain ⟨φ, hφ⟩ := htrans z a hz_ne1 ha
    have hcomm : z * φ.symm b = φ.symm b * z := (Subgroup.mem_center_iff.mp hz_mem (φ.symm b)).symm
    calc a * b
        = φ z * φ (φ.symm b) := by rw [hφ, φ.apply_symm_apply]
      _ = φ (z * φ.symm b) := (map_mul φ z (φ.symm b)).symm
      _ = φ (φ.symm b * z) := by rw [hcomm]
      _ = φ (φ.symm b) * φ z := map_mul φ (φ.symm b) z
      _ = b * a := by rw [φ.apply_symm_apply, hφ]
