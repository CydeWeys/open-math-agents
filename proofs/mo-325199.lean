import OMAStatements.S_mo_325199

open OMA.S_mo_325199
open Set

theorem OMA.solution : type_of% @OMA.S_mo_325199.main := by
  intro n f hconv _hlsc _hnonneg
  constructor
  · intro h c z hz
    change f z = c at hz
    rw [mem_extremePoints]
    refine ⟨le_of_eq hz, fun x hx y hy hseg => ?_⟩
    rw [openSegment_eq_image] at hseg
    rcases hseg with ⟨θ, ⟨hθ0, hθ1⟩, hzeq⟩
    dsimp only at hzeq
    have hle : f ((1 - θ) • x + θ • y) ≤ (1 - θ) * f x + θ * f y := by
      simpa using hconv.2 (mem_univ x) (mem_univ y) (by linarith) hθ0.le (by ring)
    rw [hzeq, hz] at hle
    have hfx_le : f x ≤ c := hx
    have hfy_le : f y ≤ c := hy
    have hfx : f x = c := by nlinarith
    have hfy : f y = c := by nlinarith
    have hxy : x = y := by
      by_contra hne
      apply h x y hne
      intro w hw
      rw [segment_eq_image] at hw
      rcases hw with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hw_le : f ((1 - t) • x + t • y) ≤ c := by
        have h1 : f ((1 - t) • x + t • y) ≤ (1 - t) * f x + t * f y := by
          simpa using hconv.2 (mem_univ x) (mem_univ y) (by linarith) ht0 (by ring)
        rw [hfx, hfy] at h1
        linarith
      have hw_ge : c ≤ f ((1 - t) • x + t • y) := by
        by_cases htθ : t ≤ θ
        · let α : ℝ := (1 - θ) / (1 - t)
          have h1t : 0 < 1 - t := by linarith
          have hα0 : 0 < α := div_pos (by linarith) h1t
          have hα1 : α ≤ 1 := by
            rw [div_le_one h1t]
            linarith
          have hcomb : α • ((1 - t) • x + t • y) + (1 - α) • y = (1 - θ) • x + θ • y := by
            rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
            have hcoeff1 : α * (1 - t) = 1 - θ := by
              dsimp [α]
              field_simp
            have hcoeff2 : α * t + (1 - α) = θ := by
              dsimp [α]
              field_simp
              ring
            rw [hcoeff1, hcoeff2]
          have hcv := hconv.2 (mem_univ ((1 - t) • x + t • y)) (mem_univ y)
          specialize @hcv α (1 - α) hα0.le (by linarith) (by ring)
          rw [hcomb, hzeq, hz] at hcv
          simp only [smul_eq_mul] at hcv
          rw [hfy] at hcv
          nlinarith
        · have htθ' : θ < t := lt_of_not_ge htθ
          have htpos : 0 < t := lt_trans hθ0 htθ'
          let β : ℝ := θ / t
          have hβ0 : 0 < β := div_pos hθ0 htpos
          have hβ1 : β ≤ 1 := (div_le_one htpos).mpr htθ'.le
          have hcomb : (1 - β) • x + β • ((1 - t) • x + t • y) = (1 - θ) • x + θ • y := by
            rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
            have hcoeff1 : 1 - β + β * (1 - t) = 1 - θ := by
              dsimp [β]
              field_simp
              ring
            have hcoeff2 : β * t = θ := by
              dsimp [β]
              field_simp
            rw [hcoeff1, hcoeff2]
          have hcv := hconv.2 (mem_univ x) (mem_univ ((1 - t) • x + t • y))
          specialize @hcv (1 - β) β (by linarith) hβ0.le (by ring)
          rw [hcomb, hzeq, hz] at hcv
          simp only [smul_eq_mul] at hcv
          rw [hfx] at hcv
          nlinarith
      linarith
    subst hxy
    have hzx : (1 - θ) • x + θ • x = x := by
      rw [← add_smul, sub_add_cancel, one_smul]
    rw [← hzeq, hzx]
    exact ⟨rfl, rfl⟩
  · intro h x y hxy hconst
    let z : EuclideanSpace ℝ (Fin n) := (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y
    have hz_seg : z ∈ segment ℝ x y := by
      rw [segment_eq_image]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hz_open : z ∈ openSegment ℝ x y := by
      rw [openSegment_eq_image]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hy_seg : y ∈ segment ℝ x y := by
      rw [segment_eq_image]
      exact ⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩
    have hz_mem : z ∈ extremePoints ℝ {w | f w ≤ f x} := h (f x) (hconst z hz_seg)
    rw [mem_extremePoints] at hz_mem
    have hpair := hz_mem.2 x (le_refl (f x)) y (le_of_eq (hconst y hy_seg)) hz_open
    exact hxy (hpair.1.trans hpair.2.symm)
