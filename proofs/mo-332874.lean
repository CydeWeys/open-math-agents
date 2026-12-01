import OMAStatements.S_mo_332874
import Mathlib

open OMA.S_mo_332874
open CategoryTheory Limits

private noncomputable def moduleCoequalizerCofork {A B : ModuleCat.{0} ℂ} (f g : A ⟶ B) :
    Cofork f g :=
  let M : Submodule ℂ B := LinearMap.range (f.hom - g.hom)
  Cofork.ofπ (ModuleCat.ofHom M.mkQ) (by
    ext a
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      ModuleCat.hom_ofHom, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    exact ⟨a, by simp⟩)

private noncomputable def moduleCoequalizerIsColimit {A B : ModuleCat.{0} ℂ} (f g : A ⟶ B) :
    IsColimit (moduleCoequalizerCofork f g) := by
  let M : Submodule ℂ B := LinearMap.range (f.hom - g.hom)
  refine Cofork.IsColimit.mk _ (fun s =>
    ModuleCat.ofHom (M.liftQ s.π.hom (by
      rintro b ⟨a, rfl⟩
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, sub_eq_zero]
      exact ConcreteCategory.congr_hom s.condition a)))
    (fun s => by ext b; rfl)
    (fun s m hm => by
      ext q
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective M q
      exact ConcreteCategory.congr_hom hm b)

private noncomputable def forgetMapCoequalizerIsColimit {A B : ModuleCat.{0} ℂ}
    (f g : A ⟶ B) [IsReflexivePair f g] :
    IsColimit ((forget (ModuleCat.{0} ℂ)).mapCocone (moduleCoequalizerCofork f g)) := by
  let M : Submodule ℂ B := LinearMap.range (f.hom - g.hom)
  let c := moduleCoequalizerCofork f g
  let sec : B ⟶ A := commonSection f g
  have hsec_l : ∀ b : B, f (sec b) = b := fun b =>
    ConcreteCategory.congr_hom (section_comp_left f g) b
  have hsec_r : ∀ b : B, g (sec b) = b := fun b =>
    ConcreteCategory.congr_hom (section_comp_right f g) b
  refine
    { desc := fun s => TypeCat.ofHom fun q =>
        Quotient.liftOn q (s.ι.app WalkingParallelPair.one) (fun b₁ b₂ hrel => by
          have hmem : b₁ - b₂ ∈ M := by
            have hsound : (Submodule.Quotient.mk b₁ : B ⧸ M) = Submodule.Quotient.mk b₂ :=
              Quotient.sound hrel
            rwa [Submodule.Quotient.eq] at hsound
          obtain ⟨a, ha⟩ := hmem
          simp only [LinearMap.sub_apply] at ha
          let a' : A := a + sec (b₂ - g a)
          have hf' : f a' = b₁ := by
            calc f a' = f a + f (sec (b₂ - g a)) := map_add f.hom a _
              _ = f a + (b₂ - g a) := by rw [hsec_l]
              _ = (f a - g a) + b₂ := by abel
              _ = (b₁ - b₂) + b₂ := by rw [ha]
              _ = b₁ := by abel
          have hg' : g a' = b₂ := by
            calc g a' = g a + g (sec (b₂ - g a)) := map_add g.hom a _
              _ = g a + (b₂ - g a) := by rw [hsec_r]
              _ = b₂ := by abel
          have hcompat : ∀ x : A,
              s.ι.app WalkingParallelPair.one (f x) = s.ι.app WalkingParallelPair.one (g x) := by
            intro x
            have h1 := ConcreteCategory.congr_hom
              (s.ι.naturality WalkingParallelPairHom.left) x
            have h2 := ConcreteCategory.congr_hom
              (s.ι.naturality WalkingParallelPairHom.right) x
            simpa using h1.trans h2.symm
          rw [← hf', ← hg']
          exact hcompat a')
      fac := fun s j => by
        rcases j with _ | _
        · ext a
          have h1 := ConcreteCategory.congr_hom
            (s.ι.naturality WalkingParallelPairHom.left) a
          change s.ι.app WalkingParallelPair.one (f a) = s.ι.app WalkingParallelPair.zero a
          simpa using h1
        · ext b
          rfl
      uniq := fun s m hm => by
        ext q
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective M q
        exact ConcreteCategory.congr_hom (hm WalkingParallelPair.one) b }

theorem OMA.solution : type_of% @OMA.S_mo_332874.main := by
  let : Monad.PreservesColimitOfIsReflexivePair (forget (ModuleCat.{0} ℂ)) :=
    ⟨fun _ _ f g _ => preservesColimit_of_preserves_colimit_cocone
      (moduleCoequalizerIsColimit f g) (forgetMapCoequalizerIsColimit f g)⟩
  exact ⟨Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms (ModuleCat.adj ℂ)⟩
