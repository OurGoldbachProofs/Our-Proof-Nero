import Mathlib

namespace Q473Plus.Effect.Atlas
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X Y : Scheme.{u}}

theorem geometric_surjective (f : X ⟶ Y)
    (surj : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Surjective (fun g : Spec (.of K) ⟶ X => g ≫ f)) : Surjective f := by
  constructor
  intro y
  let K := AlgebraicClosure (Y.residueField y)
  let π := Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) K))
  obtain ⟨g,hg⟩ := surj K (π ≫ Y.fromSpecResidueField y)
  let x : ↥(Spec (CommRingCat.of K)) := IsLocalRing.closedPoint K
  refine ⟨g x,?_⟩
  change g ≫ f = π ≫ Y.fromSpecResidueField y at hg
  change (g ≫ f) x = y
  rw [hg]
  exact Scheme.fromSpecResidueField_apply (X := Y) y (π x)

theorem geometric_radicial (f : X ⟶ Y)
    (inj : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Injective (fun g : Spec (.of K) ⟶ X => g ≫ f)) : UniversallyInjective f := by
  apply (UniversallyInjective.iff_diagonal f).mpr
  apply geometric_surjective
  intro K _ _ φ
  have he : φ ≫ pullback.fst f f = φ ≫ pullback.snd f f :=
    inj K (by simp [pullback.condition])
  refine ⟨φ ≫ pullback.fst f f,?_⟩
  change (φ ≫ pullback.fst f f) ≫ pullback.diagonal f = φ
  apply pullback.hom_ext
  · simp
  · simpa using he

theorem geometric_iso (f : X ⟶ Y) [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f]
    (bij : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Bijective (fun g : Spec (.of K) ⟶ X => g ≫ f))
    (normal : UniversallyInjective f → Surjective f → IsIso f.fromNormalization) :
    IsIso f := by
  have hs := geometric_surjective f (fun K _ _ => (bij K).2)
  have hi := geometric_radicial f (fun K _ _ => (bij K).1)
  have hn := normal hi hs
  apply (isIso_iff_isOpenImmersion_and_surjective f).mpr
  refine ⟨?_,hs⟩
  exact f.toNormalization_fromNormalization ▸
    (inferInstance : IsOpenImmersion (f.toNormalization ≫ f.fromNormalization))

end Q473Plus.Effect.Atlas
