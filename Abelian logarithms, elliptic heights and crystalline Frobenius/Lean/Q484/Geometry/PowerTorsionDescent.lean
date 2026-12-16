import Q484.Local.SinglePowerCount
import Q484.Geometry.Points

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- The torsion bound descends along any field extension.  The structural
map from the smaller spectrum is arbitrary and remains fixed in the count. -/
theorem powerTorsionSource_descend (Ω : Type) {K L : Type}
    [Field K] [CharZero K] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Field L] [CharZero L] [IsAlgClosed L] [Algebra Ω L]
    (count : powerTorsionSource K L) : powerTorsionSource K Ω := by
  intro A s d k Z hz hd
  let t := fieldSpecMap Ω L ≫ s
  let b : Over.mk t ⟶ Over.mk s := Over.homMk (fieldSpecMap Ω L) rfl
  have : Epi b.left := fieldSpecMap_epi Ω L
  let f : (Over.mk s ⟶ A.variety) →* (Over.mk t ⟶ A.variety) :=
    { toFun := fun x => b ≫ x
      map_one' := MonObj.comp_one b
      map_mul' := fun x y => MonObj.comp_mul b x y }
  let F := fun u : Fin k → (Over.mk s ⟶ A.variety) => fun i => f (u i)
  have hinj : Function.Injective F := by
    intro x y h
    funext i
    apply Over.OverMorphism.ext
    apply (cancel_epi b.left).mp
    exact congrArg (fun g : Over.mk t ⟶ A.variety => g.left) (congrFun h i)
  obtain ⟨C,hC⟩ := count A t d k Z hz hd
  refine ⟨C, fun N hN => ?_⟩
  obtain ⟨T,hT,hcard⟩ := hC N hN
  refine ⟨T.image (Function.invFun F), ?_, Finset.card_image_le.trans hcard⟩
  intro u hu hZ
  refine Finset.mem_image.mpr ⟨F u, hT _ ?_ ?_, Function.leftInverse_invFun hinj u⟩
  · intro i
    change f (u i) ^ N = 1
    rw [← map_pow, hu, map_one]
  · have eq : Pi.lift (F u) = b ≫ Pi.lift u := by
      apply Pi.hom_ext
      intro i
      rw [Pi.lift_comp_π, Category.assoc, Pi.lift_comp_π] <;> rfl
    rw [eq]
    change (Pi.lift u).left (b.left (⊥ : PrimeSpectrum L)) ∈ Z
    rw [Subsingleton.elim (α := PrimeSpectrum Ω) (b.left (⊥ : PrimeSpectrum L)) ⊥]
    exact hZ

end Q484.Local

