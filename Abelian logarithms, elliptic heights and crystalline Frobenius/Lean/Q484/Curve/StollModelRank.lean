import Q484.Curve.ModelBaseObject
import Q484.Curve.ModelInclusion
import Q484.Curve.MordellWeilRanks

namespace Q484.Curve
open Q484.Geometry Module
open scoped TensorProduct CategoryTheory.MonObj

theorem stollRangeRank {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Module.Finite ℤ G] (f : G →+ H) (hf : Function.Injective f) :
    Module.Finite ℚ (ℚ ⊗[ℤ] ↥f.range) ∧ finrank ℚ (ℚ ⊗[ℤ] ↥f.range) = finrank ℤ G := by
  let l : G →ₗ[ℤ] f.range := f.rangeRestrict.toIntLinearMap
  have hi : Function.Injective l := fun _ _ he => hf (congrArg Subtype.val he)
  have hs : Function.Surjective l := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  letI : Module.Finite ℤ ↥f.range := Module.Finite.of_surjective l hs
  exact ⟨inferInstance,(mordell_weil_rank ↥f.range).trans
    (LinearEquiv.ofBijective l ⟨hi,hs⟩).finrank_eq.symm⟩

theorem stollModelRank (B₀ : AbelianVariety ℚ) (F : Type) [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [Module.Finite ℤ B₀.points] :
    let A := modelBaseObject B₀ F
    let G := (modelInclusion A B₀ (modelBaseIso B₀ F)).range
    Module.Finite ℚ (ℚ ⊗[ℤ] ↥G) ∧ finrank ℚ (ℚ ⊗[ℤ] ↥G) = finrank ℤ B₀.points :=
  stollRangeRank _ (modelInclusion_injective (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F))

end Q484.Curve
