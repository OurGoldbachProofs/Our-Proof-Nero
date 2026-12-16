import Q484.Geometry.Points
import Q484.Geometry.Zariski

open CategoryTheory AlgebraicGeometry Q484.Geometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace Q484.Local
universe u
set_option backward.isDefEq.respectTransparency false

variable {K L : Type u} [Field K] [Field L] {E A : Over (Spec (.of K))}
  (j : E ⟶ A) [IsClosedImmersion j.left]

/-- A field point in the underlying image lifts, including over extensions
of the ground field. The source is reduced, so support suffices. -/
theorem closedPointLiftAux {s : Spec (.of L) ⟶ Spec (.of K)} (x : Over.mk s ⟶ A) :
    x.left (⊥ : PrimeSpectrum L) ∈ Set.range j.left ↔
      ∃ y : Over.mk s ⟶ E, y ≫ j = x := by
  constructor
  · intro h
    have : AlgebraicGeometry.IsReduced (Over.mk s).left := by
      change AlgebraicGeometry.IsReduced (Spec (.of L))
      exact (AlgebraicGeometry.affine_isReduced_iff _).mpr (inferInstanceAs (_root_.IsReduced L))
    have hk : j.left.ker ≤ x.left.ker := by
      rw [← map_bot x.left, le_map_iff_comap_le, le_bot_iff,
        ← support_eq_top_iff, support_comap, ← top_le_iff]
      intro p _
      have hp : p = (⊥ : PrimeSpectrum L) := @Subsingleton.elim (PrimeSpectrum L) inferInstance p ⊥
      rw [hp]
      exact j.left.range_subset_ker_support h
    let y := IsClosedImmersion.lift j.left x.left hk
    have hy : y ≫ j.left = x.left := IsClosedImmersion.lift_fac _ _ _
    have hw : y ≫ E.hom = (Over.mk s).hom := by
      rw [← Over.w j, ← Category.assoc, hy, Over.w x]
    exact ⟨Over.homMk y hw, Over.OverMorphism.ext hy⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y.left (⊥ : PrimeSpectrum L),rfl⟩

theorem closedPointLift [Algebra K L] (x : Over.mk (fieldSpecMap K L) ⟶ A) :
    x.left (⊥ : PrimeSpectrum L) ∈ Set.range j.left ↔
      ∃ y : Over.mk (fieldSpecMap K L) ⟶ E, y ≫ j = x :=
  closedPointLiftAux j x

theorem closedPointLiftBase (x : fieldSource K ⟶ A) :
    pointSupport A x ∈ Set.range j.left ↔ ∃ y : fieldSource K ⟶ E, y ≫ j = x :=
  closedPointLiftAux j x

end Q484.Local
