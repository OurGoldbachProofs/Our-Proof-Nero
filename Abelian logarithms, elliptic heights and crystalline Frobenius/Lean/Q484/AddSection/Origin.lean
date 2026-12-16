import Q484.AddSection.StandardPoint
import Q484.AddGraph.Origin

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.AddSection
open Q484.Geometry Q484.AddGraph Q484.Local Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra

variable {K I : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i (u : fieldSource K ⟶ standardObject A e i),
      u ≫ standardMap A e i = 1 → u ≫ s i = 1)

include hs in
theorem sectionValueAt_zero {L : Type} [Field L] [Algebra K L] (i : I)
    (hy : (0 : A.pointsOver L).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i) :
    sectionValueAt E e s i (0 : A.pointsOver L) hy = 0 := by
  let o : fieldSource K ⟶ A.variety := 1
  have ho : fieldPointArrow K L ≫ o = (0 : A.pointsOver L).toMul :=
    MonObj.comp_one _
  have hm : pointSupport A.variety o ∈ e ⁻¹ᵁ U K i := by
    rw [← ho] at hy
    change o.left ((fieldPointArrow K L).left (⊥ : PrimeSpectrum L)) ∈ _ at hy
    rw [show (fieldPointArrow K L).left (⊥ : PrimeSpectrum L) = (⊥ : PrimeSpectrum K) from
      Subsingleton.elim (α := PrimeSpectrum K) _ _] at hy
    exact hy
  obtain ⟨u, hu⟩ := origin_lift A.variety o _ ((affine_U K i).preimage e) hm
  have hu' : u ≫ standardMap A e i = o := hu
  have he : chartPull (ambientEval _ (0 : A.pointsOver L).toMul hy) =
      fieldPointArrow K L ≫ u := by
    apply standardMap_cancel A e i
    rw [chartPoint_eq, Category.assoc, hu', ho]
  unfold sectionValueAt
  rw [he, Category.assoc, hs i u hu', MonObj.comp_one]
  rfl

include hs in
theorem vectorAt_zero {L : Type} [Field L] [Algebra K L] (i : I)
    (hy : (0 : A.pointsOver L).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i) :
    vectorAt E 0 (sectionValueAt E e s i (0 : A.pointsOver L) hy) = 0 := by
  rw [sectionValueAt_zero E e s hs, vectorAt_self]

end Q484.AddSection
