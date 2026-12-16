import Q484.Geometry.Statement
import Q484.Geometry.SectionExtension
import Q484.Main.ProjectiveCoordinates

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.Main
open scoped CategoryTheory.MonObj

namespace Q484.AddBounds
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem origin_coordinates {I K L : Type} [Field K] [NormedField L] [Algebra K L]
    {A : AbelianVariety K} (f : A.variety.left ⟶ space I K) (o : I → L)
    (ho : Normalized ((0 : A.pointsOver L).toMul.left ≫ f) o) (b : I) (hb : o b = 1) :
    ∃ h : (A.origin.left ≫ f) (⊥ : PrimeSpectrum K) ∈ U K b,
      ∀ k, o k = algebraMap K L (sectionValue (U K b) (sectionEquiv K b (ratio K b k))
        (A.origin.left ≫ f) h) := by
  have he : (0 : A.pointsOver L).toMul.left ≫ f =
      fieldSpecMap K L ≫ (A.origin.left ≫ f) := by
    rw [← map_zero (A.extend L), ← Category.assoc]
    rfl
  rw [he] at ho
  have hL := (ho.mem b).mp (by rw [hb]; exact one_ne_zero)
  have hK : (A.origin.left ≫ f) (⊥ : PrimeSpectrum K) ∈ U K b := by
    change (A.origin.left ≫ f) ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ U K b at hL
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)] at hL
    exact hL
  refine ⟨hK, fun k => ?_⟩
  rw [ho.chart b hL k, hb, one_mul]
  exact sectionValue_fieldSpecMap (K := K) (L := L) (U K b)
    (sectionEquiv K b (ratio K b k)) (A.origin.left ≫ f) hL hK

end Q484.AddBounds
