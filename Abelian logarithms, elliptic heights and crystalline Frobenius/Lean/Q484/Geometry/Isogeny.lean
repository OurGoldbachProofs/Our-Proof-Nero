import Q484.Geometry.AbelianTopology
import Q484.Geometry.Lift

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

/-- Apply Milne, Theorem 8.2 at the scheme level. The finite type
and surjectivity hypotheses are the two properties of the isogeny used. -/
theorem multiplication_surjective {K : Type} [Field K] [IsAlgClosed K]
    (A : AbelianVariety K) (n : ℕ)
    [LocallyOfFiniteType (A.multiplication n).left]
    [Surjective (A.multiplication n).left] :
    Function.Surjective (fun x : A.points => n • x) := by
  intro y
  obtain ⟨q, hq⟩ := lift_geometric_point (A.multiplication n).left y.toMul.left
  have hw : q ≫ A.variety.hom = 𝟙 _ := by
    rw [← Over.w (A.multiplication n), ← Category.assoc, hq]
    exact Over.w y.toMul
  let x : A.points := Additive.ofMul (Over.homMk q hw)
  refine ⟨x, ?_⟩
  have h : x.toMul ≫ A.multiplication n = y.toMul := by
    apply Over.OverMorphism.ext
    exact hq
  rw [A.multiplication_apply, natCast_zsmul] at h
  exact Additive.toMul.injective h

/-- Only the target field of the geometric points needs to be algebraically closed. -/
theorem multiplication_surjective_over {K : Type} [Field K]
    (A : AbelianVariety K) (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (n : ℕ) [LocallyOfFiniteType (A.multiplication n).left]
    [Surjective (A.multiplication n).left] :
    Function.Surjective (fun x : A.pointsOver L => n • x) := by
  intro y
  obtain ⟨q, hq⟩ := lift_geometric_point (A.multiplication n).left y.toMul.left
  have hw : q ≫ A.variety.hom = fieldSpecMap K L := by
    rw [← Over.w (A.multiplication n), ← Category.assoc, hq]
    exact Over.w y.toMul
  let x : A.pointsOver L := Additive.ofMul (Over.homMk q hw)
  refine ⟨x, ?_⟩
  have h : x.toMul ≫ A.multiplication n = y.toMul := by
    apply Over.OverMorphism.ext
    exact hq
  rw [A.multiplication_apply, natCast_zsmul] at h
  exact Additive.toMul.injective h

end Q484.Geometry.AbelianVariety
