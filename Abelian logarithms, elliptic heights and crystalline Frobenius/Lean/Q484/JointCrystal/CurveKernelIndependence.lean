import Q484.Division.Stabilizer
import Q484.JointCrystal.CurveDivisionLift

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Height Q484.Geometry Q484.Readout

theorem curve_kernel_independent {K L : Type} [Field K] [Field L] [Algebra K L]
    {E A : Type} [AddCommGroup E] [AddCommGroup A]
    [DistribMulAction (L ≃ₐ[K] L) A] (N : ℕ) (j : E →+ A)
    (X Y : E) (h : N • X = N • Y) :
    divStabilizer K L N (j X) = divStabilizer K L N (j Y) := by
  have eq : N • j X = N • j Y := by rw [← map_nsmul,h,map_nsmul]
  apply le_antisymm
  · intro g hg
    exact mem_divStabilizer.mpr ⟨(mem_divStabilizer.mp hg).1,divStabilizer_fiber hg eq.symm,
      (mem_divStabilizer.mp hg).2.2⟩
  · intro g hg
    exact mem_divStabilizer.mpr ⟨(mem_divStabilizer.mp hg).1,divStabilizer_fiber hg eq,
      (mem_divStabilizer.mp hg).2.2⟩

end Q484.JointCrystal
