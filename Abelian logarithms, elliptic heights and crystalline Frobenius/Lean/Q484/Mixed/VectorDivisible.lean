import Q484.Mixed.Divisible
import Q484.Mixed.VectorPoints
import Q484.Division.Lift

namespace Q484.Mixed
open Q484.Geometry
open scoped CategoryTheory.MonObj

/-- Lift the abelian component of a division point through the vector
extension, retaining its torus coordinates. -/
theorem vector_divisible {K L : Type} [Field K] [Field L] [Algebra K L]
    [CharZero L] [IsAlgClosed L] {A : AbelianVariety K}
    (E : VectorExtension A) (T : Type) (h : A.MilneFiniteFlat)
    (N : ℕ) (hN : 0 < N) (x : vectorPoints E T L) :
    ∃ y : vectorPoints E T L, N • y = x := by
  obtain ⟨y, hy⟩ := productPoints_divisible A T h N hN (vectorProject E T x)
  obtain ⟨q, hq, _⟩ := Q484.Division.lift_division_unique E (fieldSpecMap K L)
    hN x.1 y.1 (congrArg Prod.fst hy)
  have hs := congrArg Prod.snd hy
  exact ⟨(q, y.2), Prod.ext hq.1 hs⟩

end Q484.Mixed
