import Q484.MixedFull.ZeroChart
import Q484.MixedFull.ZeroReadout

open Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

theorem torus_of_mixed_abelian (mixed : allPlacesMixedAbelianLogarithm)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety K) [Subsingleton A.points]
    [Subsingleton (lieSpace A.variety A.origin)]
    (T : Type) [Fintype T] (u : Kˣ) (hu : (u : K) = p)
    (a : T → Kˣ) (ha : independentModP u a)
    (f : Kˣ →* Multiplicative L) (hf : NormalizedLog p (algebraMap K L) f) :
    AlgebraicIndependent K (fun i => (f (a i)).toAdd) := by
  have good := (empty_abelian_chart_good_iff A (empty_abelian_chart A)).mpr inferInstance
  exact (empty_abelian_mixed_iff (L := L) A p (empty_abelian_chart A) 0
    (trivial_abelian_dense A)).mp
    (mixed K p L dense A 0 (empty_abelian_chart A) good) T u hu a ha f hf

end Q484.Mixed
