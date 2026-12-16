import Q484.Geometry.EtaleCotangent
import Q484.Geometry.EtaleModule
import Q484.Geometry.EtaleRings

namespace Q484.Geometry

theorem etale_of_dual_points (K R S : Type) [Field K] [IsAlgClosed K]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S]
    [IsScalarTower K R S] [Algebra.Smooth K R] [Algebra.Smooth K S]
    (h : ∀ (φ : S →ₐ[K] K) (u : R →ₐ[K] DualNumber K),
      (∀ r, (u r).fst = φ (algebraMap R S r)) →
        ∃! v : S →ₐ[K] DualNumber K, (∀ s, (v s).fst = φ s) ∧
          ∀ r, v (algebraMap R S r) = u r) :
    Algebra.Etale R S := by
  apply etale_of_bijective_mapBaseChange K R S
  apply etale_module K
  intro φ
  exact cotangentPoint K R S φ (h φ)

end Q484.Geometry
