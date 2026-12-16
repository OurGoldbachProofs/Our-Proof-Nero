import Q473Plus.Volume.LocalTopChange
import Q473Plus.Volume.PulledCoordinates

namespace Q473Plus.Volume.Cartier

variable {d : ℕ} {K R L : Type} [Field K] [CommRing R] [Field L]
    [Algebra ℂ K] [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L]
    [Algebra.FormallyEtale R L] [Algebra K L] [IsScalarTower ℂ K L]
    [FiniteDimensional K L]

theorem numerator_germ
    (B : Module.Basis (Fin d) K (KaehlerDifferential ℂ K))
    (C : Module.Basis (Fin d) R (KaehlerDifferential ℂ R))
    (x : Fin d → K) (y : Fin d → R)
    (h : ∀ i, KaehlerDifferential.D ℂ K (x i) = B i)
    (pullback : ∀ i, algebraMap R L (y i) = algebraMap K L (x i))
    (m : ℕ) (a : R) (v : K) (ha : algebraMap R L a = algebraMap K L v) :
    algebraMap R L (C.det (fun i => KaehlerDifferential.D ℂ R (y i)) ^ m * a) =
      (localBasisAtGenericPoint L C).det (pulledDifferentialBasis L B) ^ m *
        algebraMap K L v := by
  have he : ⇑(pulledDifferentialBasis L B) =
      fun i => KaehlerDifferential.D ℂ L (algebraMap R L (y i)) := by
    funext i
    rw [pullback, pulled_coordinate_basis B x h]
  rw [map_mul, map_pow, local_top_at_generic_point, ha, he]

theorem denominator_germ (x : Fin d → K) (y : Fin d → R)
    (pullback : ∀ i, algebraMap R L (y i) = algebraMap K L (x i))
    (s : Finset (Fin d)) (m : ℕ) :
    algebraMap R L ((∏ i ∈ s, y i) ^ m) = algebraMap K L ((∏ i ∈ s, x i) ^ m) := by
  simp only [map_pow, map_prod, pullback]

end Q473Plus.Volume.Cartier
