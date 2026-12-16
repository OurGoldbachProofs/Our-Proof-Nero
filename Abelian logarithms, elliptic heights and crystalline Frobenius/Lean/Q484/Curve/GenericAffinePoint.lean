import Q484.Curve.TranscendentalSupport
import Q484.Curve.DerivationAlgebraic

namespace Q484.Curve
variable {F R L : Type} [Field F] [CharZero F] [CommRing R] [IsDomain R]
  [Algebra F R] [Field L] [Algebra F L]

theorem generic_affine_point (x : R →ₐ[F] L)
    (hk : Algebra.trdeg F (FractionRing R) ≤ 1)
    (t : R) (ht : Transcendental F (x t)) :
    Function.Injective x ∧ ∃ D : Derivation F (FractionRing R) (FractionRing R),
      D (algebraMap R (FractionRing R) t) = 1 := by
  obtain ⟨e,he⟩ := affine_transcendental_embedding (FractionRing R) x hk t ht
  constructor
  · intro a b h
    rw [he a, he b] at h
    exact IsFractionRing.injective R (FractionRing R) (e.injective h)
  · apply transcendental_field_derivation_unrestricted
    intro h
    apply ht
    rw [he t]
    exact h.algHom e

end Q484.Curve
