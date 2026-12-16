import Q484.Curve.LocalSquare
import Q484.Curve.PointClasses

namespace Q484.Curve

/-- §12. The first coordinates of the two displayed points detect their
span after localization. The second basis image is simplified by secondClasses. -/
theorem localClassesInjective {O K R F G : Type*}
    [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Field K] [Algebra O K] [IsFractionRing O K] [CommRing R]
    [Field F] [Fintype F] [CommGroup G] [Module (ZMod 2) (Additive G)]
    (q : O →+* R) (ρ : R →+* F) (card : Fintype.card F = 32)
    (surj : Function.Surjective q)
    (four : ∀ x, q x = 0 ↔ (4 : O) ∣ x)
    (two : ∀ x, ρ (q x) = 0 ↔ (2 : O) ∣ x)
    (nz : (2 : O) ≠ 0)
    (t : O) (ht : t^5 = t^3 + 1)
    (cl : Kˣ →* G) (kerSq : ∀ u : Kˣ, cl u = 1 → IsSquare (u : K))
    (coord : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] Additive G)
    (he : ∀ h : algebraMap O K t ≠ 0,
      coord (1,0) = Additive.ofMul (cl (Units.mk0 (algebraMap O K t) h)))
    (hf : ∀ h : algebraMap O K t - 1 ≠ 0,
      coord (0,1) = Additive.ofMul (cl (Units.mk0 (algebraMap O K t - 1) h))) :
    Function.Injective coord := by
  have h : (algebraMap O K t)^5 = (algebraMap O K t)^3 + 1 := by
    simpa only [map_pow, map_add, map_one] using congrArg (algebraMap O K) ht
  exact localFirstInjective K q ρ card surj four two nz t ht coord
    (firstCoordSquare cl kerSq _ h coord (he (firstFactors _ h).1) (hf (firstFactors _ h).2.1))

end Q484.Curve
