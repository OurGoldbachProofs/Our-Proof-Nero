import Q484.Readout.Lift
import Q484.Geometry.Galois

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry

universe u

/-- L1304–1317. On the scheme points of the extension the Galois action,
equivariance of the projection and fixedness of the rational lift all
come from functoriality of points. Bertrand is applied to A alone. -/
theorem schemeKummerOrbit {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    (A E : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A] [GrpObj E] [IsCommMonObj E]
    (π : E ⟶ A) [IsMonHom π] {V : Type*} [AddCommGroup V] [Module ℚ V]
    (i : V →+ schemePoints E (Over.mk (fieldSpecMap K Ω)))
    (inj : Function.Injective i)
    (exactAt : ∀ x, mapFieldPoints (L := Ω) π x = 0 → ∃ a, i a = x)
    {N ℓ : ℕ} (hN : N ≠ 0) (hℓ : ℓ ≠ 0)
    (R : schemePoints E (Over.mk (𝟙 (Spec (.of K)))))
    (orbit : ∀ q : schemePoints A (Over.mk (fieldSpecMap K Ω)),
      ℓ • q = mapFieldPoints π (restrictPoints E (fieldPointArrow K Ω) R) →
      ∀ u : schemePoints A (Over.mk (fieldSpecMap K Ω)), ℓ • u = 0 →
        ∃ g : Ω ≃ₐ[K] Ω, (∀ y : schemePoints A (Over.mk (fieldSpecMap K Ω)), N • y = 0 → g • y = y) ∧
          g • q = q + u) :
    ∀ Q : schemePoints E (Over.mk (fieldSpecMap K Ω)),
      ℓ • Q = restrictPoints E (fieldPointArrow K Ω) R →
      ∀ t : schemePoints E (Over.mk (fieldSpecMap K Ω)), ℓ • t = 0 →
        ∃ g : Ω ≃ₐ[K] Ω,
          (∀ y : schemePoints E (Over.mk (fieldSpecMap K Ω)), N • y = 0 → g • y = y) ∧
          g • Q = Q + t := by
  exact liftKummerOrbit (mapFieldPoints π) i inj exactAt (mapFieldPoints_smul π)
    hN hℓ (fun σ => smul_extendPoints σ R) orbit

end Q484.Readout
