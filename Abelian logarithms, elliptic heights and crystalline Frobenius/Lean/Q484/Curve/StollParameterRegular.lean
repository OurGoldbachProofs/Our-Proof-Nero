import Q484.Curve.StollDerivationBound
import Q484.Curve.StollParameterNonzero
import Q484.Curve.StollBoundedDerivation
import Q484.Curve.StollDVRDerivation
import Q484.Curve.StollDVRDerivative
namespace Q484.Curve

theorem stollParameterRegular {k F R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra k R] [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F]
    [Algebra.EssFiniteType k R]
    (hk : Algebra.trdeg k F ≤ 1) (δ : Derivation k F F) (t : F) (ht : δ t = 1)
    (π : R) (irr : Irreducible π) (res : ∀ r : R, ∃ c : k, π ∣ r - algebraMap k R c)
    (expand : R →ₐ[k] PowerSeries k) (param : expand π = PowerSeries.X) :
    ∃ D : Derivation k R R, D π = 1 ∧
      (∀ r : R, algebraMap R F (D r) = (δ (algebraMap R F π))⁻¹ * δ (algebraMap R F r)) ∧
      ∀ r : R, PowerSeries.derivative (expand r) = expand (D r) := by
  have nz := stollIrreducibleDerivative hk δ t ht π irr
  let Δ := (δ (algebraMap R F π))⁻¹ • δ
  have norm : Δ (algebraMap R F π) = 1 := inv_mul_cancel₀ nz
  have regular := stollBoundedDerivation π irr res Δ norm (stollDerivationBound R Δ)
  obtain ⟨D,hD,eq⟩ := stollDVRDerivation Δ π (by rw [norm]; exact one_ne_zero)
    (fun r => by simpa only [norm,one_mul] using regular r)
  refine ⟨D,hD,fun r => ?_,stollDVRDerivative π expand param D hD res⟩
  have h := eq r
  rw [norm,one_mul] at h
  exact h.symm

end Q484.Curve
