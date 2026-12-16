import Q484.Curve.GeometricEndLog
import Q484.Curve.SigmaFieldCriterion

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct Matrix
attribute [local instance] fieldPointModule endTensorModule
noncomputable section

variable {F L : Type} [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra F L] {d m n a : ℕ}

set_option maxHeartbeats 1600000 in
theorem sigmaEndLog
    (A : AbelianVariety F) (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (logfac : A.points →+ (Fin d → L)) (hl : A.normalizedLog p C logfac)
    (ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →+ Module.End F (Fin d → F))
    (deriv : ∀ g : A.variety ⟶ A.variety, ∀ [IsMonHom g],
      ρ (rationalTensor _ (fieldEnd A F g)) =
        Matrix.toLin' (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull g (MonObj.one_comp (X := fieldSource F) g))))
    (P : Fin m → ℚ ⊗[ℤ] A.points)
    (hv : AlgebraicIndependent F (fun t : Fin m × Fin d => rationalLift logfac (P t.1) t.2))
    (q : (Fin d → F) →ₗ[F] Matrix (Fin n) (Fin a) F)
    (qL : (Fin d → L) →ₗ[L] Matrix (Fin n) (Fin a) L)
    (hq : ∀ k r c, qL (Pi.single k 1) r c = algebraMap F L (q (Pi.single k 1) r c))
    (surj : Function.Surjective q) (dim : m*n < a)
    (u : Fin m → ℚ ⊗[ℤ] fieldEndRing A F) :
    (∀ r, qL (rationalLift logfac (∑ j, u j • P j)) r ∈ Submodule.span L
      (Set.range fun i => generalSigmaStack qL (fun j => rationalLift logfac (P j)) i)) ↔
    ∀ j, ∃ B : Matrix (Fin n) (Fin n) F, ∀ x, q (ρ (u j) x) = B * q x := by
  let uL := fun j => Matrix.toLin' ((Matrix.toLin'.symm (ρ (u j))).map (algebraMap F L))
  have hu (j : Fin m) (k l : Fin d) :
      uL j (Pi.single k 1) l = algebraMap F L (ρ (u j) (Pi.single k 1) l) := by
    change (((Matrix.toLin'.symm (ρ (u j))).map (algebraMap F L)) *ᵥ Pi.single k 1) l = _
    rw [Matrix.mulVec_single_one]
    rfl
  have he : rationalLift logfac (∑ j, u j • P j) =
      ∑ j, uL j (rationalLift logfac (P j)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ =>
      geometricEndLog A C good p logfac hl ρ deriv (u j) (P j)
  rw [he]
  exact sigma_field_criterion q (fun j => ρ (u j)) qL uL hq hu
    (fun j => rationalLift logfac (P j)) hv surj dim

end
end Q484.Curve
