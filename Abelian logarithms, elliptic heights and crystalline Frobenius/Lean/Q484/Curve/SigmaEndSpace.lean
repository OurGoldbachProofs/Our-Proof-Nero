import Q484.Curve.SigmaEndLog
import Q484.Curve.SigmaFieldSpace
import Q484.Curve.GeometricEndDifferential

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct Matrix
attribute [local instance] fieldPointModule endTensorModule endRatAlgebra

set_option maxHeartbeats 1800000 in
theorem sigmaEndSpace {F L : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra F L] {d m n : ℕ} {σ : Type*} (a : σ → ℕ)
    (A : AbelianVariety F) (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (ff : A.MilneFiniteFlat)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (logfac : A.points →+ (Fin d → L)) (hl : A.normalizedLog p C logfac)
    (P : Fin m → ℚ ⊗[ℤ] A.points)
    (hv : AlgebraicIndependent F (fun t : Fin m × Fin d => rationalLift logfac (P t.1) t.2))
    (q : ∀ s, (Fin d → F) →ₗ[F] Matrix (Fin n) (Fin (a s)) F)
    (qL : ∀ s, (Fin d → L) →ₗ[L] Matrix (Fin n) (Fin (a s)) L)
    (hq : ∀ s k r c, qL s (Pi.single k 1) r c = algebraMap F L (q s (Pi.single k 1) r c))
    (surj : ∀ s, Function.Surjective (q s))
    (V : Submodule L (Fin d → L))
    (rows : ∀ y, y ∈ V ↔ ∀ s, m*n < a s → ∀ r, qL s y r ∈ Submodule.span L
      (Set.range fun i => generalSigmaStack (qL s) (fun j => rationalLift logfac (P j)) i)) :
    ∃ ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →ₐ[ℚ] Module.End F (Fin d → F),
      (∀ g : A.variety ⟶ A.variety, ∀ [IsMonHom g],
        ρ (rationalTensor _ (fieldEnd A F g)) =
          Matrix.toLin' (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
            (C.pull g (MonObj.one_comp (X := fieldSource F) g)))) ∧
      ∀ u : Fin m → ℚ ⊗[ℤ] fieldEndRing A F,
        rationalLift logfac (∑ j, u j • P j) ∈ V ↔
          ∀ j, u j ∈ sigmaFieldSpace m n a ρ.toRingHom q := by
  obtain ⟨ρ,deriv⟩ := geometricEndDifferential A C good ff
  refine ⟨ρ,deriv,fun u => ?_⟩
  rw [rows]
  have criterion (s : σ) (hs : m*n < a s) :=
    sigmaEndLog A C good p logfac hl ρ.toRingHom.toAddMonoidHom deriv P hv
      (q s) (qL s) (hq s) (surj s) hs u
  constructor
  · intro h j s hs
    exact (criterion s hs).mp (h s hs) j
  · intro h s hs
    exact (criterion s hs).mpr fun j => h j s hs

end Q484.Curve
