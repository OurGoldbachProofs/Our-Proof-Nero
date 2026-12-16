import Q484.TangentBase.Good

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Module
namespace Q484.TangentBase
noncomputable section

variable {K : Type} [Field K] {A : Over (Spec (.of K))}
    {e : fieldSource K ⟶ A} {ρ : Type} [Fintype ρ]
    (L : Type) [Field L] [Algebra K L] (C : RegularChart A e ρ) (h : chartGood C)

def baseCoordinates (h : chartGood C) :
    lieSpace (ambientBase A L) (baseOrigin L e) ≃ₗ[L] (ρ → L) :=
  LinearEquiv.ofBijective (chartDerivative (baseChart L C)) (baseChart_good L C h).2

def baseTangentBasis (h : chartGood C) :
    Basis ρ L (lieSpace (ambientBase A L) (baseOrigin L e)) :=
  (Pi.basisFun L ρ).map (baseCoordinates L C h).symm

include h in
theorem baseTangentBasis_eval [DecidableEq ρ] (i j : ρ) :
    Lie.eval _ _ (baseTangentBasis L C h i) ((baseChart L C).germ j) =
      if j = i then 1 else 0 := by
  change baseCoordinates L C h ((baseCoordinates L C h).symm (Pi.basisFun L ρ i)) j = _
  rw [LinearEquiv.apply_symm_apply, Pi.basisFun_apply, Pi.single_apply]

include h in
theorem baseCotangentBasis_eval [DecidableEq ρ] (i : ρ) :
    (baseTangentBasis L C h).dualBasis i =
      germDifferential (ambientBase A L) (baseOrigin L e) ((baseChart L C).germ i) := by
  classical
  apply (baseTangentBasis L C h).ext
  intro j
  change (baseTangentBasis L C h).dualBasis i (baseTangentBasis L C h j) =
    Lie.eval _ _ (baseTangentBasis L C h j) ((baseChart L C).germ i)
  rw [baseTangentBasis_eval]
  simp [Finsupp.single_apply, eq_comm]

end
end Q484.TangentBase
