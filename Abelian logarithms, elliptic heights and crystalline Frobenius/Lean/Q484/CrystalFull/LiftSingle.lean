import Q484.CrystalFull.LiftValuation
import Q484.CrystalFull.LiftRational
import Q484.Crystal.TraceLinearEquiv

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

/-- Data of a single good reduction with the marking supplied by Deuring.
The chosen embedding of the definition field may vary with the lift. -/
structure MarkedReduction {K k : Type*} [Field K] [DecidableEq K] [Field k]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k) where
  embedding : k →+* ResidueField B
  target : WeierstrassCurve (ResidueField B)
  goodTarget : target.IsElliptic
  equation : V.map embedding = target
  action : letI := goodTarget; AddMonoid.End target.toAffine.Point
  graph : letI := goodTarget; represents target (MvPolynomial.map embedding ∘ T) action
  model : WeierstrassCurve B
  good : model.IsElliptic
  generic : WeierstrassCurve K
  special : WeierstrassCurve (ResidueField B)
  goodGeneric : generic.IsElliptic
  goodSpecial : special.IsElliptic
  he : model.map B.toSubring.subtype = generic
  hd : model.map (residue B) = special
  marking : letI := goodSpecial; letI := goodTarget; special.toAffine.Point ≃+ target.toAffine.Point
  linear : letI := goodSpecial; letI := goodTarget; traceLinearCoords marking
  lift : letI := goodGeneric; AddMonoid.End generic.toAffine.Point
  rational : letI := goodGeneric; TraceRationalMap lift
  reduction : generic.toAffine.Point → special.toAffine.Point
  residueRule : TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) generic special reduction
  commutes : letI := goodGeneric; letI := goodSpecial; letI := goodTarget
             ∀ z, marking (reduction (lift z)) = action (marking (reduction z))

end Q484.CrystalFull
