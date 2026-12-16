import Q484.Signed.SigmaBernardiMorphismLog
import Q484.Height.BernardiLocalPair

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.Mixed Filter Topology PowerSeries
open scoped Classical
noncomputable section

def sigmaBernardiEvaluates {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K]
    (E E' : WeierstrassCurve K) (hE : E.IsElliptic)
    (φ : E.toAffine.Point →+ E'.toAffine.Point) (x y : E.toAffine.FunctionField) : Prop :=
  letI := hE
  let A := Classical.choice (trace_atlas E.toAffine)
  ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (φ P) false ∧
    (A.F P y).coeff 0 = affineCoords E'.toAffine (φ P) true

def sigmaBernardiDefinedOver {K : Type} [Field K] [DecidableEq K]
    (E : WeierstrassCurve K) (F : Subfield K) (x y : E.toAffine.FunctionField) : Prop :=
  letI := Algebra.compHom E.toAffine.FunctionField (algebraMap F K)
  let H := IntermediateField.adjoin F
    ({traceGenericX E.toAffine,traceGenericY E.toAffine} : Set E.toAffine.FunctionField)
  x ∈ H ∧ y ∈ H

structure SigmaBernardiMap (P Q U : Type) [AddCommGroup P] [AddCommGroup Q]
    (evaluation : (P →+ Q) → U → U → Prop) (descent : U → U → Prop) where
  φ : P →+ Q
  kernel : Fintype φ.ker
  x : U
  y : U
  ev : evaluation φ x y
  definedOver : descent x y

abbrev SigmaBernardiIsogeny {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K]
    (E E' : WeierstrassCurve K) (F : Subfield K) :=
  SigmaBernardiMap E.toAffine.Point E'.toAffine.Point E.toAffine.FunctionField
    (fun φ x y => ∀ hE : E.IsElliptic, sigmaBernardiEvaluates E E' hE φ x y)
    (sigmaBernardiDefinedOver E F)

end
end Q484.Signed
