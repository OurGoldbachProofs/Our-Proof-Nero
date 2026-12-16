import Q484.Crystal.TraceChangeGeneric
import Q484.Crystal.TraceChangeRational
import Q484.Crystal.TraceChangeResidue
import Q484.Crystal.TraceRatBetween

namespace Q484.Crystal
open WeierstrassCurve PowerSeries
variable {k B L R : Type*} [Field k] [CommRing B] [Field L] [Field R] [Algebra k L]
  [DecidableEq L] [IsAlgClosed L] [Infinite L] [DecidableEq R]

set_option maxHeartbeats 1200000 in
theorem trace_quotient_action (a : PowerSeries k →+* B) (i : B →+* L) (r : B →+* R)
    (hr : ∀ z, constantCoeff z = 0 → r (a z) = 0)
    (ac : ∀ x : k, i (a (PowerSeries.C x)) = algebraMap k L x)
    (g : Polynomial k →ₐ[k] L) (gx : g Polynomial.X = i (a PowerSeries.X))
    (W : WeierstrassCurve (PowerSeries k)) (D : WeierstrassCurve k) (l : Fin 5)
    (E V : WeierstrassCurve L) [E.IsElliptic] [V.IsElliptic]
    (hE : E = (sliceLine D l).map g.toRingHom) (hV : V = (W.map a).map i)
    (U : WeierstrassCurve R) [U.IsElliptic]
    (red : E.toAffine.Point →+ U.toAffine.Point) (redV : V.toAffine.Point →+ U.toAffine.Point)
    (re : TracePointResidue i r E U red) (rv : TracePointResidue i r V U redV)
    (β : AddMonoid.End U.toAffine.Point)
    (q : E.toAffine.Point →+ V.toAffine.Point) (rat : TraceRationalMap q)
    (compat : ∀ x, redV (q x) = β (red x))
    (v : Fin 5 → PowerSeries k) (hv : ∀ j, constantCoeff (v j) = 0)
    (hu : IsUnit (1 + v 0))
    (e : sliceChange v hu • W = sliceShift (D.map PowerSeries.C) l PowerSeries.X) :
    ∃ φ : AddMonoid.End E.toAffine.Point, TraceRationalMap φ ∧ ∀ x, red (φ x) = β (red x) := by
  let t := (sliceChange v hu).map a
  have ht : t.map r = 1 := trace_change_origin a r hr v hv hu
  have he : t.map i • V = E := by
    rw [hV,hE]
    exact trace_change_generic a i ac g gx W D l v hu e
  let f := traceChangeTo V (t.map i) E he
  refine ⟨f.comp q, trace_rational_between_auto q f rat
    (trace_change_to_rational V (t.map i) E he), ?_⟩
  intro x
  exact (trace_change_to_residue i r V E U t ht he redV red rv re (q x)).trans (compat x)

end Q484.Crystal
