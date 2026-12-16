import Q484.Crystal.TraceResiduePair
import Q484.Crystal.TraceDedekind
import Q484.Crystal.TraceAffineValuations
import Q484.Crystal.TraceAffineSupport

namespace Q484.Crystal
open WeierstrassCurve.Affine PowerSeries
variable {L U : Type*} [Field L] [IsAlgClosed L] [Field U] [Algebra L U]

def traceExpansion (x : LaurentSeries L) (a : L) : Prop :=
  ∃ w : PowerSeries L, algebraMap (PowerSeries L) (LaurentSeries L) w = x ∧
    constantCoeff w = a

omit [IsAlgClosed L] in
theorem trace_expansion_regular (x : LaurentSeries L) (a : L) (h : traceExpansion x a) :
    0 ≤ x.order := by
  obtain ⟨w,rfl,_⟩ := h
  change 0 ≤ (w : LaurentSeries L).order
  rw [trace_order_regular]
  intro i hi
  simp [PowerSeries.coeff_coe,hi]

theorem trace_curve_valuations (V : WeierstrassCurve.Affine L) [V.IsElliptic]
    (F : V.Point → U →ₐ[L] LaurentSeries L)
    (R : Subalgebra L U) [IsDedekindDomain R] [IsFractionRing R U]
    (u v : R) (hR : R = Algebra.adjoin L ({(u : U),(v : U)} : Set U))
    (src : (v : U)^2 + algebraMap L U V.a₁*(u : U)*(v : U) + algebraMap L U V.a₃*(v : U) =
      (u : U)^3 + algebraMap L U V.a₂*(u : U)^2 + algebraMap L U V.a₄*(u : U) + algebraMap L U V.a₆)
    (expansion : ∀ x y : L, ∀ hp : V.Nonsingular x y,
      traceExpansion (F (Point.some x y hp) u) x ∧ traceExpansion (F (Point.some x y hp) v) y) :
    traceAffineValuations F R := by
  apply trace_affine_valuations F R (trace_dedekind R)
  intro m hm
  obtain ⟨g,hg,hp⟩ := trace_affine_support V R u v hR src m hm
  obtain ⟨hu,hv⟩ := expansion _ _ hp
  let q := Point.some (g u) (g v) hp
  have h := trace_residue_pair R u v hR (F q) g hu hv
  exact ⟨q,fun a => by rw [(h a).1]; exact hg a,fun a => (h a).2⟩

end Q484.Crystal

