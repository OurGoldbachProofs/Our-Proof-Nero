import Q484.Crystal.TraceAtlasPoles
import Q484.Crystal.TraceParameterIndex
import Q484.Crystal.TraceScaledOrder
import Q484.Crystal.TraceOrderIndependent

namespace Q484.Crystal
open WeierstrassCurve.Affine

set_option maxHeartbeats 750000 in
theorem trace_unramified_degree {L : Type*} [Field L] [DecidableEq L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (B : TraceAtlas W) (φ : V.Point →+ W.Point) [Finite φ.ker]
    (pull : W.FunctionField →ₐ[L] V.FunctionField)
    (degree : letI := pull.toRingHom.toAlgebra;
      Module.finrank W.FunctionField V.FunctionField = Nat.card φ.ker)
    (hom : ∀ p z, A.τ p (pull z) = pull (B.τ (φ p) z))
    (hx : (A.F 0 (pull (traceGenericX W))).order < 0) :
    (-A.F 0 (pull (traceGenericX W)) / A.F 0 (pull (traceGenericY W))).order = 1 := by
  classical
  let f := (A.F 0).comp pull
  obtain ⟨n,hn,ox,oy,ht⟩ := trace_parameter_index W f (traceGenericX W) (traceGenericY W)
    ((equation_iff ..).mp (trace_generic_nonsingular W).1) hx
  have ord := trace_scaled_order W f (B.F 0) n hn ox oy B.ox B.oy
  let : Algebra W.FunctionField V.FunctionField := pull.toRingHom.toAlgebra
  have hd : Module.finrank W.FunctionField V.FunctionField = Nat.card φ.ker := degree
  have : Module.Finite W.FunctionField V.FunctionField :=
    FiniteDimensional.of_finrank_pos (by rw [hd]; exact Nat.card_pos)
  let : Fintype φ.ker := Fintype.ofFinite _
  have ho (i : φ.ker) (z : W.FunctionField) :
      (A.F i (algebraMap W.FunctionField V.FunctionField z)).order =
        n * (B.F 0 z).order := by
    have h := A.translate 0 (i : V.Point) (pull z)
    rw [zero_add,hom,show φ (i : V.Point) = 0 from i.property,B.zero] at h
    change (A.F i (pull z)).order = _
    rw [← h]
    exact ord z
  exact ht.trans (trace_order_one (0 : φ.ker) (fun i => A.F i)
    (tracePoleFamily A φ.ker) (trace_pole_family_ne_zero A φ.ker)
    (trace_pole_family_order A φ.ker) n hn (fun z => (B.F 0 z).order) ho hd)

end Q484.Crystal
