import Q484.Crystal.TraceAtlasChart
import Q484.Crystal.TraceOrderTranslate
import Q484.Crystal.TraceOriginOrder
import Q484.Crystal.TraceParameterOrder

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine
universe k₀ l₀
set_option maxHeartbeats 750000 in
theorem trace_unramified_chart {k : Type k₀} {L : Type l₀} [Field k] [Field L]
    [DecidableEq L] [Algebra k L] [IsAlgClosed L] [Infinite L]
    (j : L) (K : Subfield L) (sep : ∀ b ∈ K, IsSeparable (IntermediateField.adjoin k {j}) b)
    (T : WeierstrassCurve K) (V W : WeierstrassCurve.Affine L)
    [V.IsElliptic] [W.IsElliptic] [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (hV : V = T.map K.subtype) (A : TraceAtlas V) (B : TraceAtlas W)
    (φ : V.Point →+ W.Point) [Finite φ.ker]
    (rational : ∀ P, φ P = 0 → P ≠ 0 → ∀ b, affineCoords V P b ∈ K)
    (pull : W.FunctionField →ₐ[L] V.FunctionField)
    (homX : ∀ P, A.τ P (pull (traceGenericX W)) = pull (B.τ (φ P) (traceGenericX W)))
    (homY : ∀ P, A.τ P (pull (traceGenericY W)) = pull (B.τ (φ P) (traceGenericY W)))
    (hx : (A.F 0 (pull (traceGenericX W))).order < 0)
    (ht : (-A.F 0 (pull (traceGenericX W)) / A.F 0 (pull (traceGenericY W))).order = 1) :
    PrimeToPChart.{k₀,l₀,l₀,l₀,l₀} (k := k) j W := by
  let f := (A.F 0).comp pull
  obtain ⟨ox,oy⟩ := trace_parameter_order W f (traceGenericX W) (traceGenericY W)
    ((equation_iff ..).mp (trace_generic_nonsingular W).1) hx ht
  have ord := trace_order_from_generators A.F B.F A.τ B.τ A.translate B.translate
    φ pull (traceGenericX W) (traceGenericY W) (trace_generic_ext W) homX homY
    (trace_origin_order W f (B.F 0) ox oy B.ox B.oy)
  apply trace_atlas_chart j K sep T V W hV A B φ rational pull (fun _ => 1) rfl
  intro P z
  rw [Nat.cast_one,one_mul]
  exact ord P z

end Q484.Crystal
