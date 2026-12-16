import Q484.Crystal.TraceAtlas
import Q484.Crystal.TraceChordPoint

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine
variable {L : Type*} [Field L] [DecidableEq L]

theorem trace_map_chord {D U : Type*} [Field D] [Field U] [Algebra L D] [Algebra L U]
    (W : WeierstrassCurve L) (f : D →ₐ[L] U) (x y r s : D) (a b : L)
    (h : chordEquations (W.map (algebraMap L D)) x y
      (algebraMap L D a) (algebraMap L D b) r s) :
    chordEquations (W.map (algebraMap L U)) (f x) (f y)
      (algebraMap L U a) (algebraMap L U b) (f r) (f s) := by
  constructor
  · simpa only [WeierstrassCurve.map,map_add,map_sub,map_mul,map_pow,f.commutes] using
      congrArg f h.1
  · simpa only [WeierstrassCurve.map,map_add,map_sub,map_mul,f.commutes] using
      congrArg f h.2

theorem trace_atlas_chord {W : WeierstrassCurve.Affine L} [W.IsElliptic]
    [DecidableEq W.FunctionField] (B : TraceAtlas W) (a b : L) (h : W.Nonsingular a b) :
    chordEquations (W.map (algebraMap L W.FunctionField)) (traceGenericX W) (traceGenericY W)
      (algebraMap L W.FunctionField a) (algebraMap L W.FunctionField b)
      (B.τ (Point.some a b h) (traceGenericX W)) (B.τ (Point.some a b h) (traceGenericY W)) := by
  have hp := trace_generic_nonsingular W
  have hq := (W.map_nonsingular (algebraMap L W.FunctionField).injective a b).mpr h
  obtain ⟨r,s,_,he,hc⟩ := chord_sum_affine hp hq (trace_ne_constant (B.F 0) B.ox a)
  have ex := B.action (Point.some a b h) false
  have ey := B.action (Point.some a b h) true
  simp only [traceKernelPoint,he,affineCoords,Bool.false_eq_true,if_false,if_true] at ex ey
  rw [ex,ey]
  exact hc

end Q484.Crystal
