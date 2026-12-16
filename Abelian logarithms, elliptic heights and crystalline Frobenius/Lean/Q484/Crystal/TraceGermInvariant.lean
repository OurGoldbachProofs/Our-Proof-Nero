import Q484.Crystal.InfPoints
import Q484.Crystal.TraceFunctionGerm
import Q484.Crystal.TracePullbackInvariant

namespace Q484.Crystal
open Filter WeierstrassCurve.Affine

theorem trace_germ_invariant {L U D H : Type*} [Field L] [DecidableEq L]
    [Field U] [Field D] [Algebra L U] [Algebra L D] [Finite H] [SMul H U]
    (V W : WeierstrassCurve L) [IsAlgClosed L] [V.IsElliptic]
    (φ : V.toAffine.Point →+ W.toAffine.Point) (kernel : H → V.toAffine.Point)
    (hk : ∀ a, φ (kernel a) = 0) (full : ∀ q, φ q = 0 → q ∈ Set.range kernel)
    (F : V.toAffine.Point → U →ₐ[L] LaurentSeries L)
    (G : W.toAffine.Point → D →ₐ[L] LaurentSeries L)
    (pull : D →ₐ[L] U) (e : V.toAffine.Point → ℕ)
    (hreg : ∀ z, ∀ᶠ p in cofinite, 0 ≤ (F p z).order)
    (translate : ∀ q a z, F q (a • z) = F (q + kernel a) z)
    (ord : ∀ q z, (F q (pull z)).order = (e q : ℤ) * (G (φ q) z).order)
    (X Y : D)
    (target : ∀ x y : L, ∀ hp : W.toAffine.Nonsingular x y,
      traceExpansion (G (Point.some x y hp) X) x ∧ traceExpansion (G (Point.some x y hp) Y) y)
    (ox : (G 0 X).order = -2) (oy : (G 0 Y).order = -3) :
    ∀ a : H, a • pull X = pull X ∧ a • pull Y = pull Y := by
  let : Infinite V.toAffine.Point := infinite_affine_points V.toAffine
  exact trace_pullback_invariant V W φ kernel hk (fun z p => (F p z).coeff 0)
    (trace_function_injective F hreg) (trace_function_translate F kernel translate)
    (pull X) (pull Y) (trace_function_eval_pull W φ kernel full F G pull e ord X Y target ox oy)

end Q484.Crystal

