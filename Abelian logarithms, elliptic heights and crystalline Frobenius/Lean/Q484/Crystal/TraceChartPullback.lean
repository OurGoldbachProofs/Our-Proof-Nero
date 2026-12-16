import Q484.Crystal.TraceSmoothValuations
import Q484.Crystal.TracePullbackInvariant
import Q484.Crystal.TracePullback
import Q484.Crystal.TraceSourcePole
import Q484.Crystal.SliceScalarChart

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine Filter
universe k₀ l₀ u₀ p₀ h₀
variable {L : Type l₀} {U : Type u₀} [Field L] [Field U] [Algebra L U]

theorem trace_expansion_away (V : WeierstrassCurve.Affine L)
    (F : V.Point → U →ₐ[L] LaurentSeries L) (u v : U)
    (expansion : ∀ x y : L, ∀ hp : V.Nonsingular x y,
      traceExpansion (F (Point.some x y hp) u) x ∧ traceExpansion (F (Point.some x y hp) v) y)
    (q : V.Point) (hq : q ≠ 0) :
    0 ≤ (F q u).order ∧ 0 ≤ (F q v).order := by
  cases q with
  | zero => exact (hq rfl).elim
  | some x y hp =>
    obtain ⟨hu,hv⟩ := expansion x y hp
    exact ⟨trace_expansion_regular _ _ hu,trace_expansion_regular _ _ hv⟩

set_option maxHeartbeats 500000 in
theorem trace_chart_of_pullback {k : Type k₀} {H : Type h₀} {P : Type p₀} {D Q : Type*} [AddGroup P] [AddGroup Q] [Field k] [Algebra k L]
    [DecidableEq U] [Group H] [Fintype H]
    [MulSemiringAction H U] [SMulCommClass H L U] [Field D] [Algebra L D]
    (j : L) (K : Subfield L) (sep : ∀ b ∈ K, IsSeparable (IntermediateField.adjoin k {j}) b)
    (T : WeierstrassCurve K) (V W : WeierstrassCurve L)
    (hV : V = T.map K.subtype)
    (φ : P →+ Q) (kernel : H → P)
    (hk : ∀ a, φ (kernel a) = 0) (full : ∀ q, φ q = 0 → q ∈ Set.range kernel)
    (F : P → U →ₐ[L] LaurentSeries L)
    (G : Q → D →ₐ[L] LaurentSeries L)
    (pull : D →ₐ[L] U) (e : P → ℕ) (he : e 0 = 1)
    (ord : ∀ q z, (F q (pull z)).order = (e q : ℤ) * (G (φ q) z).order)
    (translate : ∀ q a z, F q (a • z) = F (q + kernel a) z)
    (u v : U)
    (ha : traceAffineValuations F (Algebra.adjoin L ({u,v} : Set U)))
    (X Y : D)
    (src : (v : U)^2 + algebraMap L U V.a₁*(u : U)*(v : U) + algebraMap L U V.a₃*(v : U) =
      (u : U)^3 + algebraMap L U V.a₂*(u : U)^2 + algebraMap L U V.a₄*(u : U) + algebraMap L U V.a₆)
    (tgt : Y^2 + algebraMap L D W.a₁*X*Y + algebraMap L D W.a₃*Y =
      X^3 + algebraMap L D W.a₂*X^2 + algebraMap L D W.a₄*X + algebraMap L D W.a₆)
    (source : ∀ q : P, q ≠ 0 → 0 ≤ (F q u).order ∧ 0 ≤ (F q v).order)
    (target : ∀ q : Q, q ≠ 0 → 0 ≤ (G q X).order ∧ 0 ≤ (G q Y).order)
    (ou : (F 0 u).order = -2) (ov : (F 0 v).order = -3)
    (ox : (G 0 X).order = -2) (oy : (G 0 Y).order = -3)
    (z : -F 0 u / F 0 v = algebraMap (PowerSeries L) (LaurentSeries L) PowerSeries.X)
    (hp : Affine.Nonsingular (V.map (algebraMap L U)) u v)
    (shift : ∀ a : H, a ≠ 1 → traceAffineShift K (V.map (algebraMap L U)) u v hp a)
    (inv : ∀ a : H, a • pull X = pull X ∧ a • pull Y = pull Y) :
    PrimeToPChart.{k₀,l₀,p₀,u₀,h₀} (k := k) j W := by
  obtain ⟨hx,hy,pole⟩ := trace_pullback F 0 kernel G 0 φ pull e φ.map_zero full he ord X Y
    ox oy target
  have hs := trace_source_pole_of_kernel F φ kernel hk full (u : U) (v : U)
    source (fun q a b => by rw [translate])
  have he : (pull Y)^2 + algebraMap L U W.a₁ * pull X * pull Y + algebraMap L U W.a₃ * pull Y =
      (pull X)^3 + algebraMap L U W.a₂ * (pull X)^2 + algebraMap L U W.a₄ * pull X + algebraMap L U W.a₆ := by
    simpa only [map_add,map_mul,map_pow,pull.commutes] using congrArg pull tgt
  have ht (a : H) (b : U) : F (kernel a) b = F 0 (a • b) := by rw [translate,zero_add]
  exact PrimeToPChart.mk (P := P) (U := U) (H := H) (k := k) (j := j) (W := W)
    K sep F (0 : P) kernel ht
    T V hV (pull X) (pull Y) (u : U) (v : U) ha inv pole hs hx hy ou ov he src z hp shift
end Q484.Crystal






