import Q484.Crystal.TraceUnramifiedChart
import Q484.Crystal.TraceUnramifiedDegree
import Q484.Crystal.TraceOriginPole

namespace Q484.Crystal
open Filter WeierstrassCurve.Affine
universe k₀ l₀

set_option maxHeartbeats 850000 in
theorem trace_finite_chart {k : Type k₀} {L : Type l₀} [Field k] [Field L]
    [DecidableEq L] [Algebra k L] [IsAlgClosed L] [Infinite L]
    (j : L) (K : Subfield L) (sep : ∀ b ∈ K, IsSeparable (IntermediateField.adjoin k {j}) b)
    (T : WeierstrassCurve K) (V W : WeierstrassCurve.Affine L)
    [V.IsElliptic] [W.IsElliptic] [DecidableEq V.FunctionField]
    (hV : V = T.map K.subtype) (A : TraceAtlas V)
    (φ : V.Point →+ W.Point) [Finite φ.ker]
    (rational : ∀ P, φ P = 0 → P ≠ 0 → ∀ b, affineCoords V P b ∈ K)
    (pull : W.FunctionField →ₐ[L] V.FunctionField)
    (degree : letI := pull.toRingHom.toAlgebra;
      Module.finrank W.FunctionField V.FunctionField = Nat.card φ.ker)
    (eval : ∀ᶠ p in cofinite,
      (A.F p (pull (traceGenericX W))).coeff 0 = affineCoords W (φ p) false ∧
      (A.F p (pull (traceGenericY W))).coeff 0 = affineCoords W (φ p) true) :
    PrimeToPChart.{k₀,l₀,l₀,l₀,l₀} (k := k) j W := by
  classical
  obtain ⟨B⟩ := trace_atlas W
  obtain ⟨ψ,hx,hy,hom⟩ := trace_rational_pullback A B φ _ _ eval
  have he := trace_generic_ext W ψ pull hx hy
  subst ψ
  have pole := trace_origin_pole A B φ pull hom eval
  have index := trace_unramified_degree A B φ pull degree hom pole
  exact trace_unramified_chart j K sep T V W hV A B φ rational pull
    (fun P => hom P _) (fun P => hom P _) pole index

end Q484.Crystal
