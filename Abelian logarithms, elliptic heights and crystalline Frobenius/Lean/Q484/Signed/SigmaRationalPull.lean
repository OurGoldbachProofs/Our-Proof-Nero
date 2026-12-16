import Q484.Signed.SigmaTranslatePull
import Q484.Crystal.TraceRationalPullback

namespace Q484.Signed
open WeierstrassCurve.Affine Q484.Crystal Filter

set_option maxHeartbeats 1500000 in
theorem sigma_rational_pull {K : Type*} [Field K] [IsAlgClosed K] [Infinite K]
    [DecidableEq K] {V W : WeierstrassCurve.Affine K} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] (A : TraceAtlas V)
    (F : V.Point → V.FunctionField →ₐ[K] LaurentSeries K)
    (G : W.Point → W.FunctionField →ₐ[K] LaurentSeries K)
    (ox : (F 0 (traceGenericX V)).order = -2) (ox' : (G 0 (traceGenericX W)).order = -2)
    (ch : sigmaChartChords V F) (ch' : sigmaChartChords W G)
    (f : V.Point →+ W.Point) [Finite f.ker] (x y : V.FunctionField)
    (ev : ∀ᶠ p in cofinite, (A.F p x).coeff 0 = affineCoords W (f p) false ∧
      (A.F p y).coeff 0 = affineCoords W (f p) true)
    (l : Kˣ) (hx : F 0 x = sigmaLaurentScale l (G 0 (traceGenericX W)))
    (hy : F 0 y = sigmaLaurentScale l (G 0 (traceGenericY W))) :
    ∃ pull : W.FunctionField →ₐ[K] V.FunctionField,
      pull (traceGenericX W) = x ∧ pull (traceGenericY W) = y ∧
      ∀ P z, F P (pull z) = sigmaLaurentScale l (G (f P) z) := by
  classical
  obtain ⟨B⟩ := trace_atlas W
  obtain ⟨pull,ex,ey,tr⟩ := trace_rational_pullback A B f x y ev
  refine ⟨pull,ex,ey,sigma_translate_pull A B F G ox ox' ch ch' f pull tr l ?_ ?_⟩
  · rw [ex]
    exact hx
  · rw [ey]
    exact hy

end Q484.Signed
