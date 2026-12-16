import Q484.MovingCompare.VarFactors
import Q484.MovingCompare.VarGaussian
namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Q484.Criterion
theorem VarFactors.bound {Ω J : Type} [Fintype Ω] [Fintype J]
    {T : Ω → J → ℂ} {c : Ω → ℂ} {t : ℕ}
    {p : (Fin t → J) → Polynomial GaussianInt} {d b : ℕ} {L err : ℝ}
    (data : VarFactors T c t p d b L err)
    (hc : ∀ i, ‖c i‖ ≤ (2 : ℝ) ^ L)
    (hreal : (∑ i, c i • powerVector (T i) t) =
      traceVector (fun j => ((∑ i, c i • powerVector (T i) t) j).re)) :
    ‖(∑ i, c i • powerVector (T i) t) -
      traceVector (fun j => dyadicTrunc (gaussianSupport d (p j))
        (gaussianRealCoeff d (p j)) b)‖ ≤ err := by
  letI : ∀ i, Fintype (data.κ i) := data.finite
  letI : ∀ i, DecidableEq (data.κ i) := data.dec
  exact (varGaussian data.A data.B data.s data.X data.Y T data.Z c
    t data.bits data.M data.R data.P data.D L data.H data.hm data.hp data.ht hc
    data.hb data.hh data.hT data.hZ data.ha data.r data.hr data.hwidth data.hunit
    data.he data.hs data.hy data.hx data.δ data.hd data.budget data.hδ
    data.c' data.radius data.hc' data.hz p d b data.mass hreal data.heval data.hmass).trans data.loss

end Q484.MovingCompare

