import Q484.MovingCompare.VarFactors
import Q484.Upper.FactorData
namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral

def VarFactors.ofFixed {Ω J : Type} [Fintype Ω] [Fintype J]
    {T : Ω → J → ℂ} {c : Ω → ℂ} {t : ℕ}
    {p : (Fin t → J) → Polynomial GaussianInt} {d b : ℕ} {L err : ℝ}
    (z : RoundedFactors T c t p d b L err) : VarFactors T c t p d b L err := by
  letI := z.finite
  letI := z.dec
  exact ⟨(fun _ => z.κ), z.A,z.B,z.s,z.X,z.Y,z.Z,z.bits,z.M,z.R,z.P,z.D,z.H,
    z.hm,z.hp,z.ht,z.hb,z.hh,z.hT,z.hZ,z.ha,z.r,z.hr,(fun _ => z.hwidth),z.hunit,
    z.he,z.hs,z.hy,z.hx,z.δ,z.hd,z.budget,z.hδ,z.c',z.radius,z.hc',z.hz,z.mass,
    z.heval,z.hmass,z.loss⟩

end Q484.MovingCompare
