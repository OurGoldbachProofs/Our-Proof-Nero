import Q484.Signed.SigmaBernardiAnalyticInput
import Q484.Signed.SigmaBernardiIsogeny

namespace Q484.Signed
open Q484.Height

local instance bernardiBundlePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

structure SigmaBernardiData (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) (E' : WeierstrassCurve K)
    [∀ q, TopologicalSpace (bernardiFibre W q)] where
  topology : SigmaBernardiTopology W
  padic : SigmaBernardiPadic W p
  arch : SigmaBernardiComplex W
  hW : W.Δ ≠ 0
  isog : SigmaBernardiIsogeny ((bernardiCurve W).map (algebraMap ℚ K)) E' F

end Q484.Signed
