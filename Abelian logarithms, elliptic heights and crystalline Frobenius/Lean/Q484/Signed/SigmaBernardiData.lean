import Q484.Signed.SigmaBernardiResult

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.Mixed Filter Topology PowerSeries
open scoped Classical
noncomputable section

local instance bernardiResultPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) (E' : WeierstrassCurve K)
    [∀ q, TopologicalSpace (bernardiFibre W q)]

variable {W p K F E'}

set_option maxHeartbeats 10000000 in
def SigmaBernardiData.result [E'.IsElliptic] [IsAlgClosed F]
    (D : SigmaBernardiData W p K F E') (g : Kˣ →* Multiplicative K)
    (hg : NormalizedLog p.val (RingHom.id K) g) (ha' : E'.a₂ ∈ F)
    (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0) :
    SigmaBernardiResult D g h1' h3' := by
  apply Classical.choice
  letI := D.topology.fg
  letI := D.topology.top
  letI := D.topology.compact
  letI := D.topology.sep
  letI := D.topology.disconnected
  letI := D.isog.kernel
  letI := bernardi_curve_elliptic W D.hW K
  obtain ⟨scale,hscale,hw,P,d,L,hL,hLe,_,_,f,hf,h,hh,hμ,localData⟩ :=
    sigma_bernardi_morphism_log W p D.hW D.topology.lift D.padic.e D.padic.he D.padic.haddExp D.padic.a D.padic.ht
      D.arch.complexChart D.arch.g₀ D.arch.cg D.arch.dg D.arch.f₀ D.arch.df D.arch.hf D.arch.hd D.arch.curv D.arch.fw
      K g hg F ha' D.isog.φ h1' h3' D.isog.x D.isog.y (D.isog.ev inferInstance) D.isog.definedOver.1 D.isog.definedOver.2
  refine ⟨⟨L,hL,hLe,h,⟨P,f,⟨d⟩,hf,hh⟩,⟨_,hscale⟩,⟨_,hμ⟩,?_,hw,localData⟩⟩
  exact fun he => scale.ne_zero (congrArg (fun t : F => (t : K)) he)

end
end Q484.Signed
