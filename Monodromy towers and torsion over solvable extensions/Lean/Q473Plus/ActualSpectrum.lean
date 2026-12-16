import Q473Plus.Exact.WeightedFull
import Q473Plus.Exact.PhaseCommon
import Q473Plus.WeightedSpectrum
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Exact Matrix Filter Topology

variable {p g d : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem actual_spectrum (analytic : GeometricUniformisation)
    (i : Member g d) [∀ h, Finite (PrimaryTower i.variety p h)]
    (faltings : TateSemisimplicity) (ref : FreeLieReferences p) :
    LocalSpectrum i.variety p := by
  classical
  obtain ⟨P,proj,k,f,comm,fixes,fixed,hf,T,semi,fin,B,J,fb,fj,u,w,D,q,r,c,hq,cycle,
    span,zero,pos,nn,per,depth,gen⟩ := actual_generators analytic p i faltings ref
  letI := Fintype.ofFinite B
  refine weighted_spectrum analytic i u hq cycle D r c nn per depth
    (phaseVectors P T f w) gen ?_ (phase_common P T f w span)
  obtain ⟨n,hn⟩ := gen.exists
  exact weighted_full _ (primaryFullRank i.variety (actualCoordinates analytic p i) n)
    (phaseVectors P T f w) (u n) (D n) hn
end Q473Plus
