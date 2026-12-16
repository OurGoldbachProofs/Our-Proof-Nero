import Q473Plus.ActualRanked
import Q473Plus.Exact.FixedRank
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Exact Matrix Filter Topology

variable {p g d : ℕ} [Fact p.Prime]

theorem actual_core_spectrum (analytic : GeometricUniformisation)
    (i : Member g d) [∀ h, Finite (PrimaryTower i.variety p h)]
    (faltings : TateSemisimplicity) (ref : FreeLieReferences p) :
    RankedSpectrum i.variety p
      (Module.finrank ℚ_[p] (coreSpace (actualImage analytic p i))) := by
  obtain ⟨P,proj,comm,fix,h⟩ := actual_ranked analytic i faltings ref
  rw [← fixed_rank (actualImage analytic p i)
    (faltings i.variety p (actualCoordinates analytic p i)) P proj comm fix]
  exact h
end Q473Plus
