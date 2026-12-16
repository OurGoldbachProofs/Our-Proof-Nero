import Q473Plus.Exact.WeightedFull
import Q473Plus.Exact.PhaseCommon
import Q473Plus.RankedWeighted
import Q473Plus.Exact.PhaseEigen
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Exact Matrix Filter Topology

variable {p g d : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem actual_ranked (analytic : GeometricUniformisation)
    (i : Member g d) [∀ h, Finite (PrimaryTower i.variety p h)]
    (faltings : TateSemisimplicity) (ref : FreeLieReferences p) :
    ∃ P : Module.End ℚ_[p] (Fin (2*g) → ℚ_[p]),
      (∀ x, P (P x) = P x) ∧
      (∀ g x, P (rationalTranspose (actualImage analytic p i) g x) =
        rationalTranspose (actualImage analytic p i) g (P x)) ∧
      (∀ x, x ∈ LinearMap.range P ↔ ∀ g ∈ ⋂ n, closedLevel (actualImage analytic p i) n,
        rationalTranspose (actualImage analytic p i) g x = x) ∧
      RankedSpectrum i.variety p (Module.finrank ℚ_[p] (LinearMap.range P)) := by
  classical
  obtain ⟨P,proj,k,f,comm,fixes,fixed,hf,T,semi,fin,B,J,fb,fj,u,w,D,q,r,c,hq,cycle,
    span,zero,pos,nn,per,depth,gen⟩ := actual_generators analytic p i faltings ref
  letI := Fintype.ofFinite B
  refine ⟨P,proj,comm,?_,?_⟩
  · intro x
    constructor
    · rintro ⟨y,rfl⟩ a ha
      exact fixes a ha y
    · exact fun h => ⟨x,fixed x h⟩
  have kill : ∀ j, P (f j) = 0 := by
    have h : Submodule.span ℤ_[p] (Set.range f) ≤ LinearMap.ker (P.restrictScalars ℤ_[p]) := by
      rw [← hf,differencesOn_le]
      intro a ha x hx
      change P (rationalTranspose _ a x - x) = 0
      rw [map_sub,comm,fixes a ha,sub_self]
    exact fun j => h (Submodule.subset_span ⟨j,rfl⟩)
  refine ranked_weighted analytic i u hq cycle D r c nn per depth
    (phaseVectors P T f w) gen P proj (phase_eigen P T f w proj kill r zero pos) ?_ (phase_common P T f w span)
  obtain ⟨n,hn⟩ := gen.exists
  exact weighted_full _ (primaryFullRank i.variety (actualCoordinates analytic p i) n)
    (phaseVectors P T f w) (u n) (D n) hn
end Q473Plus
