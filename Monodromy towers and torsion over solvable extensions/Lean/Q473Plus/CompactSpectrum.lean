import Q473Plus.GroupWeighted
import Q473Plus.Exact.GroupGenerators
import Q473Plus.ActualRanked
import Q473Plus.Exact.FixedRank
namespace Q473Plus
open Exact Matrix Filter Topology
variable {m p : ℕ} [Fact p.Prime] (H : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℤ_[p]))
    [CompactSpace H] [∀ h, Finite (characterFixed H h)]
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem compact_ranked (semiH : CompletelyReducible (rationalAction H)) (ref : FreeLieReferences p) :
    ∃ P : Module.End ℚ_[p] (Fin m → ℚ_[p]),
      (∀ x, P (P x) = P x) ∧
      (∀ g x, P (rationalTranspose H g x) =
        rationalTranspose H g (P x)) ∧
      (∀ x, x ∈ LinearMap.range P ↔ ∀ g ∈ ⋂ n, closedLevel H n,
        rationalTranspose H g x = x) ∧
      group_RankedSpectrum H (Module.finrank ℚ_[p] (LinearMap.range P)) := by
  classical
  obtain ⟨P,proj,k,f,comm,fixes,fixed,hf,T,semi,fin,B,J,fb,fj,u,w,D,q,r,c,hq,cycle,
    span,zero,pos,nn,per,depth,gen⟩ := group_generators H semiH ref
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
  refine group_ranked_weighted H u hq cycle D r c nn per depth
    (phaseVectors P T f w) gen P proj (phase_eigen P T f w proj kill r zero pos) ?_ (phase_common P T f w span)
  obtain ⟨n,hn⟩ := gen.exists
  exact weighted_full _ (character_rank H n)
    (phaseVectors P T f w) (u n) (D n) hn

theorem compact_spectrum (semiH : CompletelyReducible (rationalAction H)) (ref : FreeLieReferences p) :
    group_RankedSpectrum H (Module.finrank ℚ_[p] (coreSpace H)) := by
  obtain ⟨P,proj,comm,fix,h⟩ := compact_ranked H semiH ref
  rw [← fixed_rank H semiH P proj comm fix]
  exact h
end Q473Plus
