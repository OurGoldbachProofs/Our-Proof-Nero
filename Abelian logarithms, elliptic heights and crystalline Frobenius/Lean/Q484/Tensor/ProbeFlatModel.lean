import Q484.Spectral.FlatPlane
import Q484.Spectral.ImageTarget
import Q484.Tensor.PlanarWidth

namespace Q484.Tensor
open Q484.Spectral
open scoped Classical
noncomputable section

def probeEuclideanTarget (cost : ProbeGlobalCost) : ImageTarget :=
  ⟨ℝ × ℝ, cartesianLength, cost⟩

/-- ATG 4.2, restricted to the binary diagonal on a finite Euclidean set. -/
def ProbeFlatLaw : Prop :=
  ∀ cost : ProbeGlobalCost, (probeEuclideanTarget cost).ordinary →
    ∀ (S : Type) [Fintype S] [Nonempty S] (x : S → ℝ × ℝ), Function.Injective x →
      cost S x (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
        (fullDiagonal Set.univ (ZMod 2)) = δ (Set.range x)

def probeFlatCost (law : ProbeFlatLaw) (cost : ProbeGlobalCost)
    (h : (probeEuclideanTarget cost).ordinary) : FlatCost (finiteHullExtension δ) where
  cost := cost
  normal S _ _ x _ := by
    obtain ⟨Q,t,ht,hv,hp⟩ := h.normal S x
    exact ⟨Q,t,ht,hv,fun {Y} _ e => hp Y e⟩
  binary S _ _ x hx := by
    rw [finiteHullExtension_eq δ δ_hull _ (Set.finite_range x) (Set.range_nonempty x)]
    exact law cost h S x hx
  singleton S _ _ x D _ V hv := by
    have he : ∃ o : ℝ × ℝ, x = fun _ => o := by
      rcases isEmpty_or_nonempty S with hs | hs
      · exact ⟨0, funext fun i => (hs.false i).elim⟩
      · obtain ⟨s⟩ := hs
        exact ⟨x s, funext fun i => congrArg x (Subsingleton.elim i s)⟩
    obtain ⟨o,rfl⟩ := he
    exact h.collapse S o D V hv

end
end Q484.Tensor

