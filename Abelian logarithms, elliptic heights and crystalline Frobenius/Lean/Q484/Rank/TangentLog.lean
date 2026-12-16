import Q484.Rank.RationalAction
import Q484.Rank.TangentAction
import Q484.Rank.LogChart
import Q484.Geometry.Differential

namespace Q484.Rank
open Q484.Geometry
open scoped Classical CategoryTheory.MonObj
attribute [local instance] rationalPointModule

/-- In logarithmic coordinates the derivative of each integral endomorphism
determines its effect on the logarithms of all rational points. -/
theorem integral_chart_hfun (p : ℕ) [hp : Fact p.Prime]
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (A : AbelianVariety ℚ) {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    [TopologicalSpace (A.pointsOver ℚ_[p])] [IsTopologicalAddGroup (A.pointsOver ℚ_[p])]
    [CompactSpace (A.pointsOver ℚ_[p])]
    (t : endRing A K →+* Module.End ℚ (ρ → ℚ))
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p]))
    (U : AddSubgroup (A.pointsOver ℚ_[p])) (hu : IsOpen (U : Set (A.pointsOver ℚ_[p])))
    (exp : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p]) (hinv : ∀ y ∈ U, exp (log y) = y)
    (f : endRing A K → AddMonoid.End (A.pointsOver ℚ_[p]))
    (he : ∀ s : endRing A K, ∀ x : A.points, f s (A.extend ℚ_[p] x) = A.extend ℚ_[p] (s • x))
    (hd : ∀ s : endRing A K, HasFDerivAt (fun v => log (f s (exp v)))
      (LinearMap.toContinuousLinearMap (tangentExtension ℚ_[p] t (rationalTensor _ s))) 0)
    (s : endRing A K) (x : A.points) :
    tangentExtension ℚ_[p] t (rationalTensor _ s) (log (A.extend ℚ_[p] x)) =
      log (A.extend ℚ_[p] (s • x)) := by
  rw [← he s x]
  exact (logarithm_differential p hp.out.pos Padic.norm_p_lt_one log log (f s) U
    (compact_positive_multiple U hu) (fun v => log (f s (exp v))) _ (hd s)
    (fun y hy => congrArg (fun z => log (f s z)) (hinv y hy)) (A.extend ℚ_[p] x)).symm

end Q484.Rank


