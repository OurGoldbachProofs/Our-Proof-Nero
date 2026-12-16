import Q484.Rank.DerivativeRing
import Q484.Rank.ChosenEndRing
import Q484.Rank.TangentLog
import Q484.Rank.AmbientAbelian
import Q484.Geometry.ProperCompact

namespace Q484.Rank
open Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj
attribute [local instance] AbelianVariety.ambientTopology

theorem rationalDerivativeRing (p : ℕ) [hp : Fact p.Prime]
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (A : AbelianVariety ℚ) {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p]))
    (V : AddSubgroup (A.pointsOver ℚ_[p])) (hv : IsOpen (V : Set (A.pointsOver ℚ_[p])))
    (exp : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p]) (hinv : ∀ y ∈ V, exp (log y) = y)
    (hr : ∀ᶠ v in 𝓝 0, log (exp v) = v)
    (t : endRing A K → Module.End ℚ (ρ → ℚ))
    (hd : ∀ s : endRing A K, HasFDerivAt (fun v => log (chosenEnd A K ℚ_[p] s (exp v)))
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        ((LinearMap.toMatrix' (t s)).map (algebraMap ℚ ℚ_[p])))) 0) :
    ∃ T : endRing A K →+* Module.End ℚ (ρ → ℚ), ∀ s : endRing A K,
      HasFDerivAt (fun v => log (chosenEnd A K ℚ_[p] s (exp v)))
      (LinearMap.toContinuousLinearMap (tangentExtension ℚ_[p] T (rationalTensor _ s))) 0 := by
  letI := ambientAbelian ℚ_[p] A
  letI : CompactSpace (A.pointsOver ℚ_[p]) := proper_fieldPoints_compact A.variety ℚ_[p]
  have hL : Set.range log ∈ 𝓝 0 := by
    filter_upwards [hr] with v h
    exact ⟨exp v, h⟩
  let f := chosenEndRing A K ℚ_[p]
  have act : ∀ s y, ((LinearMap.toMatrix' (t s)).map (algebraMap ℚ ℚ_[p])).mulVec
      (log y) = log (f s y) := by
    intro s y
    exact (logarithm_differential p hp.out.pos Padic.norm_p_lt_one log log (f s) V
      (compact_positive_multiple V hv) (fun v => log (f s (exp v))) _ (hd s)
      (fun z hz => congrArg (fun x => log (f s x)) (hinv z hz)) y).symm
  let T := derivativeRing p log hL f t act
  refine ⟨T, fun s => ?_⟩
  change HasFDerivAt _ (LinearMap.toContinuousLinearMap (Matrix.toLin'
    ((LinearMap.toMatrix' (tangentAction T (rationalTensor _ s))).map (algebraMap ℚ ℚ_[p])))) 0
  rw [tangentAction_integral]
  exact hd s

end Q484.Rank
