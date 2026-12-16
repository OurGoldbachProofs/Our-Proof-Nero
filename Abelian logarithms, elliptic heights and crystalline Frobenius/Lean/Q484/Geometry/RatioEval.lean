import Q484.Projection.ProjectiveChartRatio
import Q484.Main.EvalNonzero

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Geometry
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {ι : Type} (K : Type) [Field K] (y : Spec (.of ℂ) ⟶ space ι K)
  {i j : ι} (hi : y (⊥ : PrimeSpectrum ℂ) ∈ U K i)
  (hj : y (⊥ : PrimeSpectrum ℂ) ∈ U K j)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def ratioValue (k : ι) : ℂ :=
  sectionValue (U K i) (sectionEquiv K i (ratio K i k)) y hi

theorem ratioValue_diag : ratioValue K y hi i = 1 := by
  unfold ratioValue
  rw [ratio_diag, map_one]
  unfold sectionValue
  rw [map_one, map_one]

theorem ratioValue_mul (k : ι) :
    ratioValue K y hj k * ratioValue K y hi j = ratioValue K y hi k := by
  have hv : y (⊥ : PrimeSpectrum ℂ) ∈ overlap K i j := by
    rw [overlap_eq]
    exact ⟨hi, hj⟩
  have hm (a b : Γ(space ι K, overlap K i j)) :
      sectionValue _ (a*b) y hv = sectionValue _ a y hv * sectionValue _ b y hv := by
    unfold sectionValue
    rw [map_mul, map_mul]
  have h := congrArg (fun s => sectionValue (overlap K i j) s y hv)
    (ratio_transition K i j k)
  rw [hm] at h
  unfold ratioRes at h
  rw [Q484.Main.eval_restrict, Q484.Main.eval_restrict, Q484.Main.eval_restrict] at h
  rw [mul_comm]
  exact h.symm

end
end Q484.Geometry
