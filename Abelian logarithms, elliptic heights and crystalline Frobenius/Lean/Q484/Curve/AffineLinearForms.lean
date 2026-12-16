import Q484.Curve.AffineGerm
import Q484.Curve.InvariantRows

namespace Q484.Curve
open Filter Topology Module
variable {F R K L : Type} [Field F] [CommRing R] [IsDomain R] [Field K]
    [NontriviallyNormedField L] [Algebra F R] [Algebra R K] [IsFractionRing R K]
    [Algebra F K] [IsScalarTower F R K] [Algebra F L]
    (g : L → R →ₐ[F] L) (hg : Function.Injective (g 0))
    (hd : ∀ a, DifferentiableAt L (fun z => g z a) 0)

omit [Algebra F K] [IsScalarTower F R K] in
include hg hd in
theorem affineGermEval_sum {I : Type*} (s : Finset I) (f : I → K) :
    (fun z => affineGermEval g z (∑ i ∈ s, f i)) =ᶠ[𝓝 0]
      fun z => ∑ i ∈ s, affineGermEval g z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using affineGermEval_regular (K := K) g hg hd 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (affineGermEval_add g hg hd _ _).trans (EventuallyEq.rfl.add ih)

include hg hd in
theorem affineGermEval_linear {I : Type*} [Fintype I] (x : I → K) (c : I → F)
    (y : L → I → L) (hy : ∀ i, (fun z => y z i) =ᶠ[𝓝 0] fun z => affineGermEval g z (x i)) :
    (fun z => ∑ i, algebraMap F L (c i) * y z i) =ᶠ[𝓝 0]
      fun z => affineGermEval g z (∑ i, c i • x i) := by
  have h (i : I) : (fun z => algebraMap F L (c i) * y z i) =ᶠ[𝓝 0]
      fun z => affineGermEval g z (c i • x i) := by
    simp only [Algebra.smul_def]
    refine EventuallyEq.trans ?_ (affineGermEval_mul g hg hd _ _).symm
    apply EventuallyEq.mul _ (hy i)
    rw [IsScalarTower.algebraMap_apply F R K]
    exact ((affineGermEval_regular (K := K) g hg hd (algebraMap F R (c i))).trans
      (Eventually.of_forall fun z => (g z).commutes (c i))).symm
  refine EventuallyEq.trans ?_ (affineGermEval_sum g hg hd Finset.univ _).symm
  filter_upwards [Filter.eventually_all.mpr h] with z hz
  exact Finset.sum_congr rfl fun i _ => hz i

end Q484.Curve

