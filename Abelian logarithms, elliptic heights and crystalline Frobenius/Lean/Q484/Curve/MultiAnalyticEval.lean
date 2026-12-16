import Mathlib

namespace Q484.Curve
variable {ι F L : Type*} [Fintype ι] [Field F] [NontriviallyNormedField L]
    (e : F →+* L)

private theorem multiEvalClosed (S : Set ((ι → L) → L))
    (hc : ∀ a : F, (fun _ => e a) ∈ S)
    (ha : ∀ f g, f ∈ S → g ∈ S → (fun z => f z + g z) ∈ S)
    (hm : ∀ f (i : ι), f ∈ S → (fun z => f z * z i) ∈ S)
    (a : MvPolynomial ι F) : (fun z => MvPolynomial.eval₂Hom e z a) ∈ S := by
  induction a using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂Hom_C]
    exact hc a
  | add a b h k =>
    simp only [map_add]
    exact ha _ _ h k
  | mul_X a i h =>
    simp only [map_mul,MvPolynomial.eval₂Hom_X']
    exact hm _ i h

theorem multiAnalyticEval (a : MvPolynomial ι F) (p : ι → L) :
    AnalyticAt L (fun z => MvPolynomial.eval₂Hom e z a) p :=
  multiEvalClosed e {f | AnalyticAt L f p}
    (fun _ => analyticAt_const)
    (fun _ _ h k => AnalyticAt.add h k)
    (fun _ i h => AnalyticAt.mul h
      ((ContinuousLinearMap.proj i : (ι → L) →L[L] L).analyticAt p)) a

end Q484.Curve
