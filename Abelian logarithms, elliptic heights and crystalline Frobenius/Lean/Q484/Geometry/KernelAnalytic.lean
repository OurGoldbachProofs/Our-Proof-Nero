import Q484.Geometry.AmbientKernel
import Q484.Geometry.ExpGerm
import Q484.Local.AnalyticPull
import Q484.Local.AnalyticPi

namespace Q484.Geometry.VectorExtension
open AlgebraicGeometry CategoryTheory Q484.Local Filter Topology
open scoped CategoryTheory.MonObj Classical

attribute [local instance] ambientTopology

set_option backward.isDefEq.respectTransparency false in
theorem analyticAt_ambientKernel {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (L : Type) [NontriviallyNormedField L] [Algebra K L]
    {n : ℕ} (C : E.parameters (Fin n)) :
    AnalyticAt L (fun v => E.ambientCoord C (E.ambientKernel L v)) 0 := by
  let f := (E.kernel (kernelTest K E.degree) (kernelVars K E.degree)).toMul.left
  let ev := fun v : Fin E.degree → L => (MvPolynomial.aeval (R := K) v).toRingHom
  have he (v) : Spec.map (CommRingCat.ofHom (ev v)) ≫ f =
      (E.ambientKernel L v).toMul.left := (E.ambientKernel_left L v).symm
  have ha (a : MvPolynomial (Fin E.degree) K) :
      AnalyticAt L (fun v => ev v a) 0 := by
    change AnalyticAt L (fun v : Fin E.degree → L => MvPolynomial.aeval v a) 0
    induction a using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.aeval_C]
      exact analyticAt_const
    | add a b ha hb =>
      simp only [map_add]
      exact ha.add hb
    | mul_X a i ha =>
      simp only [map_mul, MvPolynomial.aeval_X]
      exact ha.mul ((ContinuousLinearMap.proj i : (Fin E.degree → L) →L[L] L).analyticAt 0)
  have ho : (Spec.map (CommRingCat.ofHom (ev 0)) ≫ f) (⊥ : PrimeSpectrum L) ∈ C.U := by
    rw [he, map_zero]
    exact (E.ambientSection_mem L C.U C.he).self_of_nhds
  apply analyticAtFinPi
  intro i
  refine analyticPull f C.U (C.coord i) ev ha ho
    (fun v => E.ambientCoord C (E.ambientKernel L v) i) ?_
  intro v
  rw [he]
  intro hv
  unfold ambientCoord
  split
  · rfl
  · contradiction

end Q484.Geometry.VectorExtension
