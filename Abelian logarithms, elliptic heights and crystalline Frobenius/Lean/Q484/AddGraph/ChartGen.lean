import Q484.Projection.ChartPullback
import Q484.Geometry.AffineEval

open CategoryTheory AlgebraicGeometry MvPolynomial
open Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.AddGraph
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 420000

variable {I K : Type} [Field K] (X : Over (Spec (.of K)))
    (e : X.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = X.hom) (i : I)

private theorem generate {R : Type} [CommRing R] [Algebra K R]
    (q : poly K i →+* R) (h : Function.Surjective q)
    (c : I → R) (hc : ∀ a : K, q (C a) = algebraMap K R a)
    (hv : ∀ j : {j : I // j ≠ i}, q (MvPolynomial.X j) = c j.val) :
    Function.Surjective (MvPolynomial.aeval (R := K) c) := by
  intro s
  obtain ⟨p, rfl⟩ := h s
  refine ⟨rename (fun j : {j : I // j ≠ i} => j.val) p, ?_⟩
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C, aeval_C, hc]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, rename_X, aeval_X, hv]

include he in
theorem chartGen :
    Function.Surjective (MvPolynomial.aeval (R := K)
      (fun j : I => e.app (U K i) (sectionEquiv K i (ratio K i j)))) := by
  have hc : CommRingCat.ofHom
      ((e.app (U K i)).hom.comp ((chartEquiv K i).toRingHom.comp C)) =
      CommRingCat.ofHom (algebraMap K Γ(X.left, e ⁻¹ᵁ U K i)) := by
    have ht := sectionAlgebra_fromSpec (A := X) (e ⁻¹ᵁ U K i) ((affine_U K i).preimage e)
    change (((affine_U K i).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K i).ι) ≫ X.hom = _ at ht
    rw [Category.assoc] at ht
    exact Spec.map_injective ((chartPullback_projection X e he i).symm.trans ht)
  refine generate (K := K) (R := Γ(X.left, e ⁻¹ᵁ U K i)) i
    ((e.app (U K i)).hom.comp (chartEquiv K i).toRingHom)
    ((e.app_surjective (U K i) (affine_U K i)).comp (chartEquiv K i).surjective)
    (fun j : I => e.app (U K i) (sectionEquiv K i (ratio K i j)))
    (fun a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) a) ?_
  intro j
  exact congrArg (e.app (U K i)) (chartEquiv_X K i j)

end Q484.AddGraph
