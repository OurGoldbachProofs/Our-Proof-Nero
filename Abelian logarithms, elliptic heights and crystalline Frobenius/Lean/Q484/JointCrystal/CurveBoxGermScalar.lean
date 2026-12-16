import Q484.JointCrystal.CurveBoxGermKernel
import Q484.Geometry.KernelLinear

namespace Q484.JointCrystal
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
    (E F : VectorExtension A) (hE : E.degree = 1) (hF : F.degree = 1)

theorem curveBoxGermScalar (f : E.total ⟶ F.total) [IsMonHom f]
    (hf : f ≫ F.projection = E.projection) :
    ∃ c : K, ∀ t : K, Additive.ofMul ((curveBoxGermKernel E hE t).toMul ≫ f) =
      curveBoxGermKernel F hF (c*t) := by
  let i : Fin F.degree := ⟨0,by omega⟩
  let v : E.kernelCoordinates := fun _ => 1
  refine ⟨E.kernelLinearMap F f hf v i,fun t => ?_⟩
  have lin : E.kernelLinearMap F f hf (fun _ => t) =
      (fun _ => E.kernelLinearMap F f hf v i * t) := by
    have he : (fun _ : Fin E.degree => t) = t • v := by
      funext j
      exact (mul_one t).symm
    rw [he,map_smul]
    funext j
    have e : j = i := Fin.ext (by omega)
    subst j
    exact mul_comm t _
  have spec := E.kernelLinearMap_spec F f hf (fun _ => t)
  rw [lin] at spec
  exact congrArg Additive.ofMul spec.symm

theorem curveBoxGermScalarIso (f : E.total ≅ F.total) (j : E.points ≃+ F.points)
    [IsMonHom f.hom] (hf : f.hom ≫ F.projection = E.projection)
    (hj : ∀ x, (j x).toMul = x.toMul ≫ f.hom) :
    ∃ c : K, c ≠ 0 ∧ ∀ t : K, j (curveBoxGermKernel E hE t) =
      curveBoxGermKernel F hF (c*t) := by
  obtain ⟨c,hc⟩ := curveBoxGermScalar E F hE hF f.hom hf
  have eq (t : K) : j (curveBoxGermKernel E hE t) =
      curveBoxGermKernel F hF (c*t) :=
    (congrArg Additive.ofMul (hj _)).trans (hc t)
  refine ⟨c,?_,eq⟩
  intro h
  have e := eq 1
  rw [h,zero_mul,map_zero] at e
  exact one_ne_zero (curveBoxGermKernel_injective E hE
    (j.injective (e.trans (by rw [map_zero,map_zero]))))

end Q484.JointCrystal
