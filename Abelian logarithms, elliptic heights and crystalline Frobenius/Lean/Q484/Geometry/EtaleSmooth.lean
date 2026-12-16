import Mathlib

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry

theorem affineSmooth {K : Type} [Field K] (A : Over (Spec (.of K))) [Smooth A.hom]
    {U : A.left.Opens} (hU : IsAffineOpen U) [Algebra K Γ(A.left, U)]
    (e : hU.fromSpec ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.left, U)))) :
    Algebra.Smooth K Γ(A.left, U) := by
  have h : Smooth (hU.fromSpec ≫ A.hom) := inferInstance
  rw [e, HasRingHomProperty.Spec_iff (P := @Smooth)] at h
  exact RingHom.smooth_algebraMap.mp h

end Q484.Geometry
