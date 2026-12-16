import Q484.Projection.ShiftChart

open CategoryTheory AlgebraicGeometry Q484.Geometry
open Q484.Projection.ProjectiveChart Q484.AddChange
namespace Q484.Projection
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem shiftChart_recover {I K R F : Type} [Field K] [CommRing R] [Algebra K R]
    [Field F] [Algebra K F] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i : I)
    (p : I → R) (hp : ShiftRel (A := A) e i p)
    (φ : R →ₐ[K] F) (y : A.pointsOver F)
    (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ shiftChart e he i p hp = y.toMul.left) :
    ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i,
      ∀ j, pivotRatios e i y hy j = φ (p j) := by
  have hU := (affine_U K i).preimage e
  rw [shiftChart, ← Category.assoc, ← Spec.map_comp] at h
  let g := CommRingCat.ofHom (shiftAlg e he i p hp).toRingHom ≫
    CommRingCat.ofHom φ.toRingHom
  have hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i := by
    rw [← h]
    change Spec.map g (⊥ : PrimeSpectrum F) ∈ hU.fromSpec ⁻¹ᵁ (e ⁻¹ᵁ U K i)
    rw [hU.fromSpec_preimage_self]
    trivial
  have hv : CommRingCat.ofHom (ambientEval (e ⁻¹ᵁ U K i) y.toMul hy).toRingHom = g := by
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).mp
    exact (ambientEval_fromSpec _ y.toMul hy hU).trans h.symm
  refine ⟨hy, fun j => ?_⟩
  exact (ConcreteCategory.congr_hom hv (shiftGen (A := A) e i j)).trans
    (congrArg φ (shiftAlg_gen e he i p hp j))

end Q484.Projection
