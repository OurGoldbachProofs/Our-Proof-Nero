import Q484.Geometry.AffineEval
import Q484.Geometry.SpecFamily
import Q484.Geometry.ProjectivePole

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry
set_option backward.isDefEq.respectTransparency false

variable {K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    {Y : Over (Spec (.of K))} (V : Y.left.Opens) (hV : IsAffineOpen V)
    [Algebra K Γ(Y.left, V)] (φ : Γ(Y.left, V) →ₐ[K] L)
    (x : Over.mk (fieldSpecMap K L) ⟶ Y)
    (hx : (specFamily φ).left ≫ hV.fromSpec = x.left)

include hx

theorem chartEval (hv : x.left (⊥ : PrimeSpectrum L) ∈ V) (a : Γ(Y.left, V)) :
    sectionValue V a x.left hv = φ a := by
  let r := @AlgHom.toRingHom K Γ(Y.left, V) L _ _ _ (sectionAlgebra V) _
    (ambientEval V x hv)
  have he : CommRingCat.ofHom r =
      CommRingCat.ofHom φ.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono hV.fromSpec).mp
    exact (ambientEval_fromSpec V x hv hV).trans hx.symm
  exact ConcreteCategory.congr_hom he a

theorem chartEval_basic (a : Γ(Y.left, V)) :
    x.left (⊥ : PrimeSpectrum L) ∈ Y.left.basicOpen a ↔ φ a ≠ 0 := by
  rw [← hx]
  change (specFamily φ).left (⊥ : PrimeSpectrum L) ∈
    hV.fromSpec ⁻¹ᵁ Y.left.basicOpen a ↔ _
  rw [← fromSpec_basic hV a, specBasic]
  change PrimeSpectrum.comap φ.toRingHom (⊥ : PrimeSpectrum L) ∈
    PrimeSpectrum.basicOpen a ↔ _
  simp [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal]

end Q484.Geometry
