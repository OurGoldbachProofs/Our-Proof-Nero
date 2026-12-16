import Q484.Crystal.SliceAnyField

namespace Q484.Crystal
open Polynomial WeierstrassCurve
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

noncomputable def slicePolynomialMap (f : PowerSeries k →ₐ[k] L) : k[X] →ₐ[k] L where
  __ := f.toRingHom.comp Polynomial.coeToPowerSeries.ringHom
  commutes' c := by
    change f ((C c : k[X]) : PowerSeries k) = _
    rw [Polynomial.coe_C]
    exact f.commutes c

theorem slicePolynomialMap_injective (f : PowerSeries k →ₐ[k] L) (hf : Function.Injective f) :
    Function.Injective (slicePolynomialMap f) :=
  hf.comp (Polynomial.coe_injective k)

theorem slice_injective_elliptic (W : WeierstrassCurve k) [W.IsElliptic]
    (l : Fin 5) (f : PowerSeries k →ₐ[k] L) (hf : Function.Injective f) :
    (((sliceLine W l).map Polynomial.coeToPowerSeries.ringHom).map f.toRingHom).IsElliptic :=
  slice_elliptic W l (slicePolynomialMap f) (slicePolynomialMap_injective f hf)

theorem slice_injective (W : WeierstrassCurve k) [W.IsElliptic]
    (l : Fin 5) (h : (sliceLine W l).c₄ ^ 3 ≠ C W.j * (sliceLine W l).Δ)
    (f : PowerSeries k →ₐ[k] L) (hf : Function.Injective f) :
    let _ := slice_injective_elliptic W l f hf
    Transcendental k (((sliceLine W l).map Polynomial.coeToPowerSeries.ringHom).map f.toRingHom).j :=
  slice_generic_any W l h (slicePolynomialMap f) (slicePolynomialMap_injective f hf)

omit [Algebra k L] in
theorem slice_injective_ring (W : WeierstrassCurve k) [W.IsElliptic]
    (l : Fin 5) (h : (sliceLine W l).c₄ ^ 3 ≠ C W.j * (sliceLine W l).Δ)
    (f : PowerSeries k →+* L) (hf : Function.Injective f) :
    letI := (f.comp PowerSeries.C).toAlgebra
    ∃ _he : (((sliceLine W l).map Polynomial.coeToPowerSeries.ringHom).map f).IsElliptic,
      Transcendental k (((sliceLine W l).map Polynomial.coeToPowerSeries.ringHom).map f).j := by
  let _ := (f.comp PowerSeries.C).toAlgebra
  let g : PowerSeries k →ₐ[k] L := { __ := f, commutes' := fun _ => rfl }
  exact ⟨slice_injective_elliptic W l g hf, slice_injective W l h g hf⟩

end Q484.Crystal
