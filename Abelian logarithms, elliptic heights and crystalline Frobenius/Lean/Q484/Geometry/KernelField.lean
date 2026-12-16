import Q484.Geometry.KernelLinear

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension

variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}

theorem kernelMap_field_ext (E F : VectorExtension A) (f g : E.total ⟶ F.total)
    [IsMonHom f] [IsMonHom g] (hf : f ≫ F.projection = E.projection)
    (hg : g ≫ F.projection = E.projection)
    (h : E.kernelLinearMap F f hf = E.kernelLinearMap F g hg) :
    E.kernelMap F f hf (fieldSource K) = E.kernelMap F g hg (fieldSource K) := by
  apply AddMonoidHom.ext
  intro v
  funext i
  let φ := Scheme.ΓSpecIso (.of K)
  let w : E.kernelCoordinates := fun j => φ.hom (v j)
  have hw : (fun j => φ.inv (w j)) = v := by
    funext j
    exact ConcreteCategory.congr_hom φ.hom_inv_id (v j)
  have he := congrFun (DFunLike.congr_fun h w) i
  change φ.hom (E.kernelMap F f hf (fieldSource K) (fun j => φ.inv (w j)) i) =
    φ.hom (E.kernelMap F g hg (fieldSource K) (fun j => φ.inv (w j)) i) at he
  rw [hw] at he
  exact φ.commRingCatIsoToRingEquiv.injective he

end Q484.Geometry.VectorExtension
